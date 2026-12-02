//! Errors and warnings reported by the front end.

use crate::source::{SourceFile, Span};
use std::fmt::Write as _;

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Severity {
    Error,
    Warning,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Diagnostic {
    pub severity: Severity,
    pub message: String,
    pub span: Span,
    /// Other places the message is about (another declaration), printed
    /// after it (#1354). Always written: the checker's cache encodes
    /// diagnostics with bincode, which is not self-describing, so a field
    /// left out is still read back.
    pub notes: Vec<Note>,
}

/// A second place a diagnostic names: `message` at `span` of file `file`,
/// the index a diagnostic's file has where it is reported (the checker's
/// `FileDiagnostic`: 0 the prelude, 1.. the units).
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Note {
    pub message: String,
    pub file: u32,
    pub span: Span,
}

impl Diagnostic {
    pub fn error(message: impl Into<String>, span: Span) -> Diagnostic {
        Diagnostic {
            severity: Severity::Error,
            message: message.into(),
            span,
            notes: Vec::new(),
        }
    }

    pub fn warning(message: impl Into<String>, span: Span) -> Diagnostic {
        Diagnostic {
            severity: Severity::Warning,
            message: message.into(),
            span,
            notes: Vec::new(),
        }
    }

    /// The diagnostic with a note naming another place.
    pub fn with_note(mut self, message: impl Into<String>, file: u32, span: Span) -> Diagnostic {
        self.notes.push(Note {
            message: message.into(),
            file,
            span,
        });
        self
    }

    pub fn is_error(&self) -> bool {
        self.severity == Severity::Error
    }

    /// Render as `file:line:col: error: message`, followed by the offending
    /// line and a caret under the span, and its notes by their messages
    /// alone (`render_with` gives each its place).
    pub fn render(&self, file: &SourceFile) -> String {
        self.render_with(file, &|_| None)
    }

    /// `render`, each note at its own place: `files` gives a note's file
    /// by its index; a note whose file it does not give is printed with
    /// its message alone.
    pub fn render_with<'a>(
        &self,
        file: &'a SourceFile,
        files: &dyn Fn(u32) -> Option<&'a SourceFile>,
    ) -> String {
        let label = match self.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
        };
        let mut out = String::new();
        at(&mut out, file, self.span, label, &self.message);
        for note in &self.notes {
            match files(note.file) {
                Some(f) => at(&mut out, f, note.span, "note", &note.message),
                None => {
                    let _ = writeln!(out, "  note: {}", note.message);
                }
            }
        }
        out
    }
}

/// `file:line:col: label: message`, the line and a caret under `span`.
fn at(out: &mut String, file: &SourceFile, span: Span, label: &str, message: &str) {
    let lc = file.line_col(span.start);
    let _ = writeln!(
        out,
        "{}:{}:{}: {}: {}",
        file.name, lc.line, lc.col, label, message
    );
    let line = file.line_text(lc.line);
    let _ = writeln!(out, "  {}", line);
    let width = file
        .slice(span)
        .lines()
        .next()
        .unwrap_or("")
        .chars()
        .count()
        .max(1);
    let _ = writeln!(out, "  {}{}", " ".repeat(lc.col - 1), "^".repeat(width));
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A note is printed at its own file and line where `render_with`
    /// finds the file, by its message alone otherwise (#1354).
    #[test]
    fn a_note_is_rendered_at_its_place() {
        let main = SourceFile::new("app.qz", "class D\nend\n");
        let lib = SourceFile::new("lib.qz", "x = 1\nclass D\nend\n");
        let d = Diagnostic::error("`D` is already defined", Span::new(0, 7)).with_note(
            "the first definition is here",
            2,
            Span::new(6, 13),
        );
        assert_eq!(
            d.render_with(&main, &|i| (i == 2).then_some(&lib)),
            "app.qz:1:1: error: `D` is already defined\n  class D\n  ^^^^^^^\nlib.qz:2:1: note: the first definition is here\n  class D\n  ^^^^^^^\n"
        );
        assert_eq!(
            d.render(&main),
            "app.qz:1:1: error: `D` is already defined\n  class D\n  ^^^^^^^\n  note: the first definition is here\n"
        );
    }
}
