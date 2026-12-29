//! `HTTP::Client` where the environment matters: `HTTP::Proxy.from_env`
//! (`tests/http/proxy_env.qz`, with the variables set here), a transport
//! installed for the whole program (`tests/http/transport.qz`), and, opt in,
//! a GET of `QUARZ_HTTP_PUBLIC_URL` through the environment's proxy (not
//! in CI). The rest of the client's tests are `std/test/http_client_test.qz`.

use std::path::{Path, PathBuf};
use std::process::Command;

fn program(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/http")
        .join(name)
}

const PROXY_VARS: [&str; 7] = [
    "REQUEST_METHOD",
    "https_proxy",
    "HTTPS_PROXY",
    "http_proxy",
    "HTTP_PROXY",
    "no_proxy",
    "NO_PROXY",
];

/// What `proxy_env.qz` prints (and its STDERR) with `vars` as the only
/// proxy variables.
fn from_env_err(vars: &[(&str, &str)]) -> (String, String) {
    from_env_for(vars, &[])
}

/// The same, for the targets `urls` (its four by default).
fn from_env_for(vars: &[(&str, &str)], urls: &[&str]) -> (String, String) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_quarz"));
    cmd.arg("run").arg(program("proxy_env.qz")).args(urls);
    for v in PROXY_VARS {
        cmd.env_remove(v);
    }
    for (k, v) in vars {
        cmd.env(k, v);
    }
    let out = cmd.output().expect("run quarz");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    (
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
    )
}

fn from_env(vars: &[(&str, &str)]) -> String {
    from_env_err(vars).0
}

#[test]
fn proxy_from_env() {
    assert_eq!(from_env(&[]), "nil\n");
    assert_eq!(
        from_env(&[
            ("https_proxy", "http://u:p@proxy:3128"),
            ("NO_PROXY", "localhost, .internal")
        ]),
        "[\"http://u:p@proxy:3128\", nil, [\"localhost\", \".internal\"]]\n\
         https://example.com/ -> http://u:p@proxy:3128\n\
         http://example.com/ -> direct\n\
         https://api.internal/ -> direct\n\
         http://localhost:8080/ -> direct\n"
    );
    // Upper case too; lower case first; a URL without a scheme is http.
    assert_eq!(
        from_env(&[
            ("HTTPS_PROXY", "upper:1"),
            ("https_proxy", "lower:2"),
            ("HTTP_PROXY", "plain:3"),
            ("no_proxy", "*")
        ]),
        "[\"http://lower:2\", \"http://plain:3\", [\"*\"]]\n\
         https://example.com/ -> direct\n\
         http://example.com/ -> direct\n\
         https://api.internal/ -> direct\n\
         http://localhost:8080/ -> direct\n"
    );
    // httpoxy: HTTP_PROXY is ignored in a CGI program; http_proxy is not.
    assert_eq!(
        from_env(&[("HTTP_PROXY", "http://p:8080"), ("REQUEST_METHOD", "GET")]),
        "nil\n"
    );
    // A proxy that is not http: ignored, with one warning.
    let (out, err) = from_env_err(&[
        ("https_proxy", "socks5://p:1080"),
        ("http_proxy", "https://p:443"),
    ]);
    assert_eq!(out, "nil\n");
    assert_eq!(err.lines().count(), 1, "{err}");
    assert!(err.contains("https_proxy ignored"), "{err}");
    assert_eq!(
        from_env(&[("http_proxy", "http://p:8080"), ("REQUEST_METHOD", "GET")]),
        "[nil, \"http://p:8080\", []]\n\
         https://example.com/ -> direct\n\
         http://example.com/ -> http://p:8080\n\
         https://api.internal/ -> direct\n\
         http://localhost:8080/ -> http://p:8080\n"
    );
    assert_eq!(
        from_env(&[("http_proxy", "http://p:8080")]),
        "[nil, \"http://p:8080\", []]\n\
         https://example.com/ -> direct\n\
         http://example.com/ -> http://p:8080\n\
         https://api.internal/ -> direct\n\
         http://localhost:8080/ -> http://p:8080\n"
    );
}

/// Networks in `no_proxy` from the environment (#1692): as curl reads
/// it, a comma-separated list with CIDR entries.
#[test]
fn proxy_from_env_with_networks() {
    let (out, _) = from_env_for(
        &[
            ("http_proxy", "http://p:8080"),
            ("no_proxy", "127.0.0.0/8, ::1, 10.0.0.0/33"),
        ],
        &[
            "http://127.0.0.2/",
            "http://[::1]:8080/",
            "http://10.0.0.1/",
        ],
    );
    assert_eq!(
        out,
        "[nil, \"http://p:8080\", [\"127.0.0.0/8\", \"::1\", \"10.0.0.0/33\"]]\n\
         http://127.0.0.2/ -> direct\n\
         http://[::1]:8080/ -> direct\n\
         http://10.0.0.1/ -> http://p:8080\n"
    );
}

/// A transport installed for the program, interpreted and compiled
/// (`tests/http/transport.qz`; a client's own is
/// `std/test/http_transport_test.qz`).
#[test]
fn a_transport_installed_for_the_program() {
    let expected = "true\nfalse\nprogram /early\nprogram /module\nprogram /late\nown /own\n\
                    `allow_address` is for the client's own connections: \
                    an HTTP::Transport cannot honour it\n\
                    `tls` is for the client's own connections: \
                    an HTTP::Transport cannot honour it\n\
                    `proxy` is for the client's own connections: \
                    an HTTP::Transport cannot honour it\n\
                    an HTTP::Transport is installed already\nprogram /still\n";
    let run = |cmd: &mut Command| {
        for v in PROXY_VARS {
            cmd.env_remove(v);
        }
        let out = cmd.output().expect("run the program");
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).unwrap()
    };
    let quarz = env!("CARGO_BIN_EXE_quarz");
    let source = program("transport.qz");
    assert_eq!(run(Command::new(quarz).arg("run").arg(&source)), expected);
    let exe =
        Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("transport-{}", std::process::id()));
    run(Command::new(quarz)
        .arg("build")
        .arg(&source)
        .arg("-o")
        .arg(&exe));
    let printed = run(&mut Command::new(&exe));
    let _ = std::fs::remove_file(&exe);
    assert_eq!(printed, expected);
}

/// The `User-Agent` names this version.
#[test]
fn user_agent_names_the_version() {
    let http =
        std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/http.qz"))
            .unwrap();
    let want = format!("USER_AGENT = \"quarz-http/{}\"", env!("CARGO_PKG_VERSION"));
    assert!(http.contains(&want), "std/http.qz should have {want}");
}

#[test]
fn public_host() {
    let Ok(url) = std::env::var("QUARZ_HTTP_PUBLIC_URL") else {
        return;
    };
    let out = Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("run")
        .arg(program("public.qz"))
        .arg(&url)
        .output()
        .expect("run quarz");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "2\n\"HTTP/1.1\"\n\"https\"\n"
    );
}
