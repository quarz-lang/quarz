import QuarzCore
import QuarzCore.Conformance

open QuarzCore

/-- `quarz check --tree FILE | lake exe conformance [--dump | --run]`: whether the model
accepts the program the Rust checker accepted (exit 1 if not), or why it
is outside the model's range (exit 0, "out of range"). -/
def main (args : List String) : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  let j ← match Lean.Json.parse input with
    | .ok j => pure j
    | .error e => IO.eprintln s!"conformance: not JSON: {e}"; return 2
  match Conformance.program j with
  | .error why =>
    if why.startsWith "disagree" then
      IO.println s!"disagrees: {why}"
      return 1
    IO.println s!"out of range: {why}"
    return 0
  | .ok P =>
    if P.check then
      -- `--run`: what the program's top level evaluates to in the model,
      -- with built-in calls answering nothing (so only a program whose
      -- last expression is an `Int` literal reached through the
      -- program's own calls says anything; the model's strings have no
      -- contents): which method a call ran (README, `chain/`).
      if args.contains "--run" then
        match run P ⟨fun _ _ _ => none, fun _ _ _ => none⟩ 100000 with
        | .ok (.int n) _ => IO.println s!"{n}"
        | r => IO.println s!"no value: {repr r}"
        return 0
      IO.println "agrees"
      -- `--dump`: the generic methods as translated (to read what an
      -- agreement is about).
      if args.contains "--dump" then
        for mt in P.methods do
          unless mt.tparams.isEmpty do IO.println (repr mt)
      return 0
    else
      -- Which method the model rejects.
      let bad := (P.main :: P.methods).filter fun mt =>
        !(P.wfMethod mt && P.checkMethod mt && P.wfBounds mt && P.wfTparams mt && P.wfScope mt)
      -- (An extension's method or a function by its own name, the
      -- suffix after the last `@`, `name@ext<k>` or `name@fn`, dropped (a
      -- function once, not per copy); `-@` is a name.)
      let rec shown (n : String) (fuel : Nat := 8) : String :=
        match fuel, (n.splitOn "@").reverse with
        | k + 1, last :: rest@(_ :: _) =>
          if last == "fn" || ["ext", "t", "d", "k", "of", "f", "λ"].any (last.startsWith ·) then
            shown ("@".intercalate rest.reverse) k
          else n
        | _, _ => n
      IO.println s!"disagrees: {(bad.map fun mt => shown mt.name).eraseDups}"
      if args.contains "--dump" then
        for mt in bad do IO.println (repr mt)
      return 1
