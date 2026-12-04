import QuarzCore.Fuzz

open QuarzCore QuarzCore.Fuzz Plausible

/-- `fuzz [N]`: N random programs (default 20000); fails on the first
checked one that gets stuck. -/
def main (args : List String) : IO UInt32 := do
  let n := (args.head? >>= String.toNat?).getD 20000
  let mut checked := 0
  let mut inits := 0
  let mut boxes := 0
  let mut variance := 0
  let mut bounded := 0
  let mut ownParams := 0
  let mut classTests := 0
  let mut ended := 0
  for i in [0:n] do
    let body ← Gen.run (genExpr 5) (i % 30 + 5)
    -- One program in four with a generated `D#initialize`, one in four
    -- opening with uses of the boxes, one in eight a variance scenario,
    -- one in eight a test of the class alone.
    let P ← match i % 4 with
      | 1 => do pure (program (.seq (.new 4 [] [.int 3]) body) (← Gen.run (genInit 3) (i % 20 + 3)))
      | 2 => do pure (program (.seq (.assign "x" .nil)
          (.seq (← Gen.run (genBox 4) (i % 25 + 4)) (.seq (.var "x" [.int, .nil]) body))))
      -- (Half of these: one test of the class alone, of a value made
      -- in one of its ways.)
      | 3 => do
        if i % 8 == 7 then pure (program (.seq (.assign "x" .nil) (← Gen.run genClassTest (i % 20 + 3))))
        else pure (program (.seq (.assign "x" .nil) (← Gen.run (genVarSeq (i % 7 + 3)) 1)))
      -- (One in sixteen: calls of the methods with type parameters of
      -- their own, half of them followed by the random body.)
      | _ =>
        if i % 16 == 4 then pure (program (tpPre (.seq (← Gen.run (genTpSeq (i % 9 + 3)) 1)
          (if i % 32 == 4 then body else .nil))))
        else pure (program body)
    if P.check then
      checked := checked + 1
      if i % 4 == 1 then inits := inits + 1
      if i % 4 == 2 then boxes := boxes + 1
      if i % 16 == 4 then ownParams := ownParams + 1
      if i % 4 == 3 && i % 8 != 7 then variance := variance + 1
      if ((toString (repr P.main.body)).splitOn "\"inc\"").length > 1 then bounded := bounded + 1
      if ((toString (repr P.main.body)).splitOn "Expr.isC").length > 1 then classTests := classTests + 1
      match run P oracle 500 with
      | .stuck =>
        IO.eprintln s!"stuck: {repr P.main.body}\n{repr ((P.methods.find? (·.owner == 4)).map (·.body))}"
        return 1
      | .ok .. | .raised .. | .returned .. => ended := ended + 1
      | .broke .. | .nexted .. =>
        IO.eprintln s!"a break out of the program: {repr P.main.body}"
        return 1
      | .timeout => pure ()
  IO.println s!"{n} programs, {checked} checked ({inits} with a generated initialize, {boxes} with the boxes, {variance} variance scenarios, {bounded} with a call of a method with bounds of its own, {ownParams} with calls of methods with type parameters of their own, {classTests} with a test of the class alone), {ended} of them ended; none stuck"
  return 0
