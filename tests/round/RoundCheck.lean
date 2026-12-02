import Proofs.Cpp.Lib.Real

/-! Reads the lines of `round_hw.cpp` and checks that `roundP p (a op b)` is the hardware result. -/

open Proofs.Cpp

def val (n : Int) (e : Int) : Rat := (n : Rat) * pow2 e

def check (line : String) : Bool :=
  match line.splitOn " " with
  | [ps, op, an, ae, bn, be, rn, re] =>
    let p := ps.toNat!
    let a := val an.toInt! ae.toInt!
    let b := val bn.toInt! be.toInt!
    let r := val rn.toInt! re.toInt!
    let exact := if op = "+" then a + b else if op = "-" then a - b else if op = "*" then a * b else a / b
    roundP p exact == r
  | _ => false

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut bad := 0
  let mut total := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let l := line.trimRight
    if l.isEmpty then continue
    total := total + 1
    if !check l then
      bad := bad + 1
      if bad ≤ 5 then IO.println s!"mismatch: {l}"
  IO.println s!"checked {total}, mismatches {bad}"
  return (if bad == 0 && total > 0 then 0 else 1)
