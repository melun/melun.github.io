import Std.Tactic.BVDecide

namespace VMPC.LocalWeights

-- Three bits suffice for residues zero through five.
private abbrev Word := BitVec 3

private structure Table where
  a : Word
  b : Word
  c : Word
  d : Word
  e : Word
  f : Word
  deriving DecidableEq

private def readAt (p : Table) (x : Word) : Word :=
  if x = 0 then p.a else if x = 1 then p.b else if x = 2 then p.c
  else if x = 3 then p.d else if x = 4 then p.e else p.f

private def wellFormed (p : Table) : Prop :=
  p.a < 6 ∧ p.b < 6 ∧ p.c < 6 ∧ p.d < 6 ∧ p.e < 6 ∧ p.f < 6

private def next (x : Word) := if x = 5 then 0 else x + 1
private def output (p : Table) (x : Word) := readAt p (next (readAt p (readAt p x)))

private def hasTargetOutput (p : Table) : Prop :=
  output p 0 = 0 ∧ output p 1 = 2 ∧ output p 2 = 5 ∧
  output p 3 = 3 ∧ output p 4 = 1 ∧ output p 5 = 4

private def first : Table := ⟨4,3,0,2,1,5⟩
private def second : Table := ⟨5,2,0,4,3,1⟩
private def third : Table := ⟨5,3,0,2,4,1⟩

-- This covers all six-entry tables in range, including nonpermutations.
theorem all_completions (p : Table) (h : wellFormed p) :
    hasTargetOutput p ↔ p = first ∨ p = second ∨ p = third := by
  rcases p with ⟨a,b,c,d,e,f⟩
  simp [wellFormed, hasTargetOutput, output, readAt, next, first, second, third] at *
  bv_decide

private def pair (p : Table) := (readAt p 0, readAt p (readAt p 0))
private def entries (p : Table) := [p.a, p.b, p.c, p.d, p.e, p.f]

theorem distinct_permutations_and_choices :
    (entries first).Nodup ∧ (entries second).Nodup ∧ (entries third).Nodup ∧
    first ≠ second ∧ first ≠ third ∧ second ≠ third ∧
    pair first = (4,1) ∧ pair second = (5,1) ∧ pair third = (5,1) := by
  decide

end VMPC.LocalWeights
