import Std

namespace VMPC.Probability

-- count j is the number of equally weighted runs satisfying the first j
-- conditions of a proposed proof. Only positive counts need a conditional
-- probability; the count inequality also covers an empty prefix event.
theorem prefix_halving (count : Nat → Nat) (stages : Nat)
    (halves : ∀ j, j < stages → 2 * count (j+1) ≤ count j) :
    2 ^ stages * count stages ≤ count 0 := by
  induction stages with
  | zero => simp
  | succ k ih =>
    have earlier := ih (fun j hj => halves j (Nat.lt_trans hj (Nat.lt_succ_self _)))
    have last := Nat.mul_le_mul_left (2 ^ k) (halves k (Nat.lt_succ_self _))
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans last earlier

-- A separate hypothesis relates successful runs to the final event.
theorem success_bound (count : Nat → Nat) (stages successes : Nat)
    (halves : ∀ j, j < stages → 2 * count (j+1) ≤ count j)
    (covered : successes ≤ count stages) :
    2 ^ stages * successes ≤ count 0 :=
  Nat.le_trans (Nat.mul_le_mul_left _ covered) (prefix_halving count stages halves)

end VMPC.Probability
