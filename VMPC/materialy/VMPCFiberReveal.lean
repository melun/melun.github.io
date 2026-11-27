import Std

/-!
Along a transcript of true answers, a fiber of compatible inputs shrinks
from size `m` through the subsequent sizes in `xs`. An answer of conditional
probability at most one half for a uniform compatible input discards at
least half the candidates. The results here count those steps using only
natural numbers. The uniform-input interpretation and the bound on the
average VMPC1 fiber size belong to the accompanying written argument.
-/

namespace VMPC.FiberReveal

def Shrinks (m : Nat) : List Nat → Prop
  | [] => True
  | k :: xs => k ≤ m ∧ Shrinks k xs

def finalSize (m : Nat) : List Nat → Nat
  | [] => m
  | k :: xs => finalSize k xs

def halfSteps (m : Nat) : List Nat → Nat
  | [] => 0
  | k :: xs => if 2 * k ≤ m then halfSteps k xs + 1 else halfSteps k xs

theorem remaining_times_pow_le (m : Nat) (xs : List Nat) (h : Shrinks m xs) :
    2 ^ halfSteps m xs * finalSize m xs ≤ m := by
  induction xs generalizing m with
  | nil => simp [halfSteps, finalSize]
  | cons k xs ih =>
    obtain ⟨step_le, rest⟩ := h
    have tail_bound := ih k rest
    by_cases split : 2 * k ≤ m
    · simp only [halfSteps, finalSize, ite_eq_left split, Nat.pow_succ]
      calc
        2 ^ halfSteps k xs * 2 * finalSize k xs
            = 2 * (2 ^ halfSteps k xs * finalSize k xs) := by ac_rfl
        _ ≤ 2 * k := Nat.mul_le_mul_left 2 tail_bound
        _ ≤ m := split
    · simpa only [halfSteps, finalSize, ite_eq_right split] using
        (Nat.le_trans tail_bound step_le)

theorem pow_half_steps_le_start (m : Nat) (xs : List Nat)
    (h : Shrinks m xs) (realized : 1 ≤ finalSize m xs) :
    2 ^ halfSteps m xs ≤ m := by
  calc
    2 ^ halfSteps m xs = 2 ^ halfSteps m xs * 1 := by simp
    _ ≤ 2 ^ halfSteps m xs * finalSize m xs := Nat.mul_le_mul_left _ realized
    _ ≤ m := remaining_times_pow_le m xs h

end VMPC.FiberReveal
