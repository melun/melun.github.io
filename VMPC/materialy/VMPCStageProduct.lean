import Std

/-!
A finite counterexample to the inference from strictly subunit conditional
probabilities at linearly many stages to a negligible product. There are n
equally likely labels. At each stage remove the largest surviving label.
After n − 1 stages, exactly one label remains. The conditional probabilities
are represented by their integer numerators and positive denominators.
-/

namespace VMPC.StageProduct

def survivors (n j : Nat) : List Nat := List.range (n - j)

theorem counts (n j : Nat) : (survivors n j).length = n - j := by
  simp [survivors]

theorem nested {n j x : Nat} (h : x ∈ survivors n (j+1)) :
    x ∈ survivors n j := by
  simp only [survivors, List.mem_range] at h ⊢
  omega

-- This certifies 0 < Pr[next | current] < 1 at each of the n − 1 stages.
theorem step_counts {n j : Nat} (h : j+1 < n) :
    0 < (survivors n (j+1)).length ∧
    (survivors n (j+1)).length < (survivors n j).length := by
  simp only [counts]
  omega

def numerator (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => numerator n j * (survivors n (j+1)).length

def denominator (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => denominator n j * (survivors n j).length

theorem denominator_pos {n j : Nat} (hj : j ≤ n) : 0 < denominator n j := by
  induction j with
  | zero => simp [denominator]
  | succ j ih =>
    apply Nat.mul_pos (ih (by omega))
    rw [counts]
    omega

theorem telescope (n j : Nat) :
    numerator n j * n = denominator n j * (n - j) := by
  induction j with
  | zero => simp [numerator, denominator]
  | succ j ih =>
    simp only [numerator, denominator, counts]
    calc
      (numerator n j * (n - (j+1))) * n =
          (numerator n j * n) * (n - (j+1)) := by ac_rfl
      _ = (denominator n j * (n - j)) * (n - (j+1)) := by rw [ih]

-- Both denominators are positive. The last identity is exactly
-- (product of all n−1 conditional probabilities) = 1/n, cross-multiplied.
theorem final_product {n : Nat} (hn : 0 < n) :
    (survivors n (n-1)).length = 1 ∧
    0 < denominator n (n-1) ∧
    numerator n (n-1) * n = denominator n (n-1) := by
  have one : n - (n-1) = 1 := by omega
  refine ⟨(counts n (n-1)).trans one, denominator_pos (by omega), ?_⟩
  simpa only [one, Nat.mul_one] using telescope n (n-1)

end VMPC.StageProduct
