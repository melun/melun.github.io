import Std

namespace VMPC.Fibers

-- Right-to-left composition. These inverse identities hold for permutations.
theorem collision_forces_conjugacy {α : Type} (p q s pInv qInv sInv : α → α)
    (p_right : ∀ x, p (pInv x) = x) (q_left : ∀ x, qInv (q x) = x)
    (s_left : ∀ x, sInv (s x) = x)
    (collision : ∀ x, p (s (p (p x))) = q (s (q (q x)))) (x : α) :
    sInv (qInv (p (s x))) = q (q (pInv (pInv x))) := by
  have h := congrArg (fun y => sInv (qInv y)) (collision (pInv (pInv x)))
  simpa only [p_right, q_left, s_left] using h

-- Each row holds one output's list of preimages and the candidate returned
-- for that output. Fix the algorithm's random coins before making the rows.
structure Row (α : Type) where
  preimages : List α
  guess : α

def validCount [DecidableEq α] (row : Row α) : Nat :=
  if row.guess ∈ row.preimages then row.preimages.length else 0

def exactCount [DecidableEq α] (row : Row α) : Nat :=
  row.preimages.count row.guess

def tailCount (cutoff : Nat) (row : Row α) : Nat :=
  if cutoff < row.preimages.length then row.preimages.length else 0

theorem one_row [DecidableEq α] (r : Row α) (cutoff : Nat) :
    validCount r ≤ cutoff * exactCount r + tailCount cutoff r := by
  by_cases hit : r.guess ∈ r.preimages
  · have one : 1 ≤ exactCount r := List.count_pos_iff.mpr hit
    have lower := Nat.mul_le_mul_left cutoff one
    by_cases large : cutoff < r.preimages.length
    · simp [validCount, tailCount, hit, large]
    · simp [validCount, tailCount, hit, large]
      omega
  · simp [validCount, hit]

theorem recovery_bound [DecidableEq α] (rows : List (Row α)) (cutoff : Nat) :
    (rows.map validCount).sum ≤
      cutoff * (rows.map exactCount).sum + (rows.map (tailCount cutoff)).sum := by
  induction rows with
  | nil => simp
  | cons r rest ih =>
    have head := one_row r cutoff
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

end VMPC.Fibers
