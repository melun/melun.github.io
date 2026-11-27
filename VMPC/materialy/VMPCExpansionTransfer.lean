import Std

namespace VMPC.ExpansionTransfer

-- Right-to-left composition. Simultaneously relabeling the public shift
-- and both inputs preserves and reflects a collision.
def relabel {α : Type} (c inv p : α → α) (x : α) := c (p (inv x))
def vmpc {α : Type} (s p : α → α) (x : α) := p (s (p (p x)))

theorem fixed_shift_collision_relabel {α : Type} (c inv s p q : α → α)
    (left : ∀ x, inv (c x) = x) :
    vmpc (relabel c inv s) (relabel c inv p) =
        vmpc (relabel c inv s) (relabel c inv q) ↔ vmpc s p = vmpc s q := by
  constructor
  · intro h
    funext x
    simpa only [vmpc, relabel, left] using congrArg inv (congrFun h (c x))
  · intro h
    funext x
    simpa only [vmpc, relabel, left] using congrArg c (congrFun h (inv x))

-- Translations of solutions into the centralizer are injective. Here
-- t0 is any fixed solution of r ∘ t = t ∘ v, and u is its inverse.
theorem solution_to_centralizer {α : Type} (r v t t0 u : α → α)
    (hu : ∀ x, u (t0 x) = x) (ht0u : ∀ x, t0 (u x) = x)
    (sol0 : ∀ x, r (t0 x) = t0 (v x)) (sol : ∀ x, r (t x) = t (v x)) :
    ∀ x, r (t (u x)) = t (u (r x)) := by
  intro x
  have inverse_relation := congrArg u (sol0 (u x))
  simp only [ht0u, hu] at inverse_relation
  rw [sol, inverse_relation]

theorem translate_solutions_injective {α : Type} (t1 t2 t0 u : α → α)
    (hu : ∀ x, u (t0 x) = x)
    (translated : ∀ x, t1 (u x) = t2 (u x)) : t1 = t2 := by
  funext x
  simpa only [hu] using translated (t0 x)

def square (x : Nat) := x * x

private theorem pair_le (a b : Nat) : 2 * a * b ≤ square a + square b := by
  unfold square
  rcases Nat.le_total a b with h | h
  · obtain ⟨k, hk⟩ := Nat.le.dest h
    subst b
    grind
  · obtain ⟨k, hk⟩ := Nat.le.dest h
    subst a
    grind

private theorem sum_cross (a : Nat) (xs : List Nat) :
    2 * a * xs.sum ≤ xs.length * square a + (xs.map square).sum := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    have h := pair_le a b
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.mul_add, Nat.succ_mul]
    grind

theorem sum_square_le (xs : List Nat) :
    square xs.sum ≤ xs.length * (xs.map square).sum := by
  induction xs with
  | nil => simp [square]
  | cons a as ih =>
    have cross := sum_cross a as
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.mul_add, Nat.succ_mul]
    unfold square at *
    grind


-- Give one list of preimages per output; a bad input marks its whole fiber.
-- A list of rows is enough to express all counts as natural numbers.
def badInputs (bad : α → Bool) (rows : List (List α)) : Nat :=
  (rows.map (fun row => row.countP bad)).sum

def markedSizes (bad : α → Bool) (rows : List (List α)) : List Nat :=
  (rows.filter (fun row => row.any bad)).map List.length

def collisionPairs (rows : List (List α)) : Nat :=
  (rows.map (fun row => square row.length)).sum

private theorem marked_rows_le (bad : α → Bool) (rows : List (List α)) :
    (markedSizes bad rows).length ≤ badInputs bad rows := by
  induction rows with
  | nil => simp [markedSizes, badInputs]
  | cons row rows ih =>
    by_cases hit : row.any bad = true
    · have pos : 0 < row.countP bad := by
        exact List.countP_pos_iff.mpr (List.any_eq_true.mp hit)
      simp only [markedSizes, badInputs, List.filter_cons, hit, ite_true,
        List.map_cons, List.sum_cons, List.length_map, List.length_cons] at ih ⊢
      omega
    · simp [markedSizes, badInputs, hit] at *
      omega

private theorem marked_pairs_le (bad : α → Bool) (rows : List (List α)) :
    ((markedSizes bad rows).map square).sum ≤ collisionPairs rows := by
  induction rows with
  | nil => simp [markedSizes, collisionPairs]
  | cons row rows ih =>
    by_cases hit : row.any bad = true <;> simp [markedSizes, collisionPairs, hit] at * <;> omega

-- Left side counts all inputs whose output also has some bad preimage,
-- then squares that count. The second factor counts ordered colliding pairs.
theorem preimage_transfer (bad : α → Bool) (rows : List (List α)) :
    square (markedSizes bad rows).sum ≤ badInputs bad rows * collisionPairs rows :=
  Nat.le_trans (sum_square_le _) (Nat.mul_le_mul (marked_rows_le bad rows) (marked_pairs_le bad rows))

end VMPC.ExpansionTransfer
