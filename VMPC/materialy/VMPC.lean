import Std

namespace VMPC

-- VMPC1 with its public shift supplied explicitly.
def withShift {α : Type} (shift p : α → α) (x : α) : α :=
  p (shift (p (p x)))

-- A rotation by a maps to a rotation by 3a + 1 at every positive size.
theorem rotation_image {n : Nat} [NeZero n] (a : Fin n) :
    withShift (fun y => y + 1) (fun y => y + a) =
      (fun x => x + (a + a + a + 1)) := by
  funext x
  unfold withShift
  grind

-- Exact output criterion for the involution case of Kulesza, section 3.1.
theorem has_involution_preimage_iff {α : Type} (shift back d : α → α)
    (forward : ∀ x, shift (back x) = x) (backward : ∀ x, back (shift x) = x) :
    (∃ p, (∀ x, p (p x) = x) ∧ withShift shift p = d) ↔
      ∀ x, d (back (d (back x))) = x := by
  constructor
  · rintro ⟨p, hp, rfl⟩ x
    simp only [withShift, hp, forward]
  · intro h
    refine ⟨fun x => d (back x), h, ?_⟩
    funext x
    simp only [withShift, h, backward]

-- The three-point instance. Addition on Fin 3 wraps modulo 3.
def transform (p : Fin 3 → Fin 3) (x : Fin 3) : Fin 3 :=
  withShift (fun y => y + 1) p x

def rotation (a x : Fin 3) : Fin 3 := x + a

-- Every output of a rotation has a unique input.
theorem rotations_are_permutations :
    ∀ a y : Fin 3, ∃ x : Fin 3,
      rotation a x = y ∧ ∀ z : Fin 3, rotation a z = y → z = x := by
  decide

theorem rotations_are_distinct (a b : Fin 3) (h : a ≠ b) :
    rotation a ≠ rotation b := by
  intro heq
  have atZero := congrFun heq (0 : Fin 3)
  have separates : ∀ i j : Fin 3, rotation i 0 = rotation j 0 → i = j := by
    decide
  exact h (separates a b atZero)

-- All three distinct rotations give the same VMPC output.
theorem rotations_have_common_image (a : Fin 3) :
    transform (rotation a) = rotation 1 := by
  have pointwise : ∀ i x : Fin 3, transform (rotation i) x = rotation 1 x := by
    decide
  exact funext (pointwise a)


-- The extra local involution hypothesis makes a block entry recoverable.
theorem local_involution_entry {α : Type} (shift p : α → α) (x : α)
    (hx : p (p x) = x) : withShift shift p x = p (shift x) := by
  simp [withShift, hx]

namespace Blocks

-- Entries in table order, starting at zero.
private def first : Fin 6 → Fin 6 :=
  (#v[1, 2, 0, 4, 3, 5] : Vector (Fin 6) 6).get

private def second : Fin 6 → Fin 6 :=
  (#v[1, 3, 0, 2, 4, 5] : Vector (Fin 6) 6).get

private def entry (choice : Bool) := if choice then second else first

theorem six_point_certificate :
    (∀ b y, ∃ x, entry b x = y ∧ ∀ z, entry b z = y → z = x) ∧
    (∀ b x, (entry b x < 5) ↔ x < 5) ∧
    (∀ x : Fin 6, x < 5 → (first x = second x ↔ x = 0 ∨ x = 2)) ∧
    (∀ b x, withShift (fun y : Fin 6 => y + 1) (entry b) x =
      (#v[4, 2, 0, 3, 5, 1] : Vector (Fin 6) 6).get x) := by
  decide

-- (block, offset) in lexicographic order encodes the residue 6*block + offset.
def blockShift {k : Nat} [NeZero k] (v : Fin k × Fin 6) : Fin k × Fin 6 :=
  if v.2 = 5 then (v.1 + 1, 0) else (v.1, v.2 + 1)

-- The shift on pairs really is addition of one modulo the total size.
def index {k : Nat} (v : Fin k × Fin 6) : Nat := 6 * v.1.val + v.2.val

theorem index_blockShift {k : Nat} [NeZero k] (v : Fin k × Fin 6) :
    index (blockShift v) = (index v + 1) % (6 * k) := by
  obtain ⟨i, j⟩ := v
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : j = 5
  · subst j
    change 6 * ((i.val + 1 % k) % k) = (6 * i.val + 5 + 1) % (6 * k)
    rw [Nat.add_mod_mod]
    by_cases last : i.val + 1 = k
    · rw [last, Nat.mod_self, show 6 * i.val + 5 + 1 = 6 * k by omega, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < k),
          Nat.mod_eq_of_lt (by omega : 6 * i.val + 5 + 1 < 6 * k)]
      omega
  · have hj' : j.val ≠ 5 := fun he => h (Fin.ext he)
    simp only [index, blockShift, h, ite_false, Fin.val_add, Fin.val_one]
    rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < 6),
        Nat.mod_eq_of_lt (by omega : 6 * i.val + j.val + 1 < 6 * k)]
    omega

def tiled {k : Nat} (choices : Fin k → Bool) (v : Fin k × Fin 6) : Fin k × Fin 6 :=
  (v.1, entry (choices v.1) v.2)

theorem tiled_permutation {k : Nat} (c : Fin k → Bool) (y : Fin k × Fin 6) :
    ∃ x, tiled c x = y ∧ ∀ z, tiled c z = y → z = x := by
  obtain ⟨i, j⟩ := y
  obtain ⟨x, hx, hu⟩ := six_point_certificate.1 (c i) j
  refine ⟨(i, x), Prod.ext rfl hx, ?_⟩
  rintro ⟨i', z⟩ hz
  have hi := congrArg Prod.fst hz
  change i' = i at hi
  subst i'
  exact Prod.ext rfl (hu z (congrArg Prod.snd hz))

theorem tiled_distinct_choices {k : Nat} (a b : Fin k → Bool)
    (h : tiled a = tiled b) : a = b := by
  funext i
  have he := congrArg Prod.snd (congrFun h (i, 1))
  change entry (a i) 1 = entry (b i) 1 at he
  have distinguish : ∀ u v, entry u 1 = entry v 1 → u = v := by decide
  exact distinguish _ _ he

theorem tiled_common_output {k : Nat} [NeZero k] (c : Fin k → Bool) :
    withShift blockShift (tiled c) =
      withShift blockShift (tiled (fun _ : Fin k => false)) := by
  have sameBoundary : ∀ b x, (entry b (entry b x) = 5) ↔ x = 5 := by decide
  have sameFirst : ∀ b, entry b 0 = 1 := by decide
  funext v
  obtain ⟨i, x⟩ := v
  by_cases hx : x = 5
  · subst x
    simp only [withShift, tiled, blockShift, (sameBoundary _ _).mpr rfl,
      ite_true, sameFirst]
  · have stays : ∀ b, entry b (entry b x) ≠ 5 := fun b h => hx ((sameBoundary b x).mp h)
    simp only [withShift, tiled, blockShift, stays, ite_false]
    apply congrArg (Prod.mk i)
    exact (six_point_certificate.2.2.2 (c i) x).trans
      (six_point_certificate.2.2.2 false x).symm

end Blocks

-- Any finite prefix of a family can agree exactly with a family whose
-- remaining members are the identity. Returning the output then inverts it.
def identityTail {α : Nat → Type} (f : (n : Nat) → α n → α n)
    (bound n : Nat) (x : α n) : α n :=
  if n ≤ bound then f n x else x

theorem finite_agreement_easy_tail {α : Nat → Type}
    (f : (n : Nat) → α n → α n) (bound : Nat) :
    (∀ n, n ≤ bound → identityTail f bound n = f n) ∧
    (∀ n, bound < n → ∀ y, identityTail f bound n y = y) := by
  constructor
  · intro n hn
    funext x
    simp [identityTail, hn]
  · intro n hn y
    simp [identityTail, Nat.not_le_of_gt hn]

end VMPC
