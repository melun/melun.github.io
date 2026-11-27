import Std

/-!
Function-level facts behind the single-cycle filter calculation
(VMPC-single-cycle-filter.txt).  Composition is read right to left:
`output p shift` is Q = P S P² and `hidden p shift back` is T = P S P⁻¹,
where `back` is the inverse of `p`.

1. Relabeling.  Conjugating P, S and the inverse of P by a bijection σ sends
   Q to σ Q σ⁻¹ and T to σ T σ⁻¹.  The edge-hit event at σ x and every return
   time of σ x under the relabeled Q agree with those at x.  Hence the
   events H and "the Q-cycle through x has length j" are invariant under
   relabeling P, S and x together.

2. Splicing.  If π fixes a, t is injective with t a ≠ a and t u = a, delete a
   from t by sending u to t a.  When ℓ is the first return time of w = π⁻¹(u)
   under the shortened map, the first return time of a under t ∘ π is ℓ + 1.
   With t = T and π = P³ this says that, when P³(0) = 0, the Q-cycle through
   0 is the shortened cycle through w with 0 inserted.

The probabilistic steps that use these facts are written derivations.
-/

namespace VMPC.Filter

def output {α : Type} (p shift : α → α) (x : α) := p (shift (p (p x)))
def hidden {α : Type} (p shift back : α → α) (x : α) := p (shift (back x))

/-- The k-fold iterate of f. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

theorem iter_succ {α : Type} (f : α → α) (k : Nat) (x : α) :
    iter f (k + 1) x = f (iter f k x) := rfl

theorem iter_congr {α : Type} (f g : α → α) (h : ∀ y, f y = g y) (k : Nat) (x : α) :
    iter f k x = iter g k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ, iter_succ, ih, h]

/-- Relabeling a map by a bijection σ with inverse σinv. -/
def conj {α : Type} (σ σinv f : α → α) (x : α) := σ (f (σinv x))

theorem output_conj {α : Type} (σ σinv p shift : α → α)
    (left : ∀ x, σinv (σ x) = x) (y : α) :
    output (conj σ σinv p) (conj σ σinv shift) y = conj σ σinv (output p shift) y := by
  simp [output, conj, left]

theorem hidden_conj {α : Type} (σ σinv p shift back : α → α)
    (left : ∀ x, σinv (σ x) = x) (y : α) :
    hidden (conj σ σinv p) (conj σ σinv shift) (conj σ σinv back) y =
      conj σ σinv (hidden p shift back) y := by
  simp [hidden, conj, left]

/-- The relabeled inverse is an inverse of the relabeled permutation. -/
theorem conj_back {α : Type} (σ σinv p back : α → α)
    (left : ∀ x, σinv (σ x) = x) (right : ∀ x, σ (σinv x) = x)
    (pback : ∀ x, back (p x) = x) (x : α) :
    conj σ σinv back (conj σ σinv p x) = x := by
  simp [conj, left, right, pback]

theorem iter_conj {α : Type} (σ σinv f : α → α) (left : ∀ x, σinv (σ x) = x)
    (k : Nat) (x : α) : iter (conj σ σinv f) k (σ x) = σ (iter f k x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ, iter_succ, ih]; simp [conj, left]

theorem sigma_inj {α : Type} (σ σinv : α → α) (left : ∀ x, σinv (σ x) = x)
    {a b : α} (h : σ a = σ b) : a = b := by
  simpa [left] using congrArg σinv h

/-- The edge-hit event H at σ x for the relabeled data is H at x. -/
theorem hit_conj_iff {α : Type} (σ σinv p shift back : α → α)
    (left : ∀ x, σinv (σ x) = x) (x : α) :
    output (conj σ σinv p) (conj σ σinv shift) (σ x) =
        hidden (conj σ σinv p) (conj σ σinv shift) (conj σ σinv back) (σ x) ↔
      output p shift x = hidden p shift back x := by
  rw [output_conj σ σinv p shift left, hidden_conj σ σinv p shift back left]
  simp only [conj, left]
  exact ⟨sigma_inj σ σinv left, fun h => by rw [h]⟩

/-- Every return time of σ x under the relabeled Q is a return time of x
under Q, and conversely; so the Q-cycle lengths through σ x and x agree. -/
theorem output_return_conj_iff {α : Type} (σ σinv p shift : α → α)
    (left : ∀ x, σinv (σ x) = x) (k : Nat) (x : α) :
    iter (output (conj σ σinv p) (conj σ σinv shift)) k (σ x) = σ x ↔
      iter (output p shift) k x = x := by
  rw [iter_congr _ _ (output_conj σ σinv p shift left), iter_conj σ σinv _ left]
  exact ⟨sigma_inj σ σinv left, fun h => by rw [h]⟩

/-- The relabeled shift and its inverse can be used in place of S: Q = T P³
holds for any shift, so only conjugation-invariant data of S matter. -/
theorem output_factor {α : Type} (p shift back : α → α)
    (pback : ∀ x, back (p x) = x) (x : α) :
    output p shift x = hidden p shift back (p (p (p x))) := by
  simp [output, hidden, pback]

section Splice

variable {α : Type} [DecidableEq α]

/-- t with the label a deleted from its cycle: its predecessor u now maps to t a. -/
def deleteFrom (t : α → α) (a u : α) (x : α) : α := if x = u then t a else t x

/-- If ℓ ≥ 1 is the first return time of w under the shortened map
x ↦ deleteFrom t a u (π x), then ℓ + 1 is the first return time of a
under t ∘ π. -/
theorem splice_orbit (t π : α → α) (a u w : α)
    (tinj : ∀ {x y}, t x = t y → x = y) (πinj : ∀ {x y}, π x = π y → x = y)
    (tmove : t a ≠ a) (fix : π a = a) (pred : t u = a) (hw : π w = u)
    (ℓ : Nat) (hℓ : 1 ≤ ℓ)
    (ret : iter (fun x => deleteFrom t a u (π x)) ℓ w = w)
    (first : ∀ j, 1 ≤ j → j < ℓ → iter (fun x => deleteFrom t a u (π x)) j w ≠ w) :
    iter (fun x => t (π x)) (ℓ + 1) a = a ∧
      ∀ i, 1 ≤ i → i ≤ ℓ → iter (fun x => t (π x)) i a ≠ a := by
  have f1 : t (π w) = a := by rw [hw, pred]
  have f2 : t (π a) = deleteFrom t a u (π w) := by simp [deleteFrom, hw, fix]
  have f4 : ∀ y, deleteFrom t a u (π y) ≠ a := by
    intro y h
    unfold deleteFrom at h
    by_cases hy : π y = u
    · simp [hy] at h
      exact tmove h
    · simp [hy] at h
      exact hy (tinj (h.trans pred.symm))
  have f5 : ∀ y, y ≠ w → t (π y) = deleteFrom t a u (π y) := by
    intro y hy
    have hne : π y ≠ u := fun h => hy (πinj (h.trans hw.symm))
    simp [deleteFrom, hne]
  have agree : ∀ i, 1 ≤ i → i ≤ ℓ →
      iter (fun x => t (π x)) i a = iter (fun x => deleteFrom t a u (π x)) i w := by
    intro i
    induction i with
    | zero => intro h _; omega
    | succ i ih =>
      intro _ hi
      cases i with
      | zero => exact f2
      | succ i =>
        have step := ih (by omega) (by omega)
        have ne := first (i + 1) (by omega) (by omega)
        rw [iter_succ _ (i + 1) a, iter_succ _ (i + 1) w, step]
        exact f5 _ ne
  refine ⟨?_, ?_⟩
  · rw [iter_succ, agree ℓ hℓ (Nat.le_refl ℓ), ret]
    exact f1
  · intro i hi1 hi2
    rw [agree i hi1 hi2]
    cases i with
    | zero => omega
    | succ i => exact f4 _

end Splice

end VMPC.Filter
