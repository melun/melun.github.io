import Std

/-!
Deterministic facts used in the experiments on determining sets.

`support_unique`: give the three slots of a chain positions p : Fin 3 → Nat in
a deduction order.  Call a slot supported when the other two come strictly
earlier.  At most one slot of a chain is supported, so every deduced entry
uses a chain of its own.  This is the counting step of the lower bound on
smallest determining sets.

`closure_absorb`: for any extensive, monotone and idempotent closure
operator, seeds that already lie in the closure of other seeds add nothing.
This justifies skipping such seeds in the exact search and dropping them in
reverse deletion.

`fact_le_prod`: suppose that before the i-th of g guesses at least g − i
positions are still unknown.  Then the product of the free-value counts is
at least g!.  So the planted-path state space of every guess-and-deduce rule
is at least log2 (d(P)!).
-/

namespace VMPC.Determining

theorem support_unique (p : Fin 3 → Nat) (i j : Fin 3) (hij : i ≠ j)
    (hi : ∀ k, k ≠ i → p k < p i) (hj : ∀ k, k ≠ j → p k < p j) : False := by
  have h1 := hi j (Ne.symm hij)
  have h2 := hj i hij
  omega

/-- Extensive, monotone and idempotent, for sets given as predicates. -/
def IsClosure {α : Type} (cl : (α → Prop) → (α → Prop)) : Prop :=
  (∀ A x, A x → cl A x) ∧
  (∀ A B, (∀ x, A x → B x) → ∀ x, cl A x → cl B x) ∧
  (∀ A x, cl (cl A) x → cl A x)

theorem closure_absorb {α : Type} (cl : (α → Prop) → (α → Prop)) (h : IsClosure cl)
    (A B : α → Prop) (hAB : ∀ x, A x → cl B x) : ∀ x, cl A x → cl B x := by
  intro x hx
  exact h.2.2 B x (h.2.1 A (cl B) hAB x hx)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- The product f 0 * f 1 * ... * f (g-1). -/
def prodTo (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | g + 1 => f 0 * prodTo (fun i => f (i + 1)) g

theorem fact_le_prod : ∀ (g : Nat) (f : Nat → Nat), (∀ i, i < g → g - i ≤ f i) →
    fact g ≤ prodTo f g := by
  intro g
  induction g with
  | zero => intro f _; exact Nat.le_refl 1
  | succ m ih =>
    intro f hf
    have h0 : m + 1 ≤ f 0 := by
      have := hf 0 (by omega)
      omega
    have hrest : fact m ≤ prodTo (fun i => f (i + 1)) m :=
      ih (fun i => f (i + 1)) (fun i hi => by
        have := hf (i + 1) (by omega)
        show m - i ≤ f (i + 1)
        omega)
    show (m + 1) * fact m ≤ f 0 * prodTo (fun i => f (i + 1)) m
    exact Nat.mul_le_mul h0 hrest

end VMPC.Determining
