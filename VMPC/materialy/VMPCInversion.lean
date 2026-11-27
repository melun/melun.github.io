import Std

/-!
Deterministic facts used in the experiments on inversion costs.  Composition is read right
to left: `output p shift x = p (shift (p (p x)))` is Q = P S P².

`forward`, `middle` and `backward` are the three deduction rules used by
invert_vmpc.c.  For a chain x ↦ a = P x ↦ b = P a with P (b+1) = Q x, any two
of the entries P x = a, P a = b, P (b+1) = Q x determine the third.  Each
theorem says that every injective p with output q satisfies the entry the
rule deduces.  So a deduction never discards a preimage, a contradiction
shows that no preimage extends the current guesses, and exhaustive search
over guesses finds every preimage.

`planted_unique` and `planted_section` concern any inverter r that maps
outputs to inputs.  The inputs p with r (f p) = p map injectively to outputs
y, and every y with f (r y) = y arises from p = r y.  Counting then gives
Pr[r (F P) = P] = |{y : F (r y) = y}| / n! for uniform P; this counting step
is a written derivation.
-/

namespace VMPC.Inversion

def output {α : Type} (p shift : α → α) (x : α) := p (shift (p (p x)))

theorem forward {α : Type} (p shift q : α → α)
    (hq : ∀ x, output p shift x = q x) {x a b : α}
    (h1 : p x = a) (h2 : p a = b) : p (shift b) = q x := by
  rw [← h2, ← h1]
  exact hq x

theorem middle {α : Type} (p shift q : α → α)
    (hq : ∀ x, output p shift x = q x)
    (pinj : ∀ {u v}, p u = p v → u = v) {x a c : α}
    (h1 : p x = a) (h3 : p c = q x) : shift (p a) = c := by
  apply pinj
  rw [h3, ← h1]
  exact hq x

theorem backward {α : Type} (p shift q : α → α)
    (hq : ∀ x, output p shift x = q x)
    (pinj : ∀ {u v}, p u = p v → u = v)
    (sinj : ∀ {u v}, shift u = shift v → u = v) {x a b c : α}
    (h3 : p c = q x) (h2 : p a = b) (hb : shift b = c) : p x = a := by
  apply pinj
  apply sinj
  apply pinj
  rw [h2, hb, h3]
  exact hq x

theorem planted_unique {α β : Type} (f : α → β) (r : β → α) {p₁ p₂ : α}
    (h₁ : r (f p₁) = p₁) (h₂ : r (f p₂) = p₂) (h : f p₁ = f p₂) : p₁ = p₂ :=
  calc p₁ = r (f p₁) := h₁.symm
    _ = r (f p₂) := by rw [h]
    _ = p₂ := h₂

theorem planted_section {α β : Type} (f : α → β) (r : β → α) {y : β}
    (hy : f (r y) = y) : r (f (r y)) = r y := by
  rw [hy]

end VMPC.Inversion
