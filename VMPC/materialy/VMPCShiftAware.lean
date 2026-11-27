import Std

/-!
Deterministic facts behind the shift-aware features in VMPC-shift-aware.txt.
Composition is read right to left: `output p s` is Q = P S P², so
Q(u) = P(S(P(P(u)))).  The successor condition at u is Q(u) = S(u); it says
that the shifted output H₀ = Q S⁻¹ fixes S(u).

* `fixed_state_iff`: when P fixes S(u), the condition at u holds exactly when
  P² fixes u.  With S(u) = x this is the signature of a fixed point of P at x:
  then Q(S⁻¹x) = x exactly when P² fixes S⁻¹x.
* `run_step`: a fixed point of P at u together with the condition at u forces
  a fixed point of P at S(u).  Contrapositive: when P does not fix S(u), the
  condition at u forces P(u) ≠ u.
* `fixed_pair`: fixed points of P at u and S(u) give the condition at u.
* `fixed_hit`: a fixed point of P at x gives P³(x) = x, the edge-hit
  criterion of VMPCSuccessor.lean.
* `near_cycle_left`, `near_cycle_split`: the 3-cycles x → x−2 → x−1 → x and
  x → x−1 → x+1 → x each make H₀ fix x. They also force a second value:
  Q(x) = x−2 for the first, Q(x+1) = x−1 for the second.

The probabilities built on these facts are written derivations.
-/

namespace VMPC.ShiftAware

def output {α : Type} (p s : α → α) (x : α) := p (s (p (p x)))

theorem fixed_state_iff {α : Type} (p s : α → α)
    (pinj : ∀ {a b}, p a = p b → a = b) (sinj : ∀ {a b}, s a = s b → a = b)
    (u : α) (hfix : p (s u) = s u) :
    output p s u = s u ↔ p (p u) = u := by
  unfold output
  constructor
  · intro h
    exact sinj (pinj (h.trans hfix.symm))
  · intro h
    rw [h, hfix]

theorem run_step {α : Type} (p s : α → α) (u : α)
    (hu : p u = u) (hq : output p s u = s u) : p (s u) = s u := by
  unfold output at hq
  rw [hu, hu] at hq
  exact hq

theorem free_state {α : Type} (p s : α → α) (u : α)
    (hfree : p (s u) ≠ s u) (hq : output p s u = s u) : p u ≠ u :=
  fun hu => hfree (run_step p s u hu hq)

theorem fixed_pair {α : Type} (p s : α → α) (u : α)
    (hu : p u = u) (hsu : p (s u) = s u) : output p s u = s u := by
  unfold output
  rw [hu, hu, hsu]

theorem fixed_hit {α : Type} (p : α → α) (x : α) (hx : p x = x) :
    p (p (p x)) = x := by
  rw [hx, hx, hx]

/-- The 3-cycle x → a → b → x with a = x−2 and b = x−1 (so S a = b, S b = x)
makes H₀ fix x, that is Q(x−1) = x, and gives Q(x) = x−2. -/
theorem near_cycle_left {α : Type} (p s : α → α) (x a b : α)
    (h1 : p x = a) (h2 : p a = b) (h3 : p b = x) (ha : s a = b) (hb : s b = x) :
    output p s b = x ∧ output p s x = a := by
  constructor
  · unfold output
    rw [h3, h1, ha, h3]
  · unfold output
    rw [h1, h2, hb, h1]

/-- The 3-cycle x → a → b → x with a = x−1 and b = x+1 (so S a = x, S x = b)
makes H₀ fix x and gives Q(x+1) = x−1. -/
theorem near_cycle_split {α : Type} (p s : α → α) (x a b : α)
    (h1 : p x = a) (h2 : p a = b) (h3 : p b = x) (ha : s a = x) (hx : s x = b) :
    output p s a = x ∧ output p s b = a := by
  constructor
  · unfold output
    rw [h2, h3, hx, h3]
  · unfold output
    rw [h3, h1, ha, h1]

end VMPC.ShiftAware
