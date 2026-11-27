import Std

/-! Algebraic identities used in the single-cycle-output analysis.
The permutation counting and probability bounds belong to the written proof.
-/
namespace VMPC.CycleOrder

variable {α β : Type}

def output (p s : α → α) (x : α) := p (s (p (p x)))
def hidden (p s back : α → α) (x : α) := p (s (back x))
def cube (p : α → α) (x : α) := p (p (p x))

-- For fixed p, the change of variable from s to q has inverse F_q(p⁻¹).
-- In particular every preimage p for (s,q) pairs with p⁻¹ for (q,s).
theorem shift_output_duality (p back s q : α → α)
    (left : ∀ x, back (p x) = x) (right : ∀ x, p (back x) = x) :
    output p s = q ↔ output back q = s := by
  constructor
  · rintro rfl
    funext x
    simp only [output, left, right]
  · rintro rfl
    funext x
    simp only [output, left, right]

theorem hidden_from_output (p back s : α → α)
    (right : ∀ x, p (back x) = x) :
    hidden p s back = output p s ∘ cube back := by
  funext x
  simp only [hidden, output, cube, Function.comp_apply, right]

-- Once q and a proposed hidden cycle t are given, the required cube is t⁻¹q.
theorem hidden_hit_iff_cube (p back s t tInv : α → α)
    (left : ∀ x, back (p x) = x) (right : ∀ x, p (back x) = x)
    (tLeft : ∀ x, tInv (t x) = x) (tRight : ∀ x, t (tInv x) = x) :
    hidden p s back = t ↔ cube p = tInv ∘ output p s := by
  constructor
  · intro h
    funext x
    have h' := congrArg tInv (congrFun h (cube p x))
    simpa only [hidden, cube, output, Function.comp_apply, left, tLeft] using h'.symm
  · intro h
    funext x
    have h' := congrArg t (congrFun h (cube back x))
    simpa only [hidden, cube, output, Function.comp_apply, right, tRight] using h'.symm

-- Changing the position from x to p³(x) pairs the matching entries bijectively.
theorem hidden_entry_iff_cube_entry (p back s t tInv : α → α) (x : α)
    (left : ∀ z, back (p z) = z)
    (tLeft : ∀ z, tInv (t z) = z) (tRight : ∀ z, t (tInv z) = z) :
    hidden p s back (cube p x) = t (cube p x) ↔
      cube p x = tInv (output p s x) := by
  have eq : hidden p s back (cube p x) = output p s x := by
    simp only [hidden, cube, left, output]
  rw [eq]
  constructor
  · intro h
    simpa only [tLeft] using (congrArg tInv h).symm
  · intro h
    simpa only [tRight] using (congrArg t h).symm

-- e lists the labels in output-cycle order, and k sends a label to its index.
def inCoordinates (e : β → α) (k : α → β) (p : α → α) (i : β) := k (p (e i))

theorem cycle_order_equation (p s q : α → α) (e : β → α) (k : α → β)
    (next : β → β) (ek : ∀ x, e (k x) = x) (ke : ∀ i, k (e i) = i)
    (order : ∀ i, q (e i) = e (next i)) :
    output p s = q ↔ output (inCoordinates e k p) (inCoordinates e k s) = next := by
  constructor
  · intro h
    funext i
    have eq := congrArg k (congrFun h (e i))
    simpa only [output, inCoordinates, ek, order, ke] using eq
  · intro h
    funext x
    have eq := congrArg e (congrFun h (k x))
    have ord := order (k x)
    simp only [output, inCoordinates, ek] at eq ord
    exact eq.trans ord.symm

def iter (a : α → α) : Nat → α → α
  | 0, x => x
  | i+1, x => a (iter a i x)

-- A known hidden cycle and one anchor determine p along the full s-orbit.
theorem anchored_recovery (p s back t : α → α) (x : α)
    (left : ∀ z, back (p z) = z) (hit : hidden p s back = t)
    (i : Nat) : p (iter s i x) = iter t i (p x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have step := congrFun hit (p (iter s i x))
    simpa only [hidden, left, iter, ← ih] using step

end VMPC.CycleOrder
