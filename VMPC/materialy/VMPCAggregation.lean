import Std

/-!
A deterministic fact behind VMPC-aggregation.txt.  Composition is read right
to left: `output p shift` is Q = P S P² and `hidden p shift back` is the hidden
cycle T = P S P⁻¹, where `back` is the inverse of `p`.

`guess_iff`: the guess Q(y) for T(x) is correct exactly when P³(y) = x.  With
y = x this is `hit_iff` of VMPCSuccessor.lean.  Any local rule that guesses
T(x) by a value Q(y) therefore succeeds exactly on the event P³(y) = x.
`hidden_injective` records that T is injective.
-/

namespace VMPC.Aggregation

def output {α : Type} (p shift : α → α) (x : α) := p (shift (p (p x)))
def hidden {α : Type} (p shift back : α → α) (x : α) := p (shift (back x))
def cube {α : Type} (p : α → α) (x : α) := p (p (p x))

theorem factor {α : Type} (p shift back : α → α)
    (leftInv : ∀ x, back (p x) = x) (y : α) :
    output p shift y = hidden p shift back (cube p y) := by
  simp [output, hidden, cube, leftInv]

theorem hidden_injective {α : Type} (p shift back : α → α)
    (leftInv : ∀ x, back (p x) = x) (rightInv : ∀ x, p (back x) = x)
    (shiftInjective : ∀ {a b}, shift a = shift b → a = b)
    {a b : α} (h : hidden p shift back a = hidden p shift back b) : a = b := by
  have pinj : ∀ {u v}, p u = p v → u = v := fun h' => by
    simpa only [leftInv] using congrArg back h'
  have h1 : back a = back b := shiftInjective (pinj h)
  have h2 := congrArg p h1
  simpa only [rightInv] using h2

theorem guess_iff {α : Type} (p shift back : α → α)
    (leftInv : ∀ x, back (p x) = x) (rightInv : ∀ x, p (back x) = x)
    (shiftInjective : ∀ {a b}, shift a = shift b → a = b) (x y : α) :
    output p shift y = hidden p shift back x ↔ cube p y = x := by
  rw [factor p shift back leftInv y]
  exact ⟨hidden_injective p shift back leftInv rightInv shiftInjective,
    fun h => by rw [h]⟩

end VMPC.Aggregation
