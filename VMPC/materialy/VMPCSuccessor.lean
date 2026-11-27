import Std

namespace VMPC.Successor

def output {α : Type} (p shift : α → α) (x : α) := p (shift (p (p x)))
def hidden {α : Type} (p shift back : α → α) (x : α) := p (shift (back x))
def cube {α : Type} (p : α → α) (x : α) := p (p (p x))

-- back is the inverse of p and shift is the public cyclic shift.
theorem factor {α : Type} (p shift back : α → α)
    (leftInv : ∀ x, back (p x) = x) (x : α) :
    output p shift x = hidden p shift back (cube p x) := by
  simp [output, hidden, cube, leftInv]

theorem hit_iff {α : Type} (p shift back : α → α)
    (leftInv : ∀ x, back (p x) = x) (rightInv : ∀ x, p (back x) = x)
    (shiftInjective : ∀ {a b}, shift a = shift b → a = b) (x : α) :
    output p shift x = hidden p shift back x ↔ cube p x = x := by
  have pinj {a b} (h : p a = p b) : a = b := by simpa only [leftInv] using congrArg back h
  constructor
  · intro h
    have h' := congrArg p (shiftInjective (pinj h))
    simpa only [cube, rightInv] using h'
  · intro h
    rw [factor p shift back leftInv x, h]

-- Starting at p(z), the true hidden path visits p(shift z) next.
-- Correctness of both visible edges is equivalent to two adjacent
-- public labels z and shift(z) being fixed by the cube of p.
theorem two_hits_iff {α : Type} (p shift back : α → α)
    (leftInv : ∀ x, back (p x) = x) (rightInv : ∀ x, p (back x) = x)
    (shiftInjective : ∀ {a b}, shift a = shift b → a = b) (z : α) :
    (output p shift (p z) = hidden p shift back (p z) ∧
      output p shift (output p shift (p z)) =
        hidden p shift back (hidden p shift back (p z))) ↔
      cube p z = z ∧ cube p (shift z) = shift z := by
  have pinj {a b} (h : p a = p b) : a = b := by simpa only [leftInv] using congrArg back h
  have edge (y : α) :
      output p shift (p y) = hidden p shift back (p y) ↔ cube p y = y := by
    rw [hit_iff p shift back leftInv rightInv shiftInjective]
    exact ⟨pinj, congrArg p⟩
  have move : hidden p shift back (p z) = p (shift z) := by simp [hidden, leftInv]
  constructor
  · rintro ⟨first, second⟩
    rw [first, move] at second
    exact ⟨(edge z).mp first, (edge (shift z)).mp second⟩
  · rintro ⟨atStart, atNext⟩
    have first := (edge z).mpr atStart
    exact ⟨first, by rw [first, move]; exact (edge (shift z)).mpr atNext⟩

end VMPC.Successor
