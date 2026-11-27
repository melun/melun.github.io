import Std

namespace VMPC

-- S is the public successor map. The control moves S to the input side.
def shiftedComposition {α : Type} (s p : α → α) (x : α) := p (s (p (p x)))
def shiftedCube {α : Type} (s p : α → α) (x : α) := p (p (p (s x)))

-- For either map, agreement with the predicted entry is determined by
-- a point lying in a cycle of length one or two.
theorem composition_agrees_iff {α : Type} (s p : α → α)
    (hs : ∀ {a b}, s a = s b → a = b) (hp : ∀ {a b}, p a = p b → a = b)
    (x : α) : shiftedComposition s p x = p (s x) ↔ p (p x) = x := by
  constructor
  · exact fun h => hs (hp h)
  · intro h
    simp [shiftedComposition, h]

theorem cube_agrees_iff {α : Type} (s p : α → α)
    (hp : ∀ {a b}, p a = p b → a = b) (x : α) :
    shiftedCube s p x = p (s x) ↔ p (p (s x)) = s x := by
  constructor
  · exact fun h => hp h
  · intro h
    exact congrArg p h

-- Thus, for bijective S, relabeling positions by S pairs the agreement sets.
theorem agreement_after_relabeling {α : Type} (s p : α → α)
    (hs : ∀ {a b}, s a = s b → a = b) (hp : ∀ {a b}, p a = p b → a = b)
    (x : α) : (shiftedCube s p x = p (s x)) ↔
      (shiftedComposition s p (s x) = p (s (s x))) :=
  (cube_agrees_iff s p hp x).trans (composition_agrees_iff s p hs hp (s x)).symm

-- Commuting with the square of P is the exact boundary of equality.
theorem same_table_iff {α : Type} (s p : α → α)
    (hp : ∀ {a b}, p a = p b → a = b) :
    shiftedComposition s p = shiftedCube s p ↔ ∀ x, s (p (p x)) = p (p (s x)) := by
  constructor
  · exact fun h x => hp (congrFun h x)
  · exact fun h => funext (fun x => congrArg p (h x))

end VMPC
