import Std

/-!
The second generator of a public word represents Q; the second generator
of an expanded word represents P. Substitution sends Q to P S P², with
its inverse substituted in reverse order. An equality F_S(w(S,Q))=Q
requires the expanded test word to evaluate to the identity. This file
proves its exponent sum prevents free cancellation to the empty word.
-/

namespace VMPC.WordExponent

inductive Letter where
  | s | sinv | t | tinv
  deriving DecidableEq

def inverse : Letter → Letter
  | .s => .sinv
  | .sinv => .s
  | .t => .tinv
  | .tinv => .t

def weight : Letter → Int
  | .s | .sinv => 0
  | .t => 1
  | .tinv => -1

def exponent : List Letter → Int
  | [] => 0
  | a :: tail => weight a + exponent tail

theorem exponent_append (u v : List Letter) :
    exponent (u ++ v) = exponent u + exponent v := by
  induction u with
  | nil => simp [exponent]
  | cons a u ih => simp [exponent, ih, Int.add_assoc]

def replacement : Letter → List Letter
  | .s => [.s]
  | .sinv => [.sinv]
  | .t => [.t, .s, .t, .t]
  | .tinv => [.tinv, .tinv, .sinv, .tinv]

def substitute : List Letter → List Letter
  | [] => []
  | a :: tail => replacement a ++ substitute tail

theorem exponent_substitute (w : List Letter) :
    exponent (substitute w) = 3 * exponent w := by
  induction w with
  | nil => simp [substitute, exponent]
  | cons a tail ih =>
    rw [substitute, exponent_append, ih, exponent]
    cases a <;> simp [replacement, exponent, weight] <;> omega

-- Read products right to left; this spelling is w S w² Q⁻¹ after substitution.
def testWord (w : List Letter) : List Letter :=
  let u := substitute w
  u ++ [.s] ++ u ++ u ++ replacement .tinv

theorem substitute_length (w : List Letter) :
    (substitute w).length ≤ 4 * w.length := by
  induction w with
  | nil => simp [substitute]
  | cons a tail ih =>
    simp only [substitute, List.length_append, List.length_cons]
    cases a <;> simp [replacement] <;> omega

theorem test_length (w : List Letter) :
    (testWord w).length ≤ 12 * w.length + 5 := by
  have bound := substitute_length w
  simp [testWord, replacement]
  omega

theorem test_exponent (w : List Letter) :
    exponent (testWord w) = 9 * exponent w - 3 := by
  simp only [testWord, exponent_append, exponent_substitute]
  simp [replacement, exponent, weight]
  omega

inductive Cancels : List Letter → List Letter → Prop where
  | done (u : List Letter) : Cancels u u
  | step (u v rest : List Letter) (a : Letter)
      (after : Cancels (u ++ v) rest) :
      Cancels (u ++ a :: inverse a :: v) rest

theorem cancellation_preserves {u v : List Letter} (h : Cancels u v) :
    exponent u = exponent v := by
  induction h with
  | done => rfl
  | step u v rest a after ih =>
    rw [← ih, exponent_append, exponent_append]
    cases a <;> simp [inverse, exponent, weight] <;> omega

theorem no_cancellation_to_empty (w : List Letter) : ¬ Cancels (testWord w) [] := by
  intro h
  have hzero := cancellation_preserves h
  rw [test_exponent] at hzero
  change 9 * exponent w - 3 = 0 at hzero
  omega

/-!
For the cycle-order test the second generator is C, where Q=C S C⁻¹.
The integer Heisenberg group provides a single evaluation witnessing
that every test word w S w² (C S C⁻¹)⁻¹ is freely nontrivial.
-/

@[ext] structure Heisenberg where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def ident : Heisenberg := ⟨0,0,0⟩
def mul (a b : Heisenberg) : Heisenberg :=
  ⟨a.x+b.x, a.y+b.y, a.z+b.z+a.x*b.y⟩

theorem mul_assoc (a b c : Heisenberg) :
    mul (mul a b) c = mul a (mul b c) := by
  ext <;> simp [mul] <;> grind

theorem ident_mul (a : Heisenberg) : mul ident a = a := by
  ext <;> simp [mul, ident]

theorem mul_ident (a : Heisenberg) : mul a ident = a := by
  ext <;> simp [mul, ident]

def key : Letter → Heisenberg
  | .s => ⟨1,0,0⟩
  | .sinv => ⟨-1,0,0⟩
  | .t => ⟨0,1,0⟩
  | .tinv => ⟨0,-1,0⟩

theorem key_inverse (a : Letter) : mul (key a) (key (inverse a)) = ident := by
  cases a <;> decide

def eval : List Letter → Heisenberg
  | [] => ident
  | a :: rest => mul (key a) (eval rest)

theorem eval_append (u v : List Letter) :
    eval (u ++ v) = mul (eval u) (eval v) := by
  induction u with
  | nil => simp [eval, ident_mul]
  | cons a u ih => simp [eval, ih, mul_assoc]

theorem eval_cancel {u v : List Letter} (h : Cancels u v) : eval u = eval v := by
  induction h with
  | done => rfl
  | step u v rest a after ih =>
    rw [← ih, eval_append, eval_append]
    simp only [eval, ← mul_assoc (key a), key_inverse, ident_mul]

def cycleTest (w : List Letter) : List Letter :=
  w ++ [.s] ++ w ++ w ++ [.t, .sinv, .tinv]

theorem cycle_length (w : List Letter) :
    (cycleTest w).length = 3 * w.length + 4 := by
  simp [cycleTest]
  omega

theorem cycle_obstruction (u : Heisenberg) :
    mul (mul (mul (mul u (key .s)) u) u) (eval [.t, .sinv, .tinv]) ≠ ident := by
  intro h
  have hy := congrArg Heisenberg.y h
  simp [mul, key, eval, ident] at hy
  have hy0 : u.y = 0 := by omega
  have hz := congrArg Heisenberg.z h
  simp [mul, key, eval, ident, hy0] at hz
  omega

theorem no_cycle_cancellation_to_empty (w : List Letter) :
    ¬ Cancels (cycleTest w) [] := by
  intro h
  have eq := eval_cancel h
  simp only [cycleTest, eval_append] at eq
  have hs : eval [.s] = key .s := mul_ident _
  rw [hs] at eq
  exact cycle_obstruction (eval w) eq

end VMPC.WordExponent
