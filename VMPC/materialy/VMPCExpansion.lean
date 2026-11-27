import Std

/-!
Deterministic components of the VMPC1 expansion argument. `seed_lower_bound`
applies to addition of a fresh vertex supported by the other two slots of
a chain. The slots may repeat. No assumptions on the running time or
branch order of an inverter appear here.

`third_shift_roundtrips` and `dense_conjugate_iff` are the algebraic
and relabeling steps of the counting argument. The distribution on
permutations, the first moment, the entropy bound and its constant are
treated in the accompanying written derivation.
-/
namespace VMPC.Expansion

variable {α : Type}

-- For fixed p, letting shift vary is equivalent to letting the third
-- permutation vary. Both directions are compositions of permutations.
def third (p shift : α → α) (x : α) := shift (p (p x))
def recoverShift (back r : α → α) (x : α) := r (back (back x))

theorem third_shift_roundtrips (p back : α → α)
    (leftInv : ∀ x, back (p x) = x) (rightInv : ∀ x, p (back x) = x) :
    (∀ r, third p (recoverShift back r) = r) ∧
    (∀ s, recoverShift back (third p s) = s) := by
  constructor <;> intro f <;> funext x
  · simp only [third, recoverShift, leftInv]
  · simp only [third, recoverShift, rightInv]

-- Edges are indexed by their first vertex. Separate edges are counted
-- separately even when their lists of vertices agree.
def slots (p r : α → α) (x : α) (i : Fin 3) : α :=
  if i = 0 then x else if i = 1 then p x else r x

def Dense (edge : α → Fin 3 → α) (w k : Nat) : Prop :=
  ∃ W X : List α, W.Nodup ∧ W.length = w ∧ X.Nodup ∧ X.length = k ∧
    ∀ e ∈ X, ∀ i, edge e i ∈ W

private theorem dense_map {β : Type} {e : α → Fin 3 → α} {e' : β → Fin 3 → β}
    {w k : Nat} (f : α → β) (hf : Function.Injective f)
    (comm : ∀ x i, e' (f x) i = f (e x i)) :
    Dense e w k → Dense e' w k := by
  rintro ⟨W, X, hW, lenW, hX, lenX, inside⟩
  refine ⟨W.map f, X.map f, hW.map f (fun _ _ h eq => h (hf eq)),
    by simpa using lenW, hX.map f (fun _ _ h eq => h (hf eq)),
    by simpa using lenX, ?_⟩
  intro y hy i
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact List.mem_map.mpr ⟨e x i, inside x hx i, (comm x i).symm⟩

-- Conjugate p and shift by a simultaneous renaming of all vertex labels.
-- The existential dense-set event has the same truth value after renaming.
theorem dense_conjugate_iff (p s f g : α → α) (w k : Nat)
    (leftInv : ∀ x, g (f x) = x) (rightInv : ∀ x, f (g x) = x) :
    let p' := f ∘ p ∘ g
    let s' := f ∘ s ∘ g
    Dense (slots p (third p s)) w k ↔ Dense (slots p' (third p' s')) w k := by
  dsimp only
  constructor
  · apply dense_map f (fun x y h => by simpa only [leftInv] using congrArg g h)
    intro x i
    simp only [slots, third, Function.comp_apply, leftInv]
    by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp [h0, h1]
  · apply dense_map g (fun x y h => by simpa only [rightInv] using congrArg f h)
    intro x i
    simp only [slots, third, Function.comp_apply, leftInv]
    by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp [h0, h1, leftInv]

-- Known vertices are stored most recently added first. A single step
-- uses two already known slots, which can coincide.
inductive Grows (edge : α → Fin 3 → α) (seeds : List α) : List α → Prop where
  | start : Grows edge seeds seeds
  | step {known : List α} (past : Grows edge seeds known) (e : α) (i : Fin 3)
      (fresh : edge e i ∉ known) (ready : ∀ j, j ≠ i → edge e j ∈ known) :
      Grows edge seeds (edge e i :: known)

private theorem supports {edge : α → Fin 3 → α} {seeds W : List α}
    (hs : seeds.Nodup) (trace : Grows edge seeds W) :
    W.Nodup ∧ ∃ X : List α, X.Nodup ∧ X.length + seeds.length = W.length ∧
      ∀ e ∈ X, ∀ i, edge e i ∈ W := by
  induction trace with
  | start => exact ⟨hs, [], by simp, by simp, by simp⟩
  | step past e i fresh ready ih =>
    obtain ⟨hW, X, hX, lenX, inside⟩ := ih
    have unused : e ∉ X := fun he => fresh (inside e he i)
    refine ⟨List.nodup_cons.mpr ⟨fresh, hW⟩, e :: X,
      List.nodup_cons.mpr ⟨unused, hX⟩, by simp only [List.length_cons]; omega, ?_⟩
    intro a ha j
    rcases List.mem_cons.mp ha with rfl | h
    · by_cases hi : j = i
      · subst j
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ready j hi)
    · exact List.mem_cons_of_mem _ (inside a h j)

private theorem prefix_trace {edge : α → Fin 3 → α} {seeds final : List α}
    (w : Nat) (trace : Grows edge seeds final) (hs : seeds.length ≤ w)
    (hf : w ≤ final.length) : ∃ W, Grows edge seeds W ∧ W.length = w := by
  induction trace with
  | start => exact ⟨seeds, .start, by omega⟩
  | @step known past e i fresh ready ih =>
    by_cases last : (edge e i :: known).length = w
    · exact ⟨_, .step past e i fresh ready, last⟩
    · apply ih
      simp only [List.length_cons] at last hf
      omega

-- Absence of w vertices containing k complete chains implies that any
-- starting set which reaches at least w vertices has MORE than w-k seeds
-- when k ≤ w. The additive form also covers the boundary cases.
theorem seed_lower_bound {edge : α → Fin 3 → α} {seeds final : List α}
    {w k : Nat} (hs : seeds.Nodup) (trace : Grows edge seeds final)
    (hf : w ≤ final.length) (hk : 0 < k) (noDense : ¬ Dense edge w k) :
    w < seeds.length + k := by
  by_cases enough : seeds.length ≤ w
  · obtain ⟨W, subtrace, lenW⟩ := prefix_trace w trace enough hf
    obtain ⟨hW, X, hX, lenX, inside⟩ := supports hs subtrace
    apply Classical.byContradiction
    intro h
    have hkX : k ≤ X.length := by omega
    apply noDense
    exact ⟨W, X.take k, hW, lenW, hX.sublist (List.take_sublist _ _),
      by simp [Nat.min_eq_left hkX], fun e he => inside e (List.mem_of_mem_take he)⟩
  · omega


-- Integer rounding for w = ceil(27n/50), k = n-w. This applies only
-- when k is positive and the trace reaches at least w vertices.
theorem eight_percent_seeds {edge : α → Fin 3 → α} {seeds final : List α}
    (n : Nat) (hs : seeds.Nodup) (trace : Grows edge seeds final)
    (hf : (27 * n + 49) / 50 ≤ final.length)
    (hk : (27 * n + 49) / 50 < n)
    (noDense : ¬ Dense edge ((27 * n + 49) / 50) (n - (27 * n + 49) / 50)) :
    (2 * n) / 25 < seeds.length := by
  have h := seed_lower_bound hs trace hf (by omega) noDense
  omega

private theorem double_product_le (x y : Nat) : 2 * x * y ≤ x^2 + y^2 := by
  have by_order (a b : Nat) (h : a ≤ b) : 2 * a * b ≤ a^2 + b^2 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  cases Nat.le_total x y with
  | inl h => exact by_order x y h
  | inr h =>
    have k := by_order y x h
    grind

def squares (sizes : List Nat) : Nat := (sizes.map (· ^ 2)).sum

private theorem double_times_sum (x : Nat) (sizes : List Nat) :
    2 * x * sizes.sum ≤ sizes.length * x^2 + squares sizes := by
  induction sizes with
  | nil => simp [squares]
  | cons y rest ih =>
    have h := double_product_le x y
    simp only [List.sum_cons, List.length_cons]
    have eq : squares (y :: rest) = y^2 + squares rest := by simp [squares]
    rw [eq]
    grind

theorem cauchy_fiber_mass (sizes : List Nat) : sizes.sum ^ 2 ≤ sizes.length * squares sizes := by
  induction sizes with
  | nil => simp [squares]
  | cons x rest ih =>
    have h := double_times_sum x rest
    have eq : squares (x :: rest) = x^2 + squares rest := by simp [squares]
    rw [eq]
    simp only [List.sum_cons, List.length_cons]
    grind

-- Enter each distinct exceptional output once, with its full preimage
-- multiplicity. The sum counts all inputs generating such outputs.
-- The caller supplies bounds on the number of such outputs and their
-- contribution to the global second moment.
theorem exceptional_input_mass (sizes : List Nat) (badInputs globalSecondMoment : Nat)
    (outputsBound : sizes.length ≤ badInputs) (momentBound : squares sizes ≤ globalSecondMoment) :
    sizes.sum ^ 2 ≤ badInputs * globalSecondMoment :=
  Nat.le_trans (cauchy_fiber_mass sizes) (Nat.mul_le_mul outputsBound momentBound)

end VMPC.Expansion
