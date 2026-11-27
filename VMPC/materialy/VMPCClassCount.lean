import Std

/-!
For a finite group action, stabilizing pairs are in bijection with
(orbit, group element) pairs. Specializing to conjugation counts commuting
pairs. Finiteness is supplied by complete lists without duplicates.
-/
namespace VMPC.ClassCount

class GroupOps (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  assoc (a b c : G) : mul (mul a b) c = mul a (mul b c)
  one_mul (a : G) : mul one a = a
  mul_one (a : G) : mul a one = a
  inv_mul (a : G) : mul (inv a) a = one
  mul_inv (a : G) : mul a (inv a) = one

local infixl:70 " ⋆ " => GroupOps.mul
local notation "ι" => GroupOps.inv
local notation "e₀" => GroupOps.one
attribute [local simp] GroupOps.one_mul GroupOps.mul_one GroupOps.inv_mul GroupOps.mul_inv

variable {G X : Type} [GroupOps G]

structure Action (G X : Type) [GroupOps G] where
  act : G → X → X
  unit (x : X) : act e₀ x = x
  comp (g h : G) (x : X) : act (g ⋆ h) x = act g (act h x)

def orbitSetoid (a : Action G X) : Setoid X where
  r x y := ∃ g, a.act g x = y
  iseqv := {
    refl := fun x => ⟨e₀, a.unit x⟩
    symm := by
      rintro x _ ⟨g, rfl⟩
      exact ⟨ι g, by rw [← a.comp]; simp [a.unit]⟩
    trans := by
      rintro x _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h ⋆ g, a.comp h g x⟩ }

abbrev Orbit (a : Action G X) := Quotient (orbitSetoid a)

def orbitOf (a : Action G X) (x : X) : Orbit a := Quotient.mk _ x

private noncomputable def rep {a : Action G X} (q : Orbit a) : X :=
  Classical.choose (Quotient.exists_rep q)

private theorem rep_spec {a : Action G X} (q : Orbit a) : orbitOf a (rep q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

private theorem transporter_exists (a : Action G X) (x : X) :
    ∃ g, a.act g (rep (orbitOf a x)) = x :=
  Quotient.exact (rep_spec (orbitOf a x))

private noncomputable def transporter (a : Action G X) (x : X) : G :=
  Classical.choose (transporter_exists a x)

private theorem transporter_spec (a : Action G X) (x : X) :
    a.act (transporter a x) (rep (orbitOf a x)) = x :=
  Classical.choose_spec (transporter_exists a x)

private theorem orbit_act (a : Action G X) (g : G) (x : X) :
    orbitOf a (a.act g x) = orbitOf a x :=
  (Quotient.sound (s := orbitSetoid a) (a := x) (b := a.act g x) ⟨g, rfl⟩).symm

-- If h fixes x, then h times the chosen transporter also takes the orbit
-- representative to x. This retains h as part of the encoding.
noncomputable def encode (a : Action G X) (p : X × G) : Orbit a × G :=
  (orbitOf a p.1, p.2 ⋆ transporter a p.1)

noncomputable def decode (a : Action G X) (p : Orbit a × G) : X × G :=
  let x := a.act p.2 (rep p.1)
  (x, p.2 ⋆ ι (transporter a x))

theorem decode_encode (a : Action G X) (p : X × G) (h : a.act p.2 p.1 = p.1) :
    decode a (encode a p) = p := by
  rcases p with ⟨x, g⟩
  change a.act g x = x at h
  simp [encode, decode, a.comp, transporter_spec, h, GroupOps.assoc]

theorem encode_decode (a : Action G X) (p : Orbit a × G) :
    encode a (decode a p) = p := by
  rcases p with ⟨q, g⟩
  simp [encode, decode, orbit_act, rep_spec, GroupOps.assoc]

theorem decode_fixes (a : Action G X) (p : Orbit a × G) :
    a.act (decode a p).2 (decode a p).1 = (decode a p).1 := by
  rcases p with ⟨q, g⟩
  let x := a.act g (rep q)
  have hx : orbitOf a x = q := (orbit_act a g (rep q)).trans (rep_spec q)
  have ht : a.act (transporter a x) (rep q) = x := hx ▸ transporter_spec a x
  change a.act (g ⋆ ι (transporter a x)) x = a.act g (rep q)
  rw [a.comp]
  apply congrArg (a.act g)
  calc
    a.act (ι (transporter a x)) x = a.act (ι (transporter a x)) (a.act (transporter a x) (rep q)) := congrArg _ ht.symm
    _ = rep q := by rw [← a.comp]; simp [a.unit]

private def pairs (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map (x, ·)

private theorem mem_pairs (xs : List α) (ys : List β) (p : α × β) :
    p ∈ pairs xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  cases p
  simp [pairs]

private theorem nodup_pairs {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (pairs xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    exact hy.map (x, ·) (fun _ _ h e => h (Prod.mk.inj e).2)
  · apply hx.imp
    intro x y h p hp q hq e
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    exact h (Prod.mk.inj e).1

private theorem length_pairs (xs : List α) (ys : List β) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih => simpa [pairs, Nat.succ_mul, Nat.add_comm] using ih

private noncomputable def distinct (xs : List α) : List α := by
  classical
  exact xs.foldr List.insert []

private theorem mem_distinct (xs : List α) (x : α) : x ∈ distinct xs ↔ x ∈ xs := by
  classical
  induction xs with
  | nil => simp [distinct]
  | cons y ys ih => simpa [distinct] using (or_congr_right (a := x = y) ih)

private theorem nodup_distinct (xs : List α) : (distinct xs).Nodup := by
  classical
  induction xs with
  | nil => exact .nil
  | cons y ys ih =>
    change ((distinct ys).insert y).Nodup
    by_cases h : y ∈ distinct ys
    · simpa [List.insert, h] using ih
    · simpa [List.insert, h] using ih

noncomputable def classes (a : Action G X) (points : List X) : List (Orbit a) :=
  distinct (points.map (orbitOf a))

private theorem mem_classes (a : Action G X) {points : List X} (all : ∀ x, x ∈ points)
    (q : Orbit a) : q ∈ classes a points :=
  (mem_distinct _ _).2 (List.mem_map.mpr ⟨rep q, all _, rep_spec q⟩)



/-- Transport a list through a bijection between two given finite subsets. -/
theorem perm_map_of_bijection (xs : List α) (ys : List β)
    (hx : xs.Nodup) (hy : ys.Nodup) (f : α → β) (back : β → α)
    (into : ∀ x ∈ xs, f x ∈ ys) (onto : ∀ y ∈ ys, back y ∈ xs)
    (left : ∀ x ∈ xs, back (f x) = x) (right : ∀ y ∈ ys, f (back y) = y) :
    (xs.map f).Perm ys := by
  have nodup_map (zs : List α) (hz : zs.Nodup)
      (leftInv : ∀ z ∈ zs, back (f z) = z) : (zs.map f).Nodup := by
    induction zs with
    | nil => exact .nil
    | cons z tail ih =>
      obtain ⟨fresh, ht⟩ := List.nodup_cons.mp hz
      apply List.nodup_cons.mpr
      constructor
      · intro h
        obtain ⟨u, hu, he⟩ := List.mem_map.mp h
        have e : u = z := (leftInv u (.tail _ hu)).symm.trans
          ((congrArg back he).trans (leftInv z (.head _)))
        exact fresh (e ▸ hu)
      · exact ih ht (fun u hu => leftInv u (.tail _ hu))
  have nd := nodup_map xs hx left
  apply (List.perm_ext_iff_of_nodup nd hy).mpr
  intro y
  constructor
  · intro h
    obtain ⟨x, hxmem, rfl⟩ := List.mem_map.mp h
    exact into x hxmem
  · intro h
    exact List.mem_map.mpr ⟨back y, onto y h, right y h⟩



section Counts

variable [DecidableEq X]

private def fixedPairs (a : Action G X) (points : List X) (elements : List G) : List (X × G) :=
  (pairs points elements).filter fun p => decide (a.act p.2 p.1 = p.1)

def stabilizerSize (a : Action G X) (elements : List G) (x : X) : Nat :=
  elements.countP fun g => decide (a.act g x = x)

private theorem length_fixedPairs (a : Action G X) (points : List X) (elements : List G) :
    (fixedPairs a points elements).length = (points.map (stabilizerSize a elements)).sum := by
  induction points with
  | nil => simp [fixedPairs, pairs]
  | cons x tail ih =>
    change (((elements.map (x, ·)) ++ pairs tail elements).filter _).length = _
    rw [List.filter_append, List.length_append]
    change _ + (fixedPairs a tail elements).length = _
    rw [ih, List.map_cons, List.sum_cons]
    congr 1
    rw [← List.countP_eq_length_filter, List.countP_map]
    rfl

/-- Unnormalized orbit-counting lemma for finite actions. -/
theorem stabilizer_sum (a : Action G X) (points : List X) (elements : List G)
    (hp : points.Nodup) (hg : elements.Nodup)
    (allPoints : ∀ x, x ∈ points) (allElements : ∀ g, g ∈ elements) :
    (points.map (stabilizerSize a elements)).sum = (classes a points).length * elements.length := by
  let domain := fixedPairs a points elements
  let codomain := pairs (classes a points) elements
  have mem_dom (p : X × G) : p ∈ domain ↔ a.act p.2 p.1 = p.1 := by
    simp [domain, fixedPairs, mem_pairs, allPoints, allElements]
  have mem_cod (p : Orbit a × G) : p ∈ codomain :=
    (mem_pairs _ _ _).2 ⟨mem_classes a allPoints _, allElements _⟩
  have h := perm_map_of_bijection domain codomain ((nodup_pairs hp hg).filter _)
    (nodup_pairs (nodup_distinct _) hg) (encode a) (decode a)
    (fun x _ => mem_cod _) (fun y _ => (mem_dom _).2 (decode_fixes a y))
    (fun x hx => decode_encode a x ((mem_dom x).1 hx)) (fun y _ => encode_decode a y)
  rw [← length_fixedPairs, ← length_pairs]
  simpa [domain, codomain] using h.length_eq

end Counts

private theorem mul_inv_cancel (x g : G) : (x ⋆ g) ⋆ ι g = x := by
  simp [GroupOps.assoc]

private theorem inv_product (g h : G) : ι (g ⋆ h) = ι h ⋆ ι g := by
  calc
    ι (g ⋆ h) = ι (g ⋆ h) ⋆ ((g ⋆ h) ⋆ (ι h ⋆ ι g)) := by
      congr 1
      rw [← GroupOps.assoc (g ⋆ h) (ι h) (ι g), mul_inv_cancel, GroupOps.mul_inv]
      simp
    _ = ι h ⋆ ι g := by rw [← GroupOps.assoc]; simp

/-- Conjugation as a group action. -/
def conjugation (G : Type) [GroupOps G] : Action G G where
  act g x := (g ⋆ x) ⋆ ι g
  unit x := by
    have h : ι (e₀ : G) = e₀ := by simpa using GroupOps.inv_mul (e₀ : G)
    simp [h]
  comp g h x := by simp [inv_product, GroupOps.assoc]

theorem conjugation_fixes_iff (g x : G) : (conjugation G).act g x = x ↔ g ⋆ x = x ⋆ g := by
  change (g ⋆ x) ⋆ ι g = x ↔ _
  constructor
  · intro h
    have h' := congrArg (fun y => y ⋆ g) h
    simpa [GroupOps.assoc] using h'
  · intro h
    rw [h, mul_inv_cancel]

def centralizerSize [DecidableEq G] (elements : List G) (x : G) : Nat :=
  elements.countP fun g => decide (g ⋆ x = x ⋆ g)

/-- The sum of the actual commuting-element counts over the group is its
order times its number of distinct conjugacy classes. -/
theorem centralizer_sum [DecidableEq G] (elements : List G) (hg : elements.Nodup)
    (allElements : ∀ g, g ∈ elements) :
    (elements.map (centralizerSize elements)).sum =
      (classes (conjugation G) elements).length * elements.length := by
  have sizes : centralizerSize elements = stabilizerSize (conjugation G) elements := by
    funext x
    simp only [centralizerSize, stabilizerSize, conjugation_fixes_iff]
  rw [sizes]
  exact stabilizer_sum _ elements elements hg hg allElements allElements

end VMPC.ClassCount


namespace VMPC.Multiplicity

open VMPC.ClassCount
local infixl:70 " ⋆ " => GroupOps.mul
local notation "ι" => GroupOps.inv
local notation "e₀" => GroupOps.one
attribute [local simp] GroupOps.one_mul GroupOps.mul_one GroupOps.inv_mul GroupOps.mul_inv
variable {G : Type} [GroupOps G]

private theorem cancel (a b : G) : a ⋆ (ι a ⋆ b) = b := by
  rw [← GroupOps.assoc]; simp
private theorem cancel' (a b : G) : ι a ⋆ (a ⋆ b) = b := by
  rw [← GroupOps.assoc]; simp
private theorem invol (a : G) : ι (ι a) = a := by
  simpa using cancel' (ι a) a
private theorem invProd (a b : G) : ι (a ⋆ b) = ι b ⋆ ι a := by
  have h := cancel' (a ⋆ b) (ι b ⋆ ι a)
  simpa [GroupOps.assoc, cancel] using h
attribute [local simp] cancel cancel' invol invProd
private abbrev conjG (g a : G) := (conjugation G).act g a

private theorem conj_undo (g x : G) : conjG (ι g) (conjG g x) = x := by
  exact ((conjugation G).comp (ι g) g x).symm.trans (by simp [(conjugation G).unit])
private theorem conj_mul (g a b : G) : conjG g (a ⋆ b) = conjG g a ⋆ conjG g b := by
  simp [conjG, conjugation, GroupOps.assoc]
attribute [local simp] conj_undo

private def total (xs : List α) (f : α → Nat) := (xs.map f).sum

private theorem total_congr (xs : List α) {f g : α → Nat} (h : ∀ x, f x = g x) :
    total xs f = total xs g := congrArg (total xs) (funext h)

private theorem total_mono (xs : List α) {f g : α → Nat} (h : ∀ x, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (_ + _) + total xs _ = (_ + total xs f) + (_ + total xs g)
    rw [ih]; omega

private theorem total_const (xs : List α) (n : Nat) : total xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => change n + total xs _ = _; rw [ih]; simp [Nat.succ_mul, Nat.add_comm]

private theorem total_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => change 0 = total ys (fun _ => 0); rw [total_const, Nat.mul_zero]
  | cons x xs ih =>
    change total ys (f x) + total xs _ = total ys (fun y => f x y + total xs (fun a => f a y))
    rw [total_add, ih]

private theorem total_scale (xs : List α) (k : Nat) (f : α → Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => change k*f x + total xs _ = k*(f x + total xs _); rw [ih, Nat.mul_add]

omit [GroupOps G] in
private theorem reindex (xs : List G) (nd : xs.Nodup) (all : ∀ x, x ∈ xs)
    (f g : G → G) (left : ∀ x, g (f x) = x) (right : ∀ y, f (g y) = y) (k : G → Nat) :
    total xs (fun x => k (f x)) = total xs k := by
  have perm := perm_map_of_bijection xs xs nd nd f g (fun x _ => all _) (fun x _ => all _)
    (fun x _ => left x) (fun x _ => right x)
  simpa [total, List.map_map, Function.comp_def] using (perm.map k).sum_nat

private def weight (p : Prop) [Decidable p] := if p then 1 else 0

private theorem count_weight (xs : List α) (p : α → Prop) [DecidablePred p] :
    total xs (fun x => weight (p x)) = xs.countP (fun x => decide (p x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change weight (p x) + total xs _ = _
    rw [ih]
    by_cases h : p x <;> simp [h, weight, Nat.add_comm]

variable [DecidableEq G]

omit [GroupOps G] in
private theorem one_at (xs : List G) (nd : xs.Nodup) (all : ∀ x, x ∈ xs)
    (a : G) (f : G → Nat) :
    total xs (fun t => weight (a=t) * f t) = f a := by
  have single (ys : List G) (hy : ys.Nodup) :
      total ys (fun t => weight (a=t) * f t) = (if a ∈ ys then f a else 0) := by
    induction ys with
    | nil => simp [total]
    | cons x ys ih =>
      obtain ⟨fresh, rest⟩ := List.nodup_cons.mp hy
      change weight (a=x) * f x + total ys _ = _
      rw [ih rest]
      by_cases h : a=x
      · subst x; simp [weight, fresh]
      · simp [weight, h]
  simpa [all a] using single xs nd

-- For any two points of a finite group action, the number of elements
-- carrying x to y is at most the size of the stabilizer of x.
private theorem transport_bound (xs : List G) (nd : xs.Nodup) (all : ∀ x, x ∈ xs)
    (a b : G) : total xs (fun g => weight (conjG g a = b)) ≤ centralizerSize xs a := by
  rw [count_weight, List.countP_eq_length_filter]
  by_cases h : ∃ u, conjG u a = b
  · obtain ⟨u, hu⟩ := h
    let domain := xs.filter (fun g => decide (conjG g a = b))
    let target := xs.filter (fun k => decide (k ⋆ a = a ⋆ k))
    have hinj : Function.Injective (fun g : G => ι u ⋆ g) := by
      intro p q eq
      simpa using congrArg (fun z => u ⋆ z) eq
    have bound := List.Nodup.length_le_of_subset
      ((nd.filter _ : domain.Nodup).map (fun g => ι u ⋆ g) (fun _ _ h eq => h (hinj eq)))
      (l₂ := target) (by
        intro k hk
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hk
        have hg' : conjG g a = b := by simpa [domain] using (List.mem_filter.mp hg).2
        have hc : conjG (ι u ⋆ g) a = a := by
          exact ((conjugation G).comp (ι u) g a).trans (by change conjG (ι u) (conjG g a) = a; rw [hg', ← hu, conj_undo])
        exact List.mem_filter.mpr ⟨all _, by simpa using (conjugation_fixes_iff _ _).mp hc⟩)
    simpa [domain, target, centralizerSize, List.countP_eq_length_filter] using bound
  · have empty : (xs.filter (fun g => decide (conjG g a = b))) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro g hg
      exact h ⟨g, by simpa using (List.mem_filter.mp hg).2⟩
    rw [empty]; exact Nat.zero_le _

-- Summing a nonnegative function over conjugates bounds the weight of each
-- target shift by the number of elements commuting with the original shift.
private theorem orbit_bound (xs : List G) (nd : xs.Nodup) (all : ∀ x, x ∈ xs)
    (a : G) (f : G → Nat) :
    total xs (fun g => f (conjG g a)) ≤ centralizerSize xs a * total xs f := by
  calc
    _ = total xs (fun g => total xs (fun b => weight (conjG g a = b) * f b)) :=
      total_congr _ (fun _ => (one_at xs nd all _ f).symm)
    _ = total xs (fun b => total xs (fun g => weight (conjG g a = b) * f b)) := total_swap _ _ _
    _ ≤ total xs (fun b => centralizerSize xs a * f b) := by
      apply total_mono
      intro b
      simpa only [Nat.mul_comm _ (f b), total_scale] using
        Nat.mul_le_mul_left (f b) (transport_bound xs nd all a b)
    _ = _ := total_scale _ _ _

/-- The VMPC word, with the shift as its first argument. -/
def output (s p : G) : G := (p ⋆ s) ⋆ (p ⋆ p)

/-- Number of ordered collisions. For a complete list, an output with
multiplicity m contributes m², including its diagonal pairs. -/
def collisionPairs (xs : List G) (s : G) : Nat :=
  total xs (fun p => total xs (fun q => weight (output s p = output s q)))

/-- The number of distinct candidate inputs mapping to the specified output. -/
def fiberSize (xs : List G) (s y : G) : Nat :=
  xs.countP (fun p => decide (y = output s p))

theorem input_sum (xs : List G) (s : G) :
    collisionPairs xs s = (xs.map (fun p => fiberSize xs s (output s p))).sum :=
  total_congr xs (fun _ => count_weight xs _)

theorem square_sum (xs : List G) (nd : xs.Nodup) (all : ∀ x, x ∈ xs) (s : G) :
    collisionPairs xs s = (xs.map (fun y => fiberSize xs s y ^ 2)).sum := by
  rw [input_sum]
  change total xs _ = total xs _
  calc
    _ = total xs (fun p => total xs (fun y => weight (output s p = y) * fiberSize xs s y)) :=
      total_congr xs (fun p => (one_at xs nd all (output s p) (fiberSize xs s)).symm)
    _ = _ := total_swap xs xs _
    _ = _ := by
      apply total_congr
      intro y
      have flip (p : G) : weight (output s p = y) = weight (y = output s p) := by
        by_cases h : y = output s p <;> simp [weight, h, eq_comm]
      calc
        _ = total xs (fun p => fiberSize xs s y * weight (y = output s p)) :=
          total_congr xs (fun p => by rw [flip, Nat.mul_comm])
        _ = _ := by rw [total_scale, count_weight]; exact (Nat.pow_two _).symm

private theorem collision_weight (p q t : G) :
    weight (output t p = output t q) ≤
      weight (conjG (ι t) (ι q ⋆ p) = (q ⋆ q) ⋆ ι (p ⋆ p)) := by
  by_cases h : output t p = output t q
  · have a := congrArg (fun z => (ι t ⋆ (ι q ⋆ z)) ⋆ ι (p ⋆ p)) h
    have b : conjG (ι t) (ι q ⋆ p) = (q ⋆ q) ⋆ ι (p ⋆ p) := by
      simpa [output, conjG, conjugation, GroupOps.assoc] using a
    simp [weight, h, b]
  · simp [weight, h]

private theorem pair_shifts_le (xs : List G) (nd : xs.Nodup) (all : ∀ x, x ∈ xs)
    (p q : G) : total xs (fun t => weight (output t p = output t q)) ≤
      centralizerSize xs (ι q ⋆ p) := by
  calc
    _ ≤ _ := total_mono xs (collision_weight p q)
    _ = _ := reindex xs nd all ι ι invol invol
          (fun t => weight (conjG t (ι q ⋆ p) = (q ⋆ q) ⋆ ι (p ⋆ p)))
    _ ≤ _ := transport_bound xs nd all _ _

private theorem fixed_pair_invariant (xs : List G) (nd : xs.Nodup) (all : ∀ x, x ∈ xs)
    (g s : G) : collisionPairs xs (conjG g s) = collisionPairs xs s := by
  have re (k : G → Nat) := reindex xs nd all (conjG g) (conjG (ι g)) (conj_undo g)
    (fun x => by simpa using conj_undo (ι g) x) k
  have inj : Function.Injective (conjG g) := by
    intro x y h
    simpa using congrArg (conjG (ι g)) h
  have output_eq (p : G) : output (conjG g s) (conjG g p) = conjG g (output s p) := by
    simp only [output, conj_mul]
  unfold collisionPairs
  rw [← re (fun p => total xs (fun q => weight (output (conjG g s) p = output (conjG g s) q)))]
  apply total_congr
  intro p
  rw [← re (fun q => weight (output (conjG g s) (conjG g p) = output (conjG g s) q))]
  apply total_congr
  intro q
  simp only [output_eq, inj.eq_iff]

private theorem all_shifts_bound (xs : List G) (nd : xs.Nodup) (all : ∀ x, x ∈ xs) :
    total xs (collisionPairs xs) ≤ xs.length * total xs (centralizerSize xs) := by
  calc
    _ = total xs (fun p => total xs (fun t => total xs (fun q =>
        weight (output t p = output t q)))) := total_swap _ _ _
    _ ≤ total xs (fun _ => total xs (centralizerSize xs)) := by
      apply total_mono
      intro p
      rw [total_swap]
      calc
        _ ≤ total xs (fun q => centralizerSize xs (ι q ⋆ p)) := total_mono xs (pair_shifts_le xs nd all p)
        _ = _ := reindex xs nd all (fun q => ι q ⋆ p) (fun x => p ⋆ ι x)
          (fun x => by simp) (fun x => by simp [GroupOps.assoc]) _
    _ = _ := total_const _ _

/-- Fixed public shift. Divide both sides by the group order to bound the
input-weighted mean preimage count by |C(s)| times the class number. -/
theorem fixed_mean_bound (xs : List G) (nd : xs.Nodup) (all : ∀ x, x ∈ xs) (s : G) :
    collisionPairs xs s ≤
      centralizerSize xs s * ((classes (conjugation G) xs).length * xs.length) := by
  have mult : xs.length * collisionPairs xs s ≤
      xs.length * (centralizerSize xs s * total xs (centralizerSize xs)) := by
    calc
      _ = total xs (fun _ => collisionPairs xs s) := (total_const _ _).symm
      _ = total xs (fun g => collisionPairs xs (conjG g s)) :=
        total_congr _ (fun g => (fixed_pair_invariant xs nd all g s).symm)
      _ ≤ _ := orbit_bound xs nd all s (collisionPairs xs)
      _ ≤ _ := Nat.mul_le_mul_left _ (all_shifts_bound xs nd all)
      _ = _ := by ac_rfl
  have pos : 0 < xs.length := List.length_pos_of_mem (all s)
  have bound := Nat.le_of_mul_le_mul_left mult pos
  simpa only [total, centralizer_sum xs nd all] using bound

end VMPC.Multiplicity


namespace VMPC.ClassCount

/-- A permutation of the actual labels, with a two-sided inverse. -/
structure LabelPerm (n : Nat) where
  f : Fin n → Fin n
  back : Fin n → Fin n
  left : ∀ x, back (f x) = x
  right : ∀ x, f (back x) = x

namespace LabelPerm

@[ext] theorem ext {p q : LabelPerm n} (h : ∀ x, p.f x = q.f x) : p = q := by
  have hf := funext h
  have hb : p.back = q.back := by
    funext x
    calc
      p.back x = q.back (q.f (p.back x)) := (q.left _).symm
      _ = q.back x := by rw [← h, p.right]
  cases p
  cases q
  cases hf
  cases hb
  rfl

instance : GroupOps (LabelPerm n) where
  mul p q :=
    ⟨p.f ∘ q.f, q.back ∘ p.back, by intro x; simp [p.left, q.left],
      by intro x; simp [p.right, q.right]⟩
  one := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  inv p := ⟨p.back, p.f, p.right, p.left⟩
  assoc _ _ _ := ext fun _ => rfl
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  inv_mul p := ext p.left
  mul_inv p := ext p.right

noncomputable instance : DecidableEq (LabelPerm n) := Classical.typeDecidableEq _

def rotate (a : Fin (n + 1)) : LabelPerm (n + 1) where
  f x := x + a
  back x := x - a
  left x := by grind
  right x := by grind

def successor (n : Nat) : LabelPerm (n + 1) := rotate 1

theorem commutes_iff_rotation (g : LabelPerm (n + 1)) :
    GroupOps.mul g (successor n) = GroupOps.mul (successor n) g ↔ g = rotate (g.f 0) := by
  constructor
  · intro h
    have step (x : Fin (n + 1)) : g.f (x + 1) = (g.f x) + 1 :=
      congrArg (fun z : LabelPerm (n+1) => z.f x) h
    apply ext
    intro x
    change g.f x = x + g.f 0
    induction x using Fin.induction with
    | zero => simp
    | succ j ih =>
      have hj : j.castSucc + (1 : Fin (n+1)) = j.succ := by
        apply Fin.ext
        simp [Fin.val_succ]
      rw [← hj, step, ih]
      grind
  · intro h
    generalize hat : g.f 0 = a at h
    rw [h]
    apply ext
    intro x
    change (x + 1) + a = (x + a) + 1
    grind

theorem centralizer_successor (elements : List (LabelPerm (n + 1)))
    (nd : elements.Nodup) (allElements : ∀ p, p ∈ elements) :
    centralizerSize elements (successor n) = n + 1 := by
  let commutes := fun g : LabelPerm (n+1) =>
    decide (GroupOps.mul g (successor n) = GroupOps.mul (successor n) g)
  let fixed := elements.filter commutes
  have member (g : LabelPerm (n+1)) : g ∈ fixed ↔ g = rotate (g.f 0) := by
    simp only [fixed, List.mem_filter, commutes, decide_eq_true_eq, commutes_iff_rotation, allElements,
      true_and]
  have h := perm_map_of_bijection fixed (List.finRange (n+1)) (nd.filter _) (List.nodup_finRange _)
    (fun g => g.f 0) rotate (fun _ _ => List.mem_finRange _)
    (fun a _ => (member _).2 (by simp [rotate]))
    (fun g h => ((member g).1 h).symm) (fun _ _ => by simp [rotate])
  simpa only [centralizerSize, List.countP_eq_length_filter, List.length_map, List.length_finRange,
    fixed, commutes] using h.length_eq

end LabelPerm
end VMPC.ClassCount


namespace VMPC.ClassCount.LabelPerm

private def liftMap (f : Fin n → Fin n) : Fin (n+1) → Fin (n+1) :=
  Fin.cases 0 fun i => (f i).succ

private def liftZero (p : LabelPerm n) : LabelPerm (n+1) where
  f := liftMap p.f
  back := liftMap p.back
  left := Fin.cases rfl (by intro i; simp [liftMap, p.left])
  right := Fin.cases rfl (by intro i; simp [liftMap, p.right])

private def trim (p : LabelPerm (n+1)) (h : p.f 0 = 0) : LabelPerm n := by
  have hz : p.back 0 = 0 := by simpa only [h] using p.left 0
  have hf (i : Fin n) : p.f i.succ ≠ 0 := by
    intro e
    have eq := congrArg p.back e
    rw [p.left, hz] at eq
    exact i.succ_ne_zero eq
  have hb (i : Fin n) : p.back i.succ ≠ 0 := by
    intro e
    have eq := congrArg p.f e
    rw [p.right, h] at eq
    exact i.succ_ne_zero eq
  exact ⟨fun i => (p.f i.succ).pred (hf i), fun i => (p.back i.succ).pred (hb i),
    fun i => by apply Fin.succ_inj.mp; simp [p.left],
    fun i => by apply Fin.succ_inj.mp; simp [p.right]⟩

private theorem lift_trim (p : LabelPerm (n+1)) (h : p.f 0 = 0) : liftZero (trim p h) = p := by
  apply ext
  intro x
  induction x using Fin.cases with
  | zero => exact h.symm
  | succ i =>
    simp [liftZero, liftMap, trim]

-- Every permutation is given uniquely by its value at zero and a permutation
-- of the other labels after rotating that value back to zero.
private def buildPerm (a : Fin (n+1)) (p : LabelPerm n) : LabelPerm (n+1) :=
  GroupOps.mul (rotate a) (liftZero p)

private theorem build_zero (a : Fin (n+1)) (p : LabelPerm n) : (buildPerm a p).f 0 = a := by
  change 0 + a = a
  simp

private theorem build_succ (a : Fin (n+1)) (p : LabelPerm n) (i : Fin n) :
    (buildPerm a p).f i.succ = (p.f i).succ + a := rfl

private theorem build_inj {a b : Fin (n+1)} {p q : LabelPerm n}
    (h : buildPerm a p = buildPerm b q) : a = b ∧ p = q := by
  have atZero := congrArg (fun r : LabelPerm (n+1) => r.f 0) h
  simp only [build_zero] at atZero
  subst b
  refine ⟨rfl, ext (fun i => ?_)⟩
  have atSucc := congrArg (fun r : LabelPerm (n+1) => r.f i.succ) h
  simp only [build_succ] at atSucc
  apply Fin.succ_inj.mp
  grind

private theorem build_surj (p : LabelPerm (n+1)) : ∃ a q, buildPerm a q = p := by
  let a := p.f 0
  let z := GroupOps.mul (GroupOps.inv (rotate a)) p
  have hz : z.f 0 = 0 := by
    change p.f 0 - p.f 0 = 0
    grind
  refine ⟨a, trim z hz, ?_⟩
  unfold buildPerm
  rw [lift_trim]
  apply ext
  intro x
  change p.f x - a + a = p.f x
  grind

/-- Enumeration by successively adjoining one label. -/
def enumeration : (n : Nat) → List (LabelPerm n)
  | 0 => [GroupOps.one]
  | n+1 => (List.finRange (n+1)).flatMap fun a => (enumeration n).map (buildPerm a)

theorem mem_enumeration (n : Nat) (p : LabelPerm n) : p ∈ enumeration n := by
  induction n with
  | zero =>
    have he : p = GroupOps.one := ext (fun i => Fin.elim0 i)
    simp [enumeration, he]
  | succ n ih =>
    obtain ⟨a, q, rfl⟩ := build_surj p
    exact List.mem_flatMap.mpr ⟨a, List.mem_finRange _, List.mem_map.mpr ⟨q, ih q, rfl⟩⟩

theorem nodup_enumeration (n : Nat) : (enumeration n).Nodup := by
  induction n with
  | zero => simp [enumeration]
  | succ n ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      exact ih.map _ (fun _ _ h e => h (build_inj e).2)
    · apply (List.nodup_finRange _).imp
      intro a b hab x hx y hy he
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact hab (build_inj he).1

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

theorem length_enumeration (n : Nat) : (enumeration n).length = factorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h (xs : List (Fin (n+1))) :
        (xs.flatMap (fun a => (enumeration n).map (buildPerm a))).length = xs.length * factorial n := by
      induction xs with
      | nil => simp
      | cons a xs hs =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, hs, ih, Nat.succ_mul]
        omega
    simpa [enumeration, factorial] using h (List.finRange (n+1))

theorem enumerated_centralizer_successor (n : Nat) :
    centralizerSize (enumeration (n+1)) (successor n) = n+1 :=
  centralizer_successor _ (nodup_enumeration _) (mem_enumeration _)

end VMPC.ClassCount.LabelPerm

namespace VMPC.Multiplicity

open VMPC.ClassCount VMPC.ClassCount.LabelPerm

/-- k is the number of actual conjugacy classes of the enumerated
permutation group. The sum counts every preimage of a uniformly sampled
input's output, before normalization by (n+1)!. -/
theorem successor_input_sum (n : Nat) :
    let xs := enumeration (n+1)
    let k := (classes (conjugation (LabelPerm (n+1))) xs).length
    (xs.map (fun p => fiberSize xs (successor n) (output (successor n) p))).sum ≤
      (n+1) * (k * factorial (n+1)) := by
  dsimp only
  rw [← input_sum]
  simpa only [enumerated_centralizer_successor, length_enumeration] using
    fixed_mean_bound (enumeration (n+1)) (nodup_enumeration _) (mem_enumeration _) (successor n)

end VMPC.Multiplicity
