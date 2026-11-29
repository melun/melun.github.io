import Std

/-!
Finite intersections of events on a common sample space. Each label denotes
one fixed predicate throughout a sequence of tests. A finite list of outcomes
represents the sample, and repeated outcomes are allowed.
-/

namespace VMPC.RepeatedEvents

variable {Label Outcome : Type}
variable (holds : Label → Outcome → Bool) (sample : List Outcome)

/-- Outcomes satisfying all previously tested labels, with their multiplicities. -/
def survivors (seen : List Label) : List Outcome :=
  sample.filter fun x => seen.all fun event => holds event x

theorem repeated_event {event : Label} {seen : List Label} (previous : event ∈ seen) :
    survivors holds sample (event :: seen) = survivors holds sample seen := by
  unfold survivors
  apply List.filter_congr
  intro x _
  simp only [List.all_cons]
  cases h : seen.all (fun e => holds e x) with
  | false => simp
  | true => simp [List.all_eq_true.mp h event previous]

/-- Keep exactly the labels at which the running intersection strictly shrinks. -/
def shrinkingLabels (seen : List Label) : List Label → List Label
  | [] => []
  | event :: rest =>
    let tail := shrinkingLabels (event :: seen) rest
    if (survivors holds sample (event :: seen)).length < (survivors holds sample seen).length
    then event :: tail
    else tail

private theorem shrinking_fresh (seen rest : List Label) :
    (shrinkingLabels holds sample seen rest).Nodup ∧
    (∀ e ∈ shrinkingLabels holds sample seen rest, e ∉ seen) ∧
    shrinkingLabels holds sample seen rest ⊆ rest := by
  induction rest generalizing seen with
  | nil => simp [shrinkingLabels]
  | cons event rest ih =>
    obtain ⟨distinct, fresh, subset⟩ := ih (event :: seen)
    simp only [shrinkingLabels]
    split
    next shrinks =>
      have first : event ∉ seen := by
        intro earlier
        rw [repeated_event holds sample earlier] at shrinks
        exact Nat.lt_irrefl _ shrinks
      refine ⟨List.nodup_cons.mpr ⟨?_, distinct⟩, ?_, ?_⟩
      · intro later
        exact fresh event later (List.mem_cons_self)
      · intro e kept
        rcases List.mem_cons.mp kept with rfl | later
        · exact first
        · exact fun earlier => fresh e later (List.mem_cons_of_mem _ earlier)
      · intro e kept
        rcases List.mem_cons.mp kept with rfl | later
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (subset later)
    next =>
      refine ⟨distinct, ?_, ?_⟩
      · exact fun e later earlier => fresh e later (List.mem_cons_of_mem _ earlier)
      · exact fun _ later => List.mem_cons_of_mem _ (subset later)

/-- At most one strict decrease per catalog entry, even with intervening
tests that leave the intersection unchanged. No independence is assumed. -/
theorem shrinking_count_le_catalog (catalog seen tests : List Label) (listed : tests ⊆ catalog) :
    (shrinkingLabels holds sample seen tests).length ≤ catalog.length := by
  obtain ⟨distinct, _, subset⟩ := shrinking_fresh holds sample seen tests
  exact distinct.length_le_of_subset (fun _ kept => listed (subset kept))

end VMPC.RepeatedEvents
