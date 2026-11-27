import Std

/-!
Finite counterexamples to inferring negligible polynomial-budget success
from a mean cost alone. No running-time claim about an actual VMPC1
inverter is assumed or concluded.
-/
namespace VMPC.MeanCost

-- n equally likely labels, n−1 cheap rows, one exceptional row.
def profile (n k budget : Nat) : List Nat :=
  List.replicate (n-1) budget ++ [budget + n*(k-budget)]

theorem exact_mean_and_cutoff {n k budget : Nat} (hn : 0 < n) (hk : budget < k) :
    (profile n k budget).length = n ∧ (profile n k budget).sum = n*k ∧
    (profile n k budget).countP (fun t => decide (t ≤ budget)) = n-1 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have pos : 0 < (a+1)*(k-budget) := Nat.mul_pos (by omega) (by omega)
  have expensive : ¬ budget + (a+1)*(k-budget) ≤ budget := by omega
  constructor
  · simp [profile]
  constructor
  · simp only [profile, Nat.succ_sub_one, List.sum_append, List.sum_replicate_nat,
        List.sum_cons, List.sum_nil, Nat.add_zero]
    calc
      _ = (a+1)*budget + (a+1)*(k-budget) := by rw [Nat.succ_mul a budget]; ac_rfl
      _ = (a+1)*k := by rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hk)]
  · simp [profile, List.countP_replicate, expensive]

-- Tag zero carries the identity; tag one carries the original map g.
def tagged (g : α → α) : Bool × α → Bool × α
  | (false, x) => (false, x)
  | (true, x) => (true, g x)

def quick : Bool × α → Option (Bool × α)
  | (false, x) => some (false, x)
  | (true, _) => none

theorem quick_succeeds_iff (g : α → α) (b : Bool) (x : α) :
    (∃ r, quick (tagged g (b, x)) = some r ∧
       tagged g r = tagged g (b,x)) ↔ b = false := by
  cases b <;> simp [tagged, quick]

theorem hard_branch (g : α → α) (decode : Bool × α → Bool × α)
    (complete : ∀ z, tagged g (decode (tagged g z)) = tagged g z) (x : α) :
    g (decode (true, g x)).2 = g x := by
  have h := complete (true, x)
  change tagged g (decode (true, g x)) = (true, g x) at h
  cases he : decode (true, g x) with
  | mk tag y =>
    rw [he] at h
    cases tag <;> simp_all [tagged]

end VMPC.MeanCost
