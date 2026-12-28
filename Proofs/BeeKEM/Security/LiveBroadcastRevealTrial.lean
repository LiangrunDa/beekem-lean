module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads.Trial

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Common.Route (Initial)
open Proofs.BeeKEM.Security.Batch (Pair)
open Warm (Outcome End)
variable {m n p r q h k : Nat}

abbrev Test (P : Suite) (n : Nat) := Pair P → Bits (n+1) → Bool

def passed (test : Test P n) : Signal P n → Bool
  | (x :: _, some y) => test x y
  | _ => false

variable (test : Test P n) (width : Fin (m+1)) (r p : Nat)

def policy : Plan P n (0 : All.People m) where
  limit := p
  more _ ls := !(ls.head?.any (passed test))
  close _ ls := if ls.length = p+1 then Warm.Stop.group (Fin.last m) (r+1) else Warm.Stop.group width r
  vote := id

def budget (m p r : Nat) := Warm.Stop.budget m p r + (p+1)

theorem budget_poly {m p r : Nat → Nat} (pm : PolyBound m) (pp : PolyBound p)
    (pr : PolyBound r) : PolyBound (fun z ↦ budget (m z) (p z) (r z)) :=
  (Warm.Stop.budget_poly pm pp pr).add (pp.add (PolyBound.const 1))

theorem fits : (policy test width r p).Fits (budget m p r) := by
  intro keys ls d _ small
  apply Nat.add_le_add _ (Nat.succ_le_succ small)
  dsimp only [policy]
  split
  · exact Warm.Stop.finish r (Fin.last m) small le_rfl
  · exact Warm.Stop.finish r width small (Nat.le_succ _)

theorem enough : p ≤ budget m p r + 1 := by unfold budget; omega

variable (keys : Initial P (m+1)) (feed : Nat → Signal P n)

def quiet (d left : Nat) :=
  ∀ j, d ≤ j → j < d+left → passed test (feed j) = false

def run (d left : Nat) := (policy test width r p).resolve keys feed left d (previous feed (d+1))

theorem last (d : Nat) (done : d = p) : run test width r p keys feed d 0 = Warm.Stop.full m p r := by
  subst d
  simp only [run, Plan.resolve, Plan.endAt, policy, previous, List.length_map,
    List.length_reverse, List.length_range, ↓reduceIte, Warm.Stop.full]

theorem step (d left : Nat) (lt : d < p) :
    run test width r p keys feed d (left+1) =
      if passed test (feed d) then Warm.Stop.quick width d r
      else run test width r p keys feed (d+1) left := by
  have len : (previous feed (d+1)).length ≠ p+1 := by simp [previous, lt.ne]
  rw [run, Plan.resolve, run, next feed (d+1)]
  have head : (previous feed (d+1)).head? = some (feed d) := by rw [next]; rfl
  simp only [policy, head, Option.any_some, Plan.endAt, ite_eq_right len, Warm.Stop.quick]
  cases passed test (feed d) <;> rfl

theorem quiet_iff (d left : Nat) (sum : d+left = p) :
    run test width r p keys feed d left = Warm.Stop.full m p r ↔ quiet test feed d left := by
  induction left generalizing d with
  | zero =>
    rw [last _ _ _ _ _ _ d sum]
    exact ⟨fun _ _ lo hi ↦ by omega, fun _ ↦ rfl⟩
  | succ l ih =>
    rw [step _ _ _ _ _ _ d l (by omega)]
    cases hit : passed test (feed d) with
    | true =>
      refine iff_of_false (fun eq ↦ ?_) (fun quiet ↦ ?_)
      · have bad : d = p := congrArg Outcome.early eq
        omega
      · exact Bool.false_ne_true ((quiet d le_rfl (by omega)).symm.trans hit)
    | false =>
      rw [ite_eq_right Bool.false_ne_true, ih (d+1) (by omega)]
      exact ⟨fun ok j lo hi ↦ (Nat.eq_or_lt_of_le lo).elim
        (fun eq ↦ eq ▸ hit) (fun lt ↦ ok j lt (by omega)),
        fun ok j lo hi ↦ ok j (by omega) (by omega)⟩

theorem earlier (d left : Nat) (sum : d+left = p) (stopped : ¬ quiet test feed d left) :
    ∃ i, d ≤ i ∧ i < p ∧ quiet test feed d (i-d) ∧ passed test (feed i) = true ∧
      run test width r p keys feed d left = Warm.Stop.quick width i r := by
  induction left generalizing d with
  | zero => exact (stopped (fun _ lo hi ↦ by omega)).elim
  | succ l ih =>
    rw [step _ _ _ _ _ _ d l (by omega)]
    cases hit : passed test (feed d) with
    | true => exact ⟨d,le_rfl,by omega,fun _ lo hi ↦ by omega,hit,rfl⟩
    | false =>
      have no : ¬ quiet test feed (d+1) l := by
        intro all
        apply stopped
        intro j lo hi
        rcases Nat.eq_or_lt_of_le lo with rfl | lt
        · exact hit
        · exact all _ lt (by omega)
      obtain ⟨i,lo,hi,silent,fire,eq⟩ := ih _ (by omega) no
      refine ⟨i,by omega,hi,?_,fire,eq⟩
      intro j lo' hi'
      rcases Nat.eq_or_lt_of_le lo' with rfl | lt
      · exact hit
      · exact silent _ lt (by omega)

theorem all_fallback :
    (policy test width r p).result keys feed = Warm.Stop.full m p r ↔ quiet test feed 0 p :=
  quiet_iff test width r p keys feed 0 p (Nat.zero_add _)

theorem quick_iff {i : Nat} (lt : i < p) :
    (policy test width r p).result keys feed = Warm.Stop.quick width i r ↔
      quiet test feed 0 i ∧ ¬ quiet test feed 0 (i+1) := by
  by_cases all : quiet test feed 0 p
  · rw [(all_fallback test width r p keys feed).mpr all]
    exact iff_of_false (fun eq ↦ lt.ne (congrArg Outcome.early eq.symm))
      (fun h ↦ h.2 fun j lo hi ↦ all j lo (by omega))
  obtain ⟨j,_,hi,before,hit,eq⟩ := earlier test width r p keys feed 0 p (Nat.zero_add _) all
  change run test width r p keys feed 0 p = _ ↔ _
  rw [eq]
  constructor
  · intro same
    have id : j = i := congrArg Outcome.early same
    subst j
    exact ⟨before,fun yes ↦ Bool.false_ne_true ((yes i (Nat.zero_le _) (by omega)).symm.trans hit)⟩
  · rintro ⟨early,no⟩
    have lo : i ≤ j := by
      by_contra! low
      exact Bool.false_ne_true ((early j (Nat.zero_le _) (by omega)).symm.trans hit)
    have upper : j ≤ i := by
      by_contra! high
      exact no (fun l h k ↦ before l h (by omega))
    exact congrArg (fun s ↦ Warm.Stop.quick width s r) (Nat.le_antisymm upper lo)

theorem active (k : Nat) :
    (0 < k ∧ k ≤ ((policy test width r p).result keys feed).last.late) ↔
      0 < k ∧ (k ≤ r ∨ k = r+1 ∧ quiet test feed 0 p) := by
  by_cases all : quiet test feed 0 p
  · rw [(all_fallback test width r p keys feed).mpr all]
    change (0 < k ∧ k ≤ r+1) ↔ _
    exact ⟨fun h ↦ ⟨h.1,if le : k ≤ r then .inl le else .inr ⟨by omega,all⟩⟩,
      fun h ↦ ⟨h.1,h.2.elim (fun _ ↦ by omega) (fun eq ↦ eq.1.le)⟩⟩
  · obtain ⟨_,_,_,_,_,eq⟩ := earlier test width r p keys feed 0 p (Nat.zero_add _) all
    change (0 < k ∧ k ≤ (run test width r p keys feed 0 p).last.late) ↔ _
    rw [eq]
    change (0 < k ∧ k ≤ r) ↔ _
    simp only [all, and_false, or_false]

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads.Trial
