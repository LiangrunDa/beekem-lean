module

public import Proofs.BeeKEM.Security.LiveAgreementProtectPrefix
public import Proofs.BeeKEM.Security.PhaseTrafficPrefixAudit
public import Proofs.BeeKEM.Security.PhaseTrafficBandsPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows

open List
open IdealSecret SingleChallenge Wide Wide.Select
open Phase.Learning.BatchFit.Prune.Filtered.Meter (mark_value mark_steps checkCost)
open Cost (Tick ViewBound)

variable {m q d k n : Nat} {g : DAG} {qs : List (Query (User m))}
    {t : Transcript (User m)}

def largest (g : DAG) (qs : List (Query (User m))) : Nat → Tick Nat
  | 0 => ⟨0,1⟩
  | h+1 =>
    let now := Cost.check g (h+1) qs
    if now.value then ⟨h+1,now.steps+4⟩ else
      let prev := largest g qs h
      ⟨prev.value,now.steps+4+prev.steps⟩

theorem largest_spec (g : DAG) (qs : List (Query (User m))) (h : Nat) :
    let b := (largest g qs h).value
    b ≤ h ∧ (0 < b → BeePred g b qs) ∧
      ∀ j, 0 < j → j ≤ h → BeePred g j qs → j ≤ b := by
  induction h with
  | zero => exact ⟨le_rfl,fun bad ↦ (Nat.lt_irrefl _ bad).elim,fun _ _ l _ ↦ l⟩
  | succ h ih =>
    simp only [largest]
    split
    · rename_i yes
      exact ⟨le_rfl,fun _ ↦ (Cost.check_iff ..).mp yes,fun _ _ l _ ↦ l⟩
    rename_i no
    refine ⟨ih.1.trans (Nat.le_succ _),ih.2.1,?_⟩
    intro j pos le safe
    apply ih.2.2 j pos _ safe
    by_contra! gt
    obtain rfl : j = h+1 := by omega
    exact no ((Cost.check_iff ..).mpr safe)

def probe (m q : Nat) : Probe (User m) := fun g qs ↦
  let d := largest g qs (q+2)
  if d.value = 0 then ⟨true,d.steps+3⟩ else
    let result := Phase.Learning.BatchFit.Prune.Filtered.Meter.mark q d.value ⟨g,qs,false,false⟩
    ⟨result.value.1,d.steps+result.steps+7⟩

theorem down (ok : Common.clear q (Common.all m) k t = true) (le : d ≤ k) :
    Common.clear q (Common.all m) d t = true := by
  rw [Common.clear,Scan.outsideWallet_iff,Scan.limits_iff] at ok ⊢
  exact fun _ h ↦ le.trans (ok _ h)

theorem probe_iff (q : Nat) (t : Transcript (User m)) :
    (probe m q t.dag t.log).value = true ↔
      ∀ d, 0 < d → d ≤ q+2 → BeePred t.dag d t.log →
        Common.clear q (Common.all m) d t = true := by
  obtain ⟨bound,valid,top⟩ := largest_spec t.dag t.log (q+2)
  simp only [probe]
  split
  · rename_i none
    refine ⟨fun _ d pos le good ↦ ?_,fun _ ↦ rfl⟩
    have lt := pos.trans_le (top d pos le good)
    rw [none] at lt
    exact (Nat.lt_irrefl _ lt).elim
  rename_i some
  rw [mark_value]
  have pos := Nat.pos_of_ne_zero some
  exact ⟨fun ok d positive le safe ↦ down (t := t) ok (top d positive le safe),
    fun all ↦ all _ pos bound (valid pos)⟩

theorem probe_all (len : t.log.length ≤ q+1) :
    (probe m q t.dag t.log).value = true ↔
      ∀ d, 0 < d → BeePred t.dag d t.log → Common.clear q (Common.all m) d t = true := by
  rw [probe_iff]
  refine ⟨fun ok d pos safe ↦ ?_,fun ok d pos _ ↦ ok d pos⟩
  have small : 0 < min d (q+2) := lt_min pos (Nat.succ_pos _)
  exact Phase.Traffic.Bands.clear_cap len
    (ok _ small (min_le_right _ _) (safe.shorten small (min_le_left _ _)))

theorem probe_nil (m q : Nat) (g : DAG) : (probe m q g []).value = true := by
  apply (probe_iff q ⟨g,[],false,false⟩).mpr
  intro d _ _ _
  apply Common.clear_of_empty
  rintro ⟨i,_,x,mem⟩
  contradiction

def searchCost (q h : Nat) := h * (Cost.checkBound (q+1) (q+1) + 4) + 1

theorem largest_steps (h : Nat) (len : qs.length ≤ q+1) (views : ViewBound qs (q+1)) :
    (largest g qs h).steps ≤ searchCost q h := by
  induction h with
  | zero => simp only [largest,searchCost,Nat.zero_mul,Nat.zero_add,le_refl]
  | succ h ih =>
    have paid : (Cost.check g (h+1) qs).steps ≤ Cost.checkBound (q+1) (q+1) :=
      Cost.check_steps len views
    simp only [largest]
    unfold searchCost at *
    rw [Nat.succ_mul]
    split <;> dsimp only <;> omega

def price (m q : Nat) := searchCost q (q+2) + checkCost m q + 7

theorem probe_steps (g : DAG) (qs : List (Query (User m)))
    (len : qs.length ≤ q+1) (views : ViewBound qs (q+1)) :
    (probe m q g qs).steps ≤ price m q := by
  have find := largest_steps (g := g) (q+2) len views
  simp only [probe]
  unfold price
  split
  · dsimp only
    omega
  exact Nat.add_le_add_right (Nat.add_le_add find
    (mark_steps q _ ⟨g,qs,false,false⟩ len views)) _

theorem price_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ price (m z) (q z)) :=
  let n := pq.add (PolyBound.const 1)
  let search := ((pq.add (PolyBound.const 2)).mul
    ((Cost.check_poly n n).add (PolyBound.const 4))).add (PolyBound.const 1)
  let wallet := (((Phase.Learning.Meter.close_poly pm pq n).add (Select.Meter.Log.extract_poly n)).add
    (Lottery.Audit.wallet_poly pq n)).add (PolyBound.const 6)
  (search.add wallet).add (PolyBound.const 7)

theorem within (R : Type) (m q : Nat) :
    (protect (R := R) (probe m q)).Within (q+1) (protectCharge (q+1) (price m q)) :=
  protect_within R probe_steps

theorem poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ protectCharge (q z+1) (price (m z) (q z))) :=
  protect_poly (pq.add (PolyBound.const 1)) (price_poly pm pq)

end Observe.Windows

end Proofs.BeeKEM.Security.Live.Agreement
