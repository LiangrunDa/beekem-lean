module

public import Proofs.BeeKEM.Security.SelectLevelsReplayMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open HeaderLog
open Cost (Tick scanBound scan_poly every every_steps)

variable (M : Profile m q) (k : Nat) (t : Transcript (User m))
    (same : HeaderLog.Equality m q h) (hh : 0 < h)

theorem valid_view {L : Type} [DecidableEq L] (z : Tags L m q h) :
    (Evidence.view k t z).Valid M ↔ M.leaves.OutsideWallet t.log k ∧
      ∀ i, Supports M i ((Evidence.view k t z).inputs i) := by
  rw [Evidence.wallet (z := z)]
  exact ⟨fun ok ↦ ⟨⟨ok.1,fun i ↦ (ok.2 i).1⟩,fun i ↦ (ok.2 i).2⟩,
    fun ⟨⟨ini,row⟩,ok⟩ ↦ ⟨ini,fun i ↦ ⟨row i,ok i⟩⟩⟩

def fiberAt (a : Address m q h) :=
  Evidence.group (HeaderLog.label same) (HeaderLog.label same a)

theorem represents {i : Slot q} {l : Nat} {ps : List (Finset (Address m q h))}
    (get : ((Evidence.observe 0 t same).inputs i)[l]? = some ps)
    {s : Finset (Address m q h)} (mem : s ∈ ps) :
    ∃ a, fiberAt same a = s := by
  simp only [Evidence.observe,Evidence.view] at get
  split at get
  · rw [List.getElem?_map] at get
    obtain ⟨xs,_,rfl⟩ := Option.map_eq_some_iff.mp get
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨a,ha⟩ := p.property
    exact ⟨a,congrArg (Evidence.group (HeaderLog.label same)) (Subtype.ext ha)⟩
  simp at get

abbrev Description (m q h : Nat) :=
  Finset (Address m q h) × (Slot q → Fin h → Finset (Address m q h))

noncomputable def describe : Description m q h := by
  classical
  exact ⟨Finset.univ.filter fun a ↦ ∃ x s, Query.compromise x s ∈ t.log ∧
    a ∈ Scan.walletAddresses q hh t.log k x s,
    fun i l ↦ Finset.univ.filter fun a ↦ ∃ ps,
      ((Evidence.observe 0 t same).inputs i)[l.val]? = some ps ∧ fiberAt same a ∈ ps⟩

def Consistent (c : Description m q h) : Prop :=
  (∀ a ∈ c.1, HeaderLog.retained (HeaderLog.label same) M.leaves (HeaderLog.label same a) = true) ∧
  ∀ i (l : Fin h), l.val+1 < M.keep i → ∀ a ∈ c.2 i l,
    ∃ b ∈ fiberAt same a, old i b ∧ M.mark b = true

theorem consistent_iff (bound : ∀ i, M.keep i ≤ h) :
    Consistent M same (describe k t same hh) ↔ M.Admitted hh k t same := by
  classical
  simp only [Profile.Admitted,Evidence.observe,valid_view,Profile.outside_zero,true_and,
    HeaderLog.returns,Scan.walletFor_iff,Consistent,describe,Finset.mem_filter,Finset.mem_univ]
  constructor
  · rintro ⟨ret,src⟩
    refine ⟨?_,fun x s leak a mem ↦ ret a ⟨x,s,leak,mem⟩⟩
    intro i l ps get low s mem
    obtain ⟨a,rfl⟩ := represents t same get mem
    exact src i ⟨l,lt_trans (Nat.lt_succ_self _) (low.trans_le (bound i))⟩ low a
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ps,get,mem⟩)
  rintro ⟨src,ret⟩
  constructor
  · rintro a ⟨x,s,leak,mem⟩
    exact ret x s leak a mem
  intro i l low a needed
  obtain ⟨ps,get,mem⟩ := (Finset.mem_filter.mp needed).2
  exact src i _ _ get low _ mem

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
