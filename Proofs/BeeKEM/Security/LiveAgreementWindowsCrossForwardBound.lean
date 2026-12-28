module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossForwardRelay
public import Proofs.BeeKEM.Security.GeneralRecoverySuffix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Forward

open IdealSecret SingleChallenge Wide Wide.Select Wide.Select.Timing
open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune
open Phase.Learning.BatchFit.Prune.Filtered
open Common.Pack

variable {m q k d W n L : Nat} {i j a b : Wide.Slot q} {x : User m}
    {s : View} {t v : Trace m} {xs : Set (Trace m)} {use : Common.Access m}

open Neighborhood (Coord)
open VCD.Input.Training

def Published (t : Trace m) (i b : Wide.Slot q) : Prop :=
  Checkpoint t.log (i.val+1) ∧ b.val+1 ∈ t.dag.atEvent (i.val+1) ∧
    (Asked t.log (b.val+1) ∨ ∃ a, Via t i a b)

theorem published (hit : Common.Targets use t.log i)
    (path : RosterDepends t.dag t.log i b) : Published t i b :=
  ⟨hit.checkpoint,path.in_view,or_iff_not_imp_left.mpr (via hit.checkpoint.1 path)⟩

def Posted (t : Trace m) : Coord m q → Prop
  | .inl x => ∃ i b : Wide.Slot q, Published t i b ∧ RosterInitial t.dag t.log b x
  | .inr j => Checkpoint t.log (j.val+1) ∨
      ∃ i b, Published t i b ∧ RosterRow t.dag t.log b j

theorem posted {c : Coord m q} (hit : Neighborhood.value (Common.least q use t) c = true) :
    Posted t c := by
  cases c with
  | inl x =>
    obtain ⟨i,targ,b,path,init⟩ := Common.least_initial.mp hit
    exact ⟨i,b,published targ path,init⟩
  | inr j =>
    obtain ⟨i,targ,path⟩ := Common.least_row.mp hit
    rcases path.cases_tail with eq | ⟨b,sub,edge⟩
    · exact .inl (eq ▸ targ.checkpoint)
    exact .inr ⟨i,b,published targ sub,edge⟩

def Confirmed (t : Trace m) : Coord m q → Prop
  | .inl x => ∀ s, Query.compromise x s ∈ t.log →
      Available t x s ∨ Suffix t.dag t.log x s (Scan.lastAdd t.log s x)
  | .inr j => ∀ x s, Query.compromise x s ∈ t.log → j.val+1 ∈ s →
      Query.update x (j.val+1) ∈ t.log →
      Ready t x s j ∨ Suffix t.dag t.log x s (j.val+1)

theorem confirmed {c : Coord m q} (ok : Confirmed t c) (log : Actual t.dag t.log)
    (safe : BeePred t.dag k t.log) : Labeling.permitted k t c = true := by
  cases c with
  | inl x =>
    apply Labeling.permitted_initial.mpr
    intro s leak
    rcases ok s leak with yes|done
    · exact yes.aged log safe leak
    rw [← Scan.after_adds]
    exact done.bound safe leak (log.closed _ _ leak)
  | inr j =>
    apply Labeling.permitted_row.mpr
    intro x s leak seen up
    rcases ok x s leak seen up with yes|done
    · exact yes.aged log safe leak seen up
    exact done.bound safe leak (log.closed _ _ leak)

def Aligned (xs : Set (Trace m)) (D : Finset (Coord m q)) : Prop :=
  ∀ c, c ∉ D → ∀ v ∈ xs, Posted v c → ∀ t ∈ xs, Confirmed t c

variable {D : Finset (Coord m q)} {F : Feature m q W}

theorem Aligned.includes (ok : Aligned xs D)
    (real : ∀ t ∈ xs, Actual t.dag t.log ∧ BeePred t.dag k t.log)
    {c : Coord m q} (hit : VCD.relevant F k xs c) : c ∈ D := by
  obtain ⟨t,ht,v,hv,eq⟩ := hit
  simp only [clash,Bool.and_eq_true,Bool.not_eq_true'] at eq
  by_contra off
  have yes := confirmed (ok c off v hv (posted eq.1.1) t ht) (real t ht).1 (real t ht).2
  exact Bool.false_ne_true (eq.2.symm.trans yes)

theorem Aligned.sparse (ok : Aligned xs D)
    (real : ∀ t ∈ xs, Actual t.dag t.log ∧ BeePred t.dag k t.log) (F : Feature m q W) :
    VCD.Input.sparse F k xs (2^D.card) := by
  intro s f _ edges
  have inj : Function.Injective (fun v : s ↦ fun a : D ↦ v.val a.val) := by
    intro u v same
    apply Subtype.ext
    obtain ⟨x,_,_,hx,_⟩ := edges u.val u.property
    obtain ⟨y,_,_,hy,_⟩ := edges v.val v.property
    rw [← hx,← hy]
    refine VCD.Input.agree.mpr ?_
    intro c hit
    have key := congrFun same ⟨c,ok.includes real hit⟩
    change u.val c = v.val c at key
    rw [← hx,← hy] at key
    simpa [VCD.Input.restrict, hit] using key
  simpa using Fintype.card_le_of_injective _ inj

theorem Aligned.width (ok : Aligned xs D)
    (real : ∀ t ∈ xs, Actual t.dag t.log ∧ BeePred t.dag k t.log)
    (Y : Fin n → Trace m) (sub : Set.range Y ⊆ xs) :
    Panel.width q k Y ≤ 2^D.card := by
  have small : Aligned (Set.range Y) D := fun c h v hv yes t ht ↦
    ok c h v (sub hv) yes t (sub ht)
  exact (Panel.compares q k Y).lower (Panel.drawn q k Y)
    (small.sparse (fun t ht ↦ real t (sub ht)) (VCD.Input.Ordinary.observation m q))

theorem Aligned.pass (ok : Aligned xs D)
    (real : ∀ t ∈ xs, EntryLog t.dag t.log ∧ BeePred t.dag k t.log)
    (localSteps : ∀ t ∈ xs, ∀ i ∈ maxima q t, Hops t i)
    (Y : Fin n → Trace m) (sub : Set.range Y ⊆ xs) :
    Panel.pass q k (2^D.card) Y = true := by
  refine Panel.pass_iff.mpr ⟨?_,ok.width (fun t h ↦
    ⟨(real t h).1.toActual,(real t h).2⟩) Y sub⟩
  intro t h
  obtain ⟨log,safe⟩ := real t (sub h)
  exact clear (maxima_roots _ _) log.toActual safe
    (fun i mem ↦ (localSteps t (sub h) i mem).local log)

theorem Aligned.noExceptions (ok : Aligned xs (∅ : Finset (Coord m q)))
    (real : ∀ t ∈ xs, Actual t.dag t.log ∧ BeePred t.dag k t.log)
    (Y : Fin n → Trace m) (sub : Set.range Y ⊆ xs) :
    Panel.pass q k 1 Y = true := by
  refine Panel.pass_iff.mpr ⟨?_,by simpa using ok.width real Y sub⟩
  intro t h
  obtain ⟨log,safe⟩ := real t (sub h)
  apply Scan.outsideWallet_iff.mpr
  exact Labeling.wallet_iff_permitted.mpr fun c need ↦
    confirmed (ok c (Finset.notMem_empty _) t (sub h) (posted need) t (sub h)) log safe

end Observe.Windows.Cross.Projection.Forward

end Proofs.BeeKEM.Security.Live.Agreement
