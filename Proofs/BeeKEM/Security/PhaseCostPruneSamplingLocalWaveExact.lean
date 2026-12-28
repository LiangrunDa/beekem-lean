module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingLocalWaveDelivery

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home

open IdealSecret Wide Wide.Select Wide.Select.Common Batch.Path
open SingleChallenge
open Pack (Feature Online throughRow)
open HeldOut (Trace)
open Phase.Auto (Cuts)
open Cost (Tick)
open Pack.Feature.Recovery (feature)
open Wide.Select.Meter (Actor)
open Timing (Checkpoint Suffix Through EntryLog)
open Pack.Feature.Recovery (since)
open Pack (beforeRow Serial)

namespace Wave

variable {m q B k : Nat} {qs : List (Query (User m))} {t : Trace m}
    {x : User m} {s : View} {j : Wide.Slot q}

def Rotated (W : Wave m) (q k : Nat) (t : Trace m) : Prop :=
  ∀ x s, Query.compromise x s ∈ t.log →
    (W.initial x = true → k ≤ Scan.later t.log s x (Scan.lastAdd t.log s x)) ∧
    ∀ j : Wide.Slot q, j.val+1 ∈ s → Query.update x (j.val+1) ∈ t.log →
      W.Opens t.log x (j.val+1) → k ≤ Scan.issuedAfter t.log s x (j.val+1)

def Fits (W : Wave m) (q k : Nat) (t : Trace m) : Prop :=
  W.Needed q t ∧ W.Rotated q k t

theorem Seen.rotated {W : Wave m} (seen : W.Seen q t) (log : EntryLog t.dag t.log)
    (safe : BeePred t.dag k t.log) : W.Rotated q k t := by
  intro u past leak
  obtain ⟨initial,rows⟩ := seen.delivered log u past leak
  have closed := log.closed _ _ leak
  constructor
  · intro mark
    rw [← Scan.after_adds]
    exact (initial mark).bound safe leak closed
  exact fun i mem sent mark ↦ (rows i mem sent mark).bound safe leak closed

theorem fits_iff {D : Online m q B} {a : Fin B} {W : Wave m}
    (ini : D.initial a = W.initial)
    (row : ∀ x (j : Wide.Slot q), Query.update x (j.val+1) ∈ t.log →
      (((D.planWith (feature m q).cut).selected a t).row j = true ↔ W.Opens t.log x (j.val+1))) :
    W.Fits q k t ↔ Between (feature m q) k D a t := by
  constructor
  · rintro ⟨need,paid⟩
    refine ⟨fun u hit ↦ ?_,fun i hit ↦ ?_,?_⟩
    · change D.initial a u = true
      rw [ini]
      exact need.initial hit
    · obtain ⟨u,sent⟩ := Polar.Stagger.low_update (k := 0) (i := i) (x := t) hit
      obtain ⟨r,point,path⟩ := Common.least_row.mp hit
      exact (row u i sent).mpr ((need r ((Common.all_iff _ _).mp point) i path).2 u sent)
    intro u past leak
    obtain ⟨initial,rows⟩ := paid u past leak
    exact ⟨fun h ↦ initial (by rw [← ini]; exact h),fun i mark mem sent ↦
      rows i mem sent ((row u i sent).mp mark)⟩
  intro ok
  constructor
  · intro r point i path
    have target := (Common.all_iff _ r).mpr point
    constructor
    · intro u req
      rw [← ini]
      exact ok.initial u (Common.least_initial.mpr ⟨r,target,i,path,req⟩)
    exact fun u sent ↦ (row u i sent).mp (ok.row i (Common.least_row.mpr ⟨r,target,path⟩))
  intro u past leak
  obtain ⟨initial,rows⟩ := ok.wallet u past leak
  exact ⟨fun h ↦ initial (by change D.initial a u = true; rwa [ini]),
    fun i mem sent mark ↦ rows i ((row u i sent).mpr mark) mem sent⟩

theorem fits_iff_plan (R : Fin B → Wave m) (a : Fin B)
    (len : t.log.length ≤ q+1) (serial : Serial 1 t.log) :
    (R a).Fits q k t ↔ Between (feature m q) k (plan q R) a t :=
  fits_iff rfl (fun _ _ sent ↦ selected_row R a len serial sent)

def count (q : Nat) : Option Nat → Fin (q+2)
  | none => 0
  | some d => ⟨min d q+1,by omega⟩

def read (D : Online m q B) (a : Fin B) : Wave m where
  initial := D.initial a
  update e x state := D.read a (Repeated.slot q e) (Feature.key m
    ((finProdFinEquiv (x,count q state)).succ))

theorem read_iff (D : Online m q B) (a : Fin B) (serial : Serial 1 t.log)
    (sent : Query.update x (j.val+1) ∈ t.log) :
    ((D.planWith (feature m q).cut).selected a t).row j = true ↔
      (read D a).Opens t.log x (j.val+1) := by
  have slot : Repeated.slot q (j.val+1) = j := Fin.ext
    ((Repeated.slot_val (Nat.succ_le_of_lt j.isLt)).trans (Nat.add_sub_cancel j.val 1))
  change D.read a j (Feature.key m ((feature m q).get j (throughRow j t.log))) = true ↔ _
  rw [opens_iff serial sent,Feature.Recovery.feature_update x serial sent,read]
  simp only [slot,Feature.Recovery.encode,Feature.Recovery.counter,count]
  cases since x (beforeRow j t.log) <;> rfl

theorem fits_iff_read (D : Online m q B) (a : Fin B) (serial : Serial 1 t.log) :
    (read D a).Fits q k t ↔ Between (feature m q) k D a t :=
  fits_iff rfl (fun _ _ sent ↦ read_iff D a serial sent)

def check (W : Wave m) (q k : Nat) (t : Trace m) : Bool :=
  let S := selected (B := 1) (fun _ ↦ W) 0 q t
  let L := Common.least q (Common.all m) t
  (List.finRange (m+1)).all (fun x ↦ decide (L.initial x = true → S.initial x = true)) &&
  (List.finRange (q+1)).all (fun i ↦ decide (L.row i = true → S.row i = true)) &&
  Scan.outsideWallet S t.log k

theorem check_iff (W : Wave m) (len : t.log.length ≤ q+1) (serial : Serial 1 t.log) :
    W.check q k t = true ↔ W.Fits q k t := by
  rw [fits_iff_plan (B := 1) (fun _ ↦ W) 0 len serial]
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, Scan.outsideWallet_iff]
  exact ⟨fun h ↦ ⟨h.1.1,h.1.2,h.2⟩,fun h ↦ ⟨⟨h.initial,h.row⟩,h.wallet⟩⟩

end Wave

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home
