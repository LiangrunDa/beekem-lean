module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingLocalWave
public import Proofs.BeeKEM.Security.GeneralRecoverySuffix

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

def Delivered (W : Wave m) (q : Nat) (t : Trace m) : Prop :=
  ∀ x s, Query.compromise x s ∈ t.log →
    (W.initial x = true → Suffix t.dag t.log x s (Scan.lastAdd t.log s x)) ∧
    ∀ j : Wide.Slot q, j.val+1 ∈ s → Query.update x (j.val+1) ∈ t.log →
      W.Opens t.log x (j.val+1) → Suffix t.dag t.log x s (j.val+1)

theorem Delivered.wallet {R : Fin B → Wave m} {a : Fin B}
    (ok : (R a).Delivered q t) (len : t.log.length ≤ q+1) (serial : Serial 1 t.log)
    (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log) :
    (selected R a q t).OutsideWallet t.log k := by
  intro u seen leak
  have closed := log.closed _ _ leak
  obtain ⟨initial,rows⟩ := ok u seen leak
  constructor
  · intro mark
    rw [← Scan.after_adds]
    exact (initial mark).bound safe leak closed
  · intro slot mark mem sent
    exact (rows slot mem sent ((selected_row R a len serial sent).mp mark)).bound safe leak closed

theorem between {R : Fin B → Wave m} {a : Fin B}
    (need : (R a).Needed q t) (ok : (R a).Delivered q t)
    (len : t.log.length ≤ q+1) (serial : Serial 1 t.log)
    (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log) :
    Between (feature m q) k (plan q R) a t :=
  ⟨fun _ ↦ need.initial, fun _ ↦ need.row len serial, ok.wallet len serial log safe⟩

def Confirm (t : Trace m) (x : User m) (s : View) : Prop :=
  Through t.log s (Scan.lastAdd t.log s x) ∨
    ∃ c, Checkpoint t.log c ∧ ¬ Timing.Early t.dag t.log c s ∧
      Timing.JoinsBefore t.dag t.log c s x

def Reached (t : Trace m) (s : View) (e : Nat) : Prop :=
  Through t.log s e ∨
    ∃ c, Checkpoint t.log c ∧ ¬ Timing.Early t.dag t.log c s ∧ e ∈ t.dag.atEvent c

def Seen (W : Wave m) (q : Nat) (t : Trace m) : Prop :=
  ∀ x s, Query.compromise x s ∈ t.log →
    (W.initial x = true → Confirm t x s) ∧
    ∀ j : Wide.Slot q, j.val+1 ∈ s → Query.update x (j.val+1) ∈ t.log →
      W.Opens t.log x (j.val+1) → Reached t s (j.val+1)

theorem Seen.delivered {W : Wave m} (seen : W.Seen q t) (log : EntryLog t.dag t.log) :
    W.Delivered q t := by
  intro u past leak
  obtain ⟨initial,rows⟩ := seen u past leak
  have closed := log.closed _ _ leak
  constructor
  · intro mark
    rcases initial mark with ⟨c,point,mem,le⟩ | ⟨c,point,late,before⟩
    · exact Suffix.of_number point mem closed le
    · exact Suffix.of_join log.toActual leak point late before
  · intro slot mem sent mark
    rcases rows slot mem sent mark with ⟨c,point,received,le⟩ | ⟨c,point,late,before⟩
    · exact Suffix.of_number point received closed le
    · exact Suffix.of_updated log leak point late before sent

theorem seen_of_asked {W : Wave m}
    (first : ∀ x s, Query.compromise x s ∈ t.log → W.initial x = true →
      Through t.log s (Scan.lastAdd t.log s x))
    (asked : ∀ x (i : Wide.Slot q), W.Opens t.log x (i.val+1) →
      Checkpoint t.log (i.val+1)) : W.Seen q t :=
  fun u past leak ↦ ⟨fun mark ↦ .inl (first u past leak mark),
    fun i mem _ mark ↦ .inl ⟨_,asked u i mark,mem,le_rfl⟩⟩

end Wave

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home
