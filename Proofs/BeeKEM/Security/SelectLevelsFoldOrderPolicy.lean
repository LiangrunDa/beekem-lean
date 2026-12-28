module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrderWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Instant

open Agreement
open Phase.Private.Single

open Finset
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (author author_of author_same)
open TracePlan (required)

variable {p : Rule (User m)} {t : Transcript (User m)} {M : Mask m q}
    {hh : 0 < h} {b : User m} {i j : Slot q} {e : Nat}

def keep (p : Rule (User m)) (q : Nat) : Policy m q where
  initial _ := false
  rows t j := p (author t j) (j.val+1)
  past _ _ _ eq := by rw [author_same eq]

theorem selected (run : Replay.RealLog q hh 1 t) (rot : Query.update b (j.val+1) ∈ t.log) :
    ((keep p q).atLog t).row j = p b (j.val+1) := by
  change p (author t j) (j.val+1) = _
  rw [author_of run rot]

theorem Ledger.keep_safe (ledger : Ledger p (Reserve.ids m) t) (run : Replay.RealLog q hh 1 t) :
    ((keep p q).atLog t).OutsideWallet t.log 1 := by
  exact ledger.wallet.mpr ⟨fun _ no ↦ Bool.noConfusion no,fun _ on _ rot ↦
    (selected run rot).symm.trans on⟩

theorem Ledger.full_iff (ledger : Ledger p (Reserve.ids m) t) (run : Replay.RealLog q hh 1 t)
    (hit : Screen.Accept 1 i.val t) :
    Online.Cuts.Full hh 1 i t ↔ Permitted p (required hh i t).leaves t := by
  rw [Online.Cuts.Full,TracePlan.full_iff hh,and_iff_right (run.ready hit),ledger.wallet]

theorem Ledger.covers_iff (ledger : Ledger p (Reserve.ids m) t) (run : Replay.RealLog q hh 1 t)
    (hit : Screen.Accept 1 i.val t) :
    Online.Covers ((keep p q).atLog t) hh 1 i t ↔ Online.Cuts.Full hh 1 i t := by
  refine ⟨Online.Cuts.full_of_cover run hit,fun full ↦ ?_⟩
  obtain ⟨init,rows⟩ := (ledger.full_iff run hit).mp full
  refine ⟨ledger.keep_safe run,fun _ on ↦ (init _ on).elim,fun j on ↦ ?_⟩
  obtain ⟨x,rot⟩ := SharedRows.issued run hit.2.2 (j := j) (of_decide_eq_true on)
  rw [selected run rot]
  exact rows j on x rot

end Instant

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
