module

public import Proofs.BeeKEM.Security.CommonIntervalClipPair
public import Proofs.BeeKEM.Security.LiveBroadcastRevealChecked

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Growing.RepeatedRecovery.Broadcast.CommonRound.Roster

variable {P : Suite} {m n q h L : Nat}

def labels (P : Suite) (m n q : Nat) : OpeningReads.Trace P n m → Grouping.Labels q :=
  byMask (OpeningReads.catalogue m n q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (C : Tags P q → OpeningReads.Design P n m) (D : Data (User m) (Draw P m q h) P (n+1))
    (f : Transform (Draw P m q h) (n+1)) (k : Nat) (ok : OpeningReads.Design.Fits C) (S : Sources P Unit)

include ok

theorem reveal_scored :
    Scored (abundant (pool (labels P m n q) m) 4 k (all m)) k (OpeningReads.Design.start C)
      (OpeningReads.Design.observers C) D f (OpeningReads.Design.play C) S :=
  pair_score (OpeningReads.Design.checked C D f k ok S)

theorem reveal_binary :
    Checked (menus (binary q) (labels P m n q) m) (all m) k (OpeningReads.Design.start C)
      (OpeningReads.Design.observers C) D f (OpeningReads.Design.play C) S :=
  pair_checked (OpeningReads.Design.checked C D f k ok S)

theorem reveal_shared {R : Rows q L} (table : Enough 4 R) :
    Checked (menus R (labels P m n q) m) (all m) k (OpeningReads.Design.start C)
      (OpeningReads.Design.observers C) D f (OpeningReads.Design.play C) S :=
  table.checked (reveal_scored C D f k ok S)

omit ok in
theorem every_report (q : Nat) :
    ∃ R : Rows q (RowCode.length q 4), Enough 4 R ∧
      ∀ {P : Suite} [MeasurableSpace P.PK] [MeasurableSpace P.SK]
        [MeasurableSpace P.DK] [MeasurableSpace P.Coins] {m n h : Nat}
        (C : Tags P q → OpeningReads.Design P n m) (D : Data (User m) (Draw P m q h) P (n+1))
        (f : Transform (Draw P m q h) (n+1)) (k : Nat), OpeningReads.Design.Fits C →
        ∀ S : Sources P Unit, Checked (menus R (labels P m n q) m) (all m) k (OpeningReads.Design.start C)
          (OpeningReads.Design.observers C) D f (OpeningReads.Design.play C) S := by
  obtain ⟨R,valid⟩ := universal q (show 0 < 4 by decide)
  exact ⟨R,valid,fun C D f k ok S ↦ reveal_shared C D f k ok S valid⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared
