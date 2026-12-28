module

public import Proofs.BeeKEM.Security.PhaseTrafficScanAuditProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows.Intervals

open Wide IdealSecret SingleChallenge
open Agreement.Observe (protect)
open List

open Wide.Select Timing
open Agreement.Observe.Windows (latest latest_pre latest_eq margin margin_eq margin_pre restored)
open Learning (Replayed)
open Bands.Mirror (Test)
open Learning.BatchFit.Prune (Between)
open Frontier (users)

variable {m q : Nat → Nat} (r z : Nat)
    {xs : List (Query (User (m z)))} {d : Nat} {t : Transcript (User (m z))}

def Enough {n : Nat} (r q : Nat) (xs : List (Query (User n))) : Prop :=
  ∀ d, 0 < d → d ≤ q+2 → Test r q d (Agreement.Observe.Windows.entry (latest d xs))

theorem fits_iff (seq : Common.Pack.Serial 1 t.log) :
    Audit.Fits (tables m q r) z d t ↔ Test r (q z) d t := by
  constructor
  · rintro ⟨i,h⟩
    exact (Bands.Mirror.fits_iff seq).mp ⟨i,⟨h.initial,h.row⟩,h.wallet⟩
  exact fun h ↦ tested h seq

variable {P : Suite} {Ω : Type} {n : Nat}
    (D : Data (User (m z)) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n (m z))

theorem good_iff (pre : xs <+: ((D.derived f).game.run A k w ω).log) :
    Audit.Good (tables m q r) z xs ↔ Enough r (q z) xs := by
  refine forall_congr' fun d ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  exact fits_iff r z (restored D f k ω w A ((latest_pre d xs).trans pre)).serial

theorem of_terminal (ok : Test r (q z) (q z+2) ((D.derived f).game.run A k w ω))
    (pre : xs <+: ((D.derived f).game.run A k w ω).log) :
    Enough r (q z) xs := by
  have rep := Replayed.derived D f A k w ω.1 ω.2
  have last : Replayed ((D.derived f).game.run A k w ω) :=
    ⟨⟨rep.serial,rep.positive,rep.prior,rep.cold⟩,rep.decoded⟩
  obtain ⟨i,yes⟩ := tested ok last.serial
  apply (good_iff r z D f k ω w A pre).mp
  intro d _ le
  have sub := (latest_pre d xs).trans pre
  exact ⟨i,Audit.earlier (restored D f k ω w A sub) last
    (Agreement.stable_log_derived D k ω w A f sub) le yes⟩

theorem of_sparse (lim : Game.QueryBound A (q z+1))
    (clear : LongWindow.Clear (q z) ((D.derived f).game.run A k w ω))
    (small : (users ((D.derived f).game.run A k w ω).log).card ≤ r)
    (pre : xs <+: ((D.derived f).game.run A k w ω).log) :
    Enough r (q z) xs := by
  have log := real_log_derived D k ω w A f
  have seq := Common.Pack.serial_derived D f A k w ω
  exact of_terminal r z D f k ω w A
    (long log.toEntryLog seq (LongWindow.by_budget (lim.length _ _ _ _) le_rfl) small
      (clear.all log.time seq _)) pre

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows.Intervals
