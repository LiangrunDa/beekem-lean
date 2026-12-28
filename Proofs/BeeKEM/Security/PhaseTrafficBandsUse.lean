module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsSpacing
public import Proofs.BeeKEM.Security.PhaseTrafficPlayer
public import Proofs.BeeKEM.Security.CommonPackCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

open Common (ValidMask)
open Learning (Replayed)

def Concise (r q k : Nat) (t : Transcript (User m)) : Prop :=
  Enough r k t.log (Common.least q (Common.all m) t)

def Served (r q k : Nat) (t : Transcript (User m)) : Prop :=
  ∃ a, ValidMask (Common.all m) k t (((table m q r).planWith throughRow).selected a t)

theorem Concise.of_grouped (log : EntryLog t.dag t.log) (h : Grouped r q k t.log) :
    Concise r q k t := h.enough log _

theorem Concise.of_count (log : EntryLog t.dag t.log)
    (h : (Scan.leaks t.log).length ≤ r) : Concise r q k t := of_grouped log (.of_count _ _ h)

theorem Concise.of_card (log : EntryLog t.dag t.log)
    (h : (Scan.leaks t.log).toFinset.card ≤ r) : Concise r q k t := of_grouped log (.of_card _ _ h)

theorem Concise.of_gap (log : RealLog t.dag t.log) (h : Spaced r k t.log) :
    Concise r q k t := h.enough log _

theorem Concise.served_iff (h : Concise r q k t) (actual : Replayed t) :
    Served r q k t ↔ Common.clear q (Common.all m) k t = true := by
  constructor
  · rintro ⟨a,valid⟩
    exact Common.clear_iff.mpr ⟨_,valid⟩
  · exact Enough.valid h actual

theorem Concise.of_schedule (h : Concise r q k t) (actual : Replayed t)
    (log : EntryLog t.dag t.log) (safe : BeePred t.dag k t.log) (ok : Scheduled t.dag t.log) :
    Served r q k t :=
  (h.served_iff actual).mpr (ok.common log safe _ _)

def DutiesAt (q k : Nat) (t : Transcript (User m)) : Prop :=
  ∀ i : Wide.Slot q, Screen.Accept k i.val t → Duties t.dag t.log k i

theorem coverage_iff (actual : Replayed t) (log : RealLog t.dag t.log)
    (pos : 0 < k) (compact : Game.Accept k true t → Concise r q k t) :
    (Game.Accept k true t → Served r q k t) ↔ DutiesAt q k t := by
  rw [DutiesAt,← Lottery.clear_iff_duties log pos,Common.lottery_clear_iff]
  exact forall_congr' fun accepted ↦ (compact accepted).served_iff actual

def Accounted (r q k : Nat) (t : Transcript (User m)) : Prop :=
  Concise r q k t ∧ DutiesAt q k t

theorem Accounted.scheduled (h : Concise r q k t) (log : RealLog t.dag t.log)
    (pos : 0 < k) (calendar : Scheduled t.dag t.log) : Accounted r q k t := by
  refine ⟨h,fun i accepted ↦ ?_⟩
  have point : Checkpoint t.log (i.val+1) := ⟨accepted.2.1,Nat.succ_pos _,accepted.2.2⟩
  exact (calendar _ point).duties log accepted.1.1 pos point

theorem Accounted.cover (h : Accounted r q k t) (actual : Replayed t)
    (log : RealLog t.dag t.log) (pos : 0 < k) (accepted : Game.Accept k true t) :
    Served r q k t := (coverage_iff actual log pos (fun _ ↦ h.1)).mpr h.2 accepted

variable {P : Suite} {n : Nat} {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (A : Wide.Player P n m) (k : Nat) (w : Nat → Bool)
    (ω : SingleChallenge.Coins Ω (IdealSecret.Bits n))

theorem derived_iff (pos : 0 < k) :
    let t := Public.visible ((D.derived f).game.run A k w ω)
    (Game.Accept k true t → Concise r q k t) →
      ((Game.Accept k true t → Served r q k t) ↔ DutiesAt q k t) :=
  coverage_iff (.derived D f A k w ω.1 ω.2) (real_log_derived D k ω w A f) pos

theorem derived (pos : 0 < k) :
    let t := Public.visible ((D.derived f).game.run A k w ω)
    Accounted r q k t → Game.Accept k true t → Served r q k t :=
  fun h ↦ h.cover (.derived D f A k w ω.1 ω.2) (real_log_derived D k ω w A f) pos

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
