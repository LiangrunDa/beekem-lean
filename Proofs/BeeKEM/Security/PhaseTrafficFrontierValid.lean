module

public import Proofs.BeeKEM.Security.PhaseTrafficFrontierTable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Frontier

open Wide.Select.Common.Pack

variable {r h : Nat}

variable {idx : Fin (groups m q r)} {use : Common.Access m}

theorem Suitable.hit (ok : Suitable t (decode idx)) (replay : Learning.Replayed t)
    (hit : Common.Targets use t.log i) : (Frontier.select idx t).row i = true := by
  have event : i.val+1 ∈ targets q t := target_iff.mpr
    ⟨Common.Targets.checkpoint hit,i.isLt⟩
  apply (selected replay).mpr
  exact ⟨(below event).trans_eq ok.top.symm,
    fun _ mem _ u up ↦ ok.retain u _ up (region_iff.mpr ⟨_,event,mem⟩)⟩

theorem Suitable.wallet (ok : Suitable t (decode idx))
    (replay : Learning.Replayed t) (log : EntryLog t.dag t.log)
    (ready : Ready q t) (safe : BeePred t.dag k t.log) : (Frontier.select idx t).OutsideWallet t.log k := by
  intro u v leak
  constructor
  · intro active
    have pos := (initial.mp active).trans_eq ok.top
    exact (ready.first pos _ _ leak).bound log safe leak
  intro l marked mem rot
  have passed := (selected replay).mp marked
  have accounted := ok.safe _ _ leak _ mem rot passed.1
    (passed.2 _ (Finset.mem_insert_self ..) (Nat.succ_pos _) u rot)
  exact accounted.bound log safe leak mem rot

theorem Suitable.valid (ok : Suitable t (decode idx)) (replay : Learning.Replayed t)
    (log : EntryLog t.dag t.log) (ready : Ready q t) (safe : BeePred t.dag k t.log)
    (use : Common.Access m) : Common.ValidMask use k t (Frontier.select idx t) :=
  ⟨fun _ ↦ ok.hit replay,rostered idx replay,ok.wallet replay log ready safe⟩

theorem Few.cover (few : Few r q t) (replay : Learning.Replayed t) (log : EntryLog t.dag t.log)
    (ready : Ready q t) :
    ∃ idx : Fin (groups m q r), ∀ k, BeePred t.dag k t.log →
      ∀ use, Common.ValidMask use k t (Frontier.select idx t) := by
  obtain ⟨label,good⟩ := few.select log ready
  exact ⟨label,fun _ ↦ good.valid replay log ready⟩

open SingleChallenge IdealSecret
variable {P : Suite} {n : Nat} {Ω : Type} (D : Data (User m) Ω P n)
    (f : Transform Ω n) (A : Wide.Player P n m) (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n))

theorem derived (q r : Nat) :
    let t := Public.visible ((D.derived f).game.run A k w ω)
    Few r q t → Ready q t →
      ∃ idx : Fin (groups m q r), ∀ k, BeePred t.dag k t.log →
        ∀ use, Common.ValidMask use k t (Frontier.select idx t) := by
  intro v few h
  exact few.cover (.derived D f A k w ω.1 ω.2) (real_log_derived D k ω w A f).toEntryLog h

theorem original (q r : Nat) :
    let t := Public.visible (D.controller.source.game.run A k w ω)
    Few r q t → Ready q t →
      ∃ idx : Fin (groups m q r), ∀ k, BeePred t.dag k t.log →
        ∀ use, Common.ValidMask use k t (Frontier.select idx t) := by
  rw [← D.original_run]
  exact derived D _ A k w ω q r

theorem allowed (ok : Allowed A) (q r : Nat) :
    let t := Public.visible ((D.derived f).game.run A k w ω)
    Few r q t → BeePred t.dag k t.log →
      ∃ idx : Fin (groups m q r), ∀ use, Common.ValidMask use k t (Frontier.select idx t) := by
  intro v few safe
  obtain ⟨label,cover⟩ := derived D f A k w ω q r few (ready_derived D f k w ω ok q)
  exact ⟨label,cover k safe⟩

theorem fixed (ok : Allowed A) (q : Nat) :
    let t := Public.visible ((D.derived f).game.run A k w ω)
    BeePred t.dag k t.log →
      ∃ idx : Fin (groups m q (m+1)), ∀ use, Common.ValidMask use k t (Frontier.select idx t) :=
  allowed D f A k w ω ok q (m+1) (Few.all _ _)

end Frontier
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
