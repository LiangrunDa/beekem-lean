module

public import Proofs.BeeKEM.Security.PhaseWindowCheck
public import Proofs.BeeKEM.Security.GeneralRecoverySelective
public import Proofs.BeeKEM.Security.GeneralRecoveryObserved
public import Proofs.BeeKEM.Security.GeneralRecoverySuffix
public import Proofs.BeeKEM.Security.PhaseCapture

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open Wide Wide.Select
variable {m q k L M lo hi : Nat} {t : Transcript (User m)} {R : Mask m q}
  {use : Common.Access m}
open Timing
variable {i j : Wide.Slot q} {x : User m} {s : View}

theorem actual_of_weakens {U : Type} {qs ys : List (Query U)} {g : DAG}
    (edit : List.Forall₂ Weakens qs ys) (real : Actual g qs) : Actual g ys := by
  have step := changes edit
  refine ⟨fun e pos a b ha hb ↦ real.unique e pos a b (step.update.mp ha) (step.update.mp hb),
    ?_,fun x s leak ↦ real.positive x s (step.exposed.mp leak),
    fun x s leak ↦ real.closed x s (step.exposed.mp leak), ?_⟩
  · rintro e pos ⟨a,h⟩
    exact real.past e pos ⟨a,step.update.mp h⟩
  · intro x s leak j seen up d mem other
    exact real.order x s (step.exposed.mp leak) j seen (step.update.mp up) d mem
      (step.update.mp other)

theorem project_usable (J : Common.Design m q k L M) {read : User m → Nat → Prop}
    (sound : Common.Sound J read) (r : Fin L) (real : Actual t.dag t.log)
    (yes : (Common.cell (project lo hi J) r).Accept t) : usable k t (J.mask r) := by
  have same := window_weakens lo hi t.log
  obtain ⟨roster,wallet⟩ := sound.enough r (clip lo hi t) (actual_of_weakens same real)
    ((project_cell ..).mp yes).2
  exact ⟨(rostered_iff same _ _).mpr roster,(outsideWallet_iff same _ _).mpr wallet⟩

theorem project_includes (J : Common.Design m q k L M) {read : User m → Nat → Prop}
    (sound : Common.Sound J read) (r : Fin L) (yes : (Common.cell (project lo hi J) r).Accept t)
    (a : User m) (c : Nat) (watch : read a c) (hit : InWindow lo hi t.log a c (i.val+1))
    (up : Query.update a (i.val+1) ∈ t.log) : (J.mask r).row i = true :=
  sound.includes r (clip lo hi t) ((project_cell ..).mp yes).2 i a c watch
    ((window_hit ..).mpr hit) ((changes (window_weakens lo hi t.log)).update.mpr up)

def Explicit (t : Transcript (User m)) (R : Mask m q) : Prop :=
  R.Rostered t.dag t.log ∧ (BySuffix R t.dag t.log ∨ Observed R t.dag t.log)

theorem Explicit.usable (proof : Explicit t R) (log : EntryLog t.dag t.log)
    (safe : BeePred t.dag k t.log) : usable k t R :=
  ⟨proof.1, (proof.2.elim (fun later ↦ later.uniform log.toActual)
    (fun seen ↦ seen.uniform log)) k safe⟩

theorem cover_of_explicit (proof : Explicit t R) (log : EntryLog t.dag t.log)
    (safe : BeePred t.dag k t.log) (marked : ∀ i, target lo hi use t.log i → R.row i = true) :
    cover lo hi use k t R := ⟨marked,proof.usable log safe⟩

variable (C : Common.Menu m q L)

theorem check_of_explicit (log : EntryLog t.dag t.log) (safe : BeePred t.dag k t.log)
    (base : ∃ r, usable k t (C.mask r))
    (each : ∀ i, Common.Targets use t.log i →
      ∃ r, (C.mask r).row i = true ∧ Explicit t (C.mask r)) : check C use k t = true := by
  rw [check,Bool.and_eq_true,available_iff,checkRows_iff]
  refine ⟨base,?_⟩
  intro i hit
  obtain ⟨r,yes,proof⟩ := each i hit
  exact ⟨r,yes,proof.usable log safe⟩

theorem check_of_local (log : EntryLog t.dag t.log) (safe : BeePred t.dag k t.log)
    (base : ∃ r, usable k t (C.mask r))
    (each : ∀ i : Wide.Slot q, Common.Targets use t.log i →
      (∃ r, C.mask r = rosterLeast t.dag t.log i) ∧
      (Delivery t.dag t.log i ∨ Selective t.dag t.log i ∨ ReceivedLater t.dag t.log i)) :
    check C use k t = true := by
  rw [check,Bool.and_eq_true,available_iff,checkRows_iff]
  refine ⟨base,?_⟩
  intro i hit
  obtain ⟨⟨r,eq⟩,rule⟩ := each i hit
  obtain ⟨b,c,_,ask⟩ := hit.1
  have point : Checkpoint t.log (i.val+1) := ⟨⟨b,c,ask⟩,Nat.succ_pos _,hit.2⟩
  refine ⟨r,?_⟩
  rw [eq]
  refine ⟨rosterLeast_active ..,rosterLeast_rostered _ _ _,?_⟩
  rcases rule with relay | next | later
  · exact Scan.outsideWallet_iff.mp (relay.clear log safe point)
  · exact Scan.outsideWallet_iff.mp (next.clear log safe point)
  · exact (later.observed log.toActual).uniform log k safe

theorem Captures.chosen {y : Transcript (User m)} (h : Captures lo hi 0 k [] t y)
    (short : hi-lo ≤ 1) (pass : check C use k t = true) :
    (C.design k use).ok y = true :=
  design_of_check C use k t pass short h.1 h.2.1

theorem Captures.valid {y : Transcript (User m)} (h : Captures lo hi 0 k [] t y) :
    Common.ValidMask use k y R ↔ cover lo hi use k t R := by
  rw [cover_iff, Common.ValidMask, Common.ValidMask, h.1, h.2.1]
  rfl

end Proofs.BeeKEM.Security.Live.Phase
