module

public import Proofs.BeeKEM.Security.LiveAdaptiveStrategy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

namespace Path

variable {n h p k i : Nat} {watch : Watch} {s : Decisions U P n h} {t : Transcript U}

section General

variable [DecidableEq U] {a b x y : U} {xs : List U}
    (path : Path a b xs p watch s t)
include path

local notation "us" => a :: b :: xs
local notation "e" => target p xs.length

theorem safe (pos : 0 < k) (enough : ∀ hs, k ≤ (s.rotations hs).val) :
    BeePred t.dag k t.log := by
  obtain ⟨rs, _, ok, edits⟩ := path.reached
  exact edits.safe ((ok.predicate k).mpr ⟨pos, enough rs⟩)

theorem early :
    Query.compromise a (earlyView (p+1)) ∈ t.log ∧
      p+1 ∈ ctou t.dag t.log (earlyView (p+1)) := by
  obtain ⟨_, _, ok, edits⟩ := path.reached
  obtain ⟨_, seen, recent⟩ := ok.early _ (Nat.succ_pos p) le_rfl (by simp [observe])
  exact ⟨edits.exposed.mpr seen, by rw [edits.ctou_eq]; exact recent⟩

theorem late (member : x ∈ us) :
    ∃ v, Query.compromise x v ∈ t.log ∧ ∀ u j, (u,j) ∈ (us).zipIdx e → j ∈ v := by
  obtain ⟨_, _, ok, edits⟩ := path.reached
  obtain ⟨v, leak, all⟩ := ok.compromised member
  exact ⟨v, edits.exposed.mpr leak, all⟩

theorem delivered (fromUser : x ∈ us) (toUser : y ∈ us) (ne : y ≠ x) :
    Query.deliver x (counter a e x) y ∈ t.log := by
  obtain ⟨_, _, ok, edits⟩ := path.reached
  exact edits.delivered.mpr (ok.delivered fromUser toUser ne)

theorem reading (hit : (x,i) ∈ (us).zipIdx e) :
    Query.update x i ∈ t.log ∧ (Query.challenge x (counter a e x) i ∈ t.log ∨
      s.lock x = false ∧ Query.reveal x (counter a e x) ∈ t.log) := by
  obtain ⟨_, _, ok, edits⟩ := path.reached
  obtain ⟨hc, hu⟩ := ok.event hit
  exact ⟨edits.update.mpr hu, edits.reading hc⟩

theorem scored (hit : (x,i) ∈ (us).zipIdx e) (locked : s.lock x = true)
    (pos : 0 < k) (enough : ∀ hs, k ≤ (s.rotations hs).val)
    (yes : ∀ hs, s.guess hs = true) : Screen.Accept k (i-1) t := by
  obtain ⟨rs, result⟩ := path.guessed
  have start := (List.mem_zipIdx hit).1
  have sub : i-1+1 = i := by unfold target at start; omega
  obtain ⟨rot, read⟩ := path.reading hit
  have challenge := read.resolve_right (fun h ↦ Bool.false_ne_true (h.1.symm.trans locked))
  refine ⟨⟨path.safe pos enough, result.trans (yes rs)⟩, ⟨x, counter a e x, ?_⟩, x, ?_⟩
  · rw [sub]; exact challenge
  · rw [sub]; exact rot

end General

open Wide Wide.Select

theorem allows {m q : Nat} {a b x y : User m} {xs : List (User m)}
    {i : Wide.Slot q} {t : Transcript (User m)} {s : Decisions (User m) P n h}
    (path : Path a b xs p watch s t) (role : a = x ∨ a = y)
    (score : Screen.Accept k i.val (Public.visible t)) :
    (options x y xs.length).AllowsGap i t := by
  obtain ⟨_, full, ok, edits⟩ := path.reached
  let prev := {t with log := full}
  obtain ⟨u, ctr, hit⟩ := score.2.1
  have prior : Query.challenge u ctr (i.val+1) ∈ full := edits.original hit
  have which : ∃ u, (u,i.val+1) ∈ (a :: b :: xs).zipIdx (target p xs.length) := by
    obtain ⟨_, eq, _⟩ := ok.shape
    rw [eq] at prior
    exact ⟨u, (entries ok.unique prior).1⟩
  have earlier : Reached P a b xs p _ watch prev.dag prev.log := ok
  apply Changes.allows (t := prev) (w := t) edits rfl
  exact earlier.allows which role

end Path

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive
