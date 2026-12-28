module

public import Proofs.BeeKEM.PPT.Checkpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Short

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Window Phase.Traffic
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Phase.Learning

variable {M Q : Nat} {t : Transcript (User M)}

theorem length_of_target (log : Timing.EntryLog t.dag t.log) (i : Wide.Slot Q)
    (target : Common.Targets (Common.all M) t.log i) (x : User M) (l : View)
    (leak : Query.compromise x l ∈ t.log) : 4 ≤ t.log.length := by
  obtain ⟨⟨a,c,_,ask⟩,u,up⟩ := target
  rcases log.entered _ (Nat.succ_pos i.val) u up with created | ⟨e,_,v,added⟩
  · have sub : [Query.create u 0, .update u (i.val+1),
        .challenge a c (i.val+1), .compromise x l] ⊆ t.log := by
      simp [List.cons_subset, created, up, ask, leak]
    exact List.Nodup.length_le_of_subset (by simp) sub
  · have sub : [Query.add v u e, .update u (i.val+1),
        .challenge a c (i.val+1), .compromise x l] ⊆ t.log := by
      simp [List.cons_subset, added, up, ask, leak]
    exact List.Nodup.length_le_of_subset (by simp) sub

variable {P : Nat → Suite} {bits m q : Nat → Nat}

theorem pass_of_length (j z k : Nat) {t : Transcript (User (m z))}
    (log : Timing.EntryLog t.dag t.log) (re : Replayed t) (len : t.log.length ≤ 3)
    (hit : Game.Accept k true t) : (checkpointBook m q).Pass j z k t := by
  have direct : Checkpoints.Direct (Checkpoints.every (m z) (q z))
      (Checkpoints.Check.preMark (fun _ ↦ false)) t :=
    ⟨fun _ _ _ ↦ Bool.false_ne_true, fun _ _ _ ↦ rfl⟩
  have reports : Checkpoints.Reports (Checkpoints.every (m z) (q z))
      (Checkpoints.Check.preMark (fun _ ↦ false)) t := by
    intro i target x l leak
    exact False.elim ((Nat.not_succ_le_self 3) ((length_of_target log i target x l leak).trans len))
  have good := (Checkpoints.certified direct reports log.toActual).suitable log hit.1
  exact Book.register re (Checkpoints.Rows.exists_between good direct
    (Checkpoints.Rows.Previous.plain t))

theorem pass_run {h : Nat → Nat} (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (Y : Training.Panel.Players P bits m q) (a j z : Nat)
    (ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) (b : Bool) :
    let t := Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b
    t.log.length ≤ 3 → Game.Accept a true t → (checkpointBook m q).Pass j z a t := by
  intro t len hit
  have log : Timing.EntryLog t.dag t.log := Timing.entries_derived _ _ _ _ _ _
  have re : Replayed t := Replayed.derived _ _ _ _ _ _ _
  exact pass_of_length j z a log re len hit

theorem pass (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z))
    (Y : Training.Panel.Players P bits m q) (a j z k : Nat)
    (ω : Coins (Draw (P z) (m z) (q z) (Varying.height q z)) (Bits (bits z)))
    (b : Bool) (_hk : 1 ≤ k) (eq : a = k)
    (limit : ∀ tags, Game.QueryBound (Y a j z tags) (q z+1)) (small : q z ≤ 2) :
    let t := Joint.run a (protocol S (Varying.positive q) m q z) (f z) (Y a j z) ω b
    Game.Accept k true t → (checkpointBook m q).Pass j z k t := by
  subst a
  intro t hit
  have len : t.log.length ≤ q z+1 := (limit (Derived.tags ω.1)).length _ _ _ _
  exact pass_run (Varying.positive q) S f Y k j z ω b (len.trans (Nat.succ_le_succ small)) hit

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Short
