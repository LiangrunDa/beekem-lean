module

public import Proofs.BeeKEM.PPT.Checkpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.NoPeer

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Phase.Learning

variable {M Q : Nat} {t : Transcript (User M)} {D : Suite} {v : BeeKEM.Sample (User M) D}

theorem within (aligned : Roster.Aligned v t.dag t.log) {op : Nat} (seen : op ∈ v.seen)
    (empty : ∀ e ∈ t.dag.past op, ∀ a x, Query.add a x e ∉ t.log) :
    Proximity.Within v.net (v.net.dag.past op) {v.net.creator} := by
  refine ⟨Finset.mem_singleton.mpr rfl, ?_⟩
  intro e he x add
  have old := v.closed op seen he
  have past : e ∈ t.dag.past op := by rwa [← aligned.graph]
  rw [(v.honest e old).2] at add
  cases act : v.ops e with
  | add a u p =>
    have logged := Roster.add_log.mp ((aligned.records e (aligned.positive e old)
      (.add a u)).mpr ⟨old, by rw [act]; rfl⟩)
    exact (empty e past a u logged).elim
  | remove | update =>
    rw [act] at add
    contradiction

theorem of_log (aligned : Roster.Aligned v t.dag t.log) (i : Wide.Slot Q)
    (empty : ∀ e ∈ t.dag.past (i.val+1), ∀ a x, Query.add a x e ∉ t.log) :
    (∀ x, ¬ RosterInitial t.dag t.log i x) ∧
      (∀ j : Wide.Slot Q, ¬ RosterRow t.dag t.log i j) := by
  have absent (a x : User M) (up : Query.update a (i.val+1) ∈ t.log) (other : x ≠ a) :
      Roster.source t.dag t.log (i.val+1) x = none := by
    obtain ⟨seen,τ,act⟩ := update_of_log aligned (Nat.succ_pos _) up
    have alone := within aligned seen empty
    have author := (v.honest _ seen).1
    rw [act, Action.Enabled] at author
    have sub := v.closed _ seen
    have ha := Finset.mem_singleton.mp (alone.member v.honest sub author)
    apply (aligned.source_none seen).mpr
    intro live
    exact other ((Finset.mem_singleton.mp (alone.member v.honest sub live)).trans ha.symm)
  constructor
  · rintro x ⟨⟨a,up,other,_⟩,source⟩
    rw [absent a x up other] at source
    contradiction
  · rintro j ⟨a,x,up,other,_,_,_,source⟩
    rw [absent a x up other] at source
    contradiction

theorem zero_of_four (i : Wide.Slot Q) (target : Common.Targets (Common.all M) t.log i)
    {u : User M} (created : Query.create u 0 ∈ t.log) (len : t.log.length ≤ 4)
    (leak : ∃ x l, Query.compromise x l ∈ t.log) : addCount t.log = 0 := by
  obtain ⟨⟨a,c,_,ask⟩,y,up⟩ := target
  obtain ⟨x,l,snap⟩ := leak
  apply List.countP_eq_zero.mpr
  intro r hr add
  cases r with
  | add b d e =>
    have sub : [Query.create u 0, .add b d e, .update y (i.val+1),
        .challenge a c (i.val+1), .compromise x l] ⊆ t.log := by
      simp [List.cons_subset, created, hr, up, ask, snap]
    have bound : 5 ≤ t.log.length := List.Nodup.length_le_of_subset (by simp) sub
    exact Nat.not_succ_le_self 4 (bound.trans len)
  | _ => contradiction

variable {P : Nat → Suite} {bits m q h : Nat → Nat}
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (Y : Training.Panel.Players P bits m q) (a j z : Nat)
    (ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) (b : Bool)
    (i : Wide.Slot (q z))

local notation "tr" => Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b

theorem of_past
    (empty : ∀ e ∈ (tr).dag.past (i.val+1), ∀ u x, Query.add u x e ∉ (tr).log) :
    (∀ x, ¬ RosterInitial (tr).dag (tr).log i x) ∧
      (∀ l : Wide.Slot (q z), ¬ RosterRow (tr).dag (tr).log i l) :=
  of_log (t := tr) (Roster.aligned_derived (protocol S hh m q z) a ω (fun _ ↦ b)
    (Y a j z (Derived.tags ω.1)) (f z)) i empty

theorem of_no_add (_target : Common.Targets (Common.all (m z)) (tr).log i)
    (zero : addCount (tr).log = 0) :
    (∀ x, ¬ RosterInitial (tr).dag (tr).log i x) ∧
      (∀ l : Wide.Slot (q z), ¬ RosterRow (tr).dag (tr).log i l) :=
  of_past hh S f Y a j z ω b i fun _ _ _ _ added ↦ List.countP_eq_zero.mp zero _ added rfl

theorem of_four (target : Common.Targets (Common.all (m z)) (tr).log i)
    (len : (tr).log.length ≤ 4) (leak : ∃ x l, Query.compromise x l ∈ (tr).log) :
    (∀ x, ¬ RosterInitial (tr).dag (tr).log i x) ∧
      (∀ l : Wide.Slot (q z), ¬ RosterRow (tr).dag (tr).log i l) := by
  have aligned := Roster.aligned_derived (protocol S hh m q z) a ω (fun _ ↦ b)
    (Y a j z (Derived.tags ω.1)) (f z)
  have present := Ground.present aligned (Nat.succ_pos _) target.2
  have created := Data.derived_creator (protocol S hh m q z) a ω (fun _ ↦ b)
    (Y a j z (Derived.tags ω.1)) (f z) ⟨_,present⟩
  exact of_no_add hh S f Y a j z ω b i target (zero_of_four (t := tr) i target created len leak)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.NoPeer
