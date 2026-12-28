module

public import Proofs.BeeKEMVariants.D1.Index.ReadyScheduleEnter

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared TransportReview

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}
    {qs ps : List (Request U)} {p : Population U w r}

theorem root_join (o : U) :
    ∃ g, Steps o (History.empty o) g 1 [.update o] ∧ g.count o o = 2 ∧ Main g o ∧ ∀ z, z ≠ o → Fresh g z := by
  let h := History.empty o
  have base : Front h ∅ ∅ := by
    refine ⟨⟨⟨Finset.empty_subset _,by simp [DAG.Closed],by simp,by simp⟩,?_⟩,?_,?_⟩
    · intro x hit
      obtain ⟨_,mem,_⟩ := after_drops (Roster.mem_members.mpr hit)
      contradiction
    · intro i hi; contradiction
    intro L sub _
    have eq : L = ∅ := Finset.subset_empty.mp sub
    rw [eq]
    have no : Roster.members h ∅ = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨_,mem,_⟩ := after_drops hx
      contradiction
    simp [no]
  have new (x : U) : Fresh h x := ⟨rfl,fun _ bad ↦ by contradiction⟩
  have add : Publish o h (.update o) (.join o) :=
    Policy.join_iff.mpr ⟨(new o).absent (h.sub o),.inl ⟨rfl,rfl⟩⟩
  refine ⟨h.publish (.join o),.publish add,?_,?_,fun z ne ↦ (new z).publish ne (by nofun)⟩
  · rw [History.count_publish]
    simp [h,Event.author,History.count_eq,History.base,
      History.length_sent,History.authored,History.authoredOf,History.empty]
  have front := base.join (x := o) rfl (new o).clean (by simp)
  rw [Main,show (h.publish (.join o)).inbox o = insert h.rank ∅ from h.publish_inbox (.join o)]
  exact front

theorem leave (front : Front g (g.inbox o) R) (inside : o ∈ R) (mem : x ∈ R) (ne : o ≠ x) :
    ∃ h, Steps o g h 1 [.remove o x] ∧ h.count o o = g.count o o + 1 ∧ Pure g (g.inbox o) h (h.inbox o) ∧
      Front h (h.inbox o) (R.erase x) ∧
      (∀ z, z ≠ o → h.inbox z = g.inbox z) ∧
      (∀ z, z ≠ o → z ≠ x → Still g h z) := by
  have ok : Publish o g (.remove o x) (.remove o x) :=
    Policy.remove_iff.mpr ⟨front.inside _ inside,.inl (front.inside _ mem),ne,rfl⟩
  have box : (g.publish (.remove o x)).inbox o = insert g.rank (g.inbox o) :=
    g.publish_inbox (.remove o x)
  refine ⟨_,.publish ok,g.count_publish_author o (.remove o x),?_,?_,fun z zo ↦ g.publish_other _ zo,?_⟩
  · rw [box]; exact Pure.publish ..
  · rw [box]; exact front.remove rfl x
  intro z zo zx
  apply Still.publish _ _ _ zo
  simpa [Boundary.target,eq_comm] using zx

end BeeKEMVariants.Dynamic.D1ReadySchedule
