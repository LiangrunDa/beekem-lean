module

public import Proofs.BeeKEM.Security.GeneralSelectRequiredMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.PastLog

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {m q : Nat}

variable {s t : Transcript (User m)} {i j l : Slot q} {a b : User m} {p : Nat}

structure Same (s t : Transcript (User m)) (i : Slot q) : Prop where
  created : ∀ b, Query.create b 0 ∈ s.log ↔ Query.create b 0 ∈ t.log
  past : ∀ e ∈ s.dag.atEvent (i.val+1), s.dag.past e = t.dag.past e
  sent : ∀ e ∈ s.dag.atEvent (i.val+1), ∀ u, Query.update u e ∈ s.log ↔ Query.update u e ∈ t.log
  joined : ∀ e ∈ s.dag.atEvent (i.val+1), ∀ u,
    (∃ x, Query.add x u e ∈ s.log) ↔ (∃ x, Query.add x u e ∈ t.log)

theorem refl (s : Transcript (User m)) (i : Slot q) : Same s s i :=
  ⟨fun _ ↦ Iff.rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl⟩

namespace Same

variable (h : Same s t i)

include h

theorem start : s.dag.past (i.val+1) = t.dag.past (i.val+1) :=
  h.past _ (Finset.mem_insert_self ..)

theorem event : s.dag.atEvent (i.val+1) = t.dag.atEvent (i.val+1) := by
  simp only [DAG.atEvent, h.start]

theorem symm : Same t s i := by
  have back : t.dag.atEvent (i.val+1) ⊆ s.dag.atEvent (i.val+1) := h.event.symm.subset
  exact ⟨fun u ↦ (h.created u).symm, fun _ e ↦ (h.past _ (back e)).symm,
    fun _ e u ↦ (h.sent _ (back e) u).symm, fun _ e u ↦ (h.joined _ (back e) u).symm⟩

theorem trans {u : Transcript (User m)} (h' : Same t u i) : Same s u i := by
  have along := h.event.subset
  exact ⟨fun b ↦ (h.created b).trans (h'.created b),
    fun _ e ↦ (h.past _ e).trans (h'.past _ (along e)),
    fun _ e b ↦ (h.sent _ e b).trans (h'.sent _ (along e) b),
    fun _ e b ↦ (h.joined _ e b).trans (h'.joined _ (along e) b)⟩

theorem narrow (mem : j.val+1 ∈ s.dag.atEvent (i.val+1)) : Same s t j := by
  have inside := s.dag.event_subset (s.dag.event_closed _) mem
  exact ⟨h.created, fun _ e ↦ h.past _ (inside e), fun _ e ↦ h.sent _ (inside e),
    fun _ e ↦ h.joined _ (inside e)⟩

theorem entered (inS : Entered s.log (s.dag.past (i.val+1)) b) :
    Entered t.log (t.dag.past (i.val+1)) b := by
  rw [← h.start]
  rcases inS with first | ⟨e, mem, add⟩
  · exact .inl ((h.created b).mp first)
  · exact .inr ⟨e, mem, (h.joined e (Finset.mem_insert_of_mem mem) b).mp add⟩

theorem renewed (inS : Renewed s.log (s.dag.past (i.val+1)) b) :
    Renewed t.log (t.dag.past (i.val+1)) b := by
  rw [← h.start]
  obtain ⟨e, mem, pos, rot, older⟩ := inS
  refine ⟨e, mem, pos, (h.sent e (Finset.mem_insert_of_mem mem) b).mp rot, ?_⟩
  intro j hj u add
  obtain ⟨v,hv⟩ := (h.joined j (Finset.mem_insert_of_mem hj) b).mpr ⟨u,add⟩
  exact older j hj v hv

theorem latest (inS : Archive.LastRotation s.dag s.log (i.val+1) b p) :
    Archive.LastRotation t.dag t.log (i.val+1) b p := by
  unfold Archive.LastRotation
  rw [← h.event]
  exact ⟨inS.1, fun j hj rot ↦ inS.2 j hj ((h.sent j hj b).mpr rot)⟩

theorem initial (req : RequiresInitial s.dag s.log i b) : RequiresInitial t.dag t.log i b := by
  obtain ⟨a, up, ne, joined, old⟩ := req
  exact ⟨a, (h.sent _ (Finset.mem_insert_self ..) a).mp up, ne, h.entered joined,
    fun r ↦ old (h.symm.renewed r)⟩

theorem row (req : RequiresRow s.dag s.log i j) : RequiresRow t.dag t.log i j := by
  obtain ⟨a,b,up,ne,earlier,rot,last⟩ := req
  exact ⟨a,b,(h.sent _ (Finset.mem_insert_self ..) a).mp up,ne,h.start ▸ earlier,
    (h.sent _ (Finset.mem_insert_of_mem earlier) b).mp rot,h.latest last⟩

theorem depends (path : Depends s.dag s.log i j) : Depends t.dag t.log i j := by
  induction path with
  | refl => exact .refl
  | tail previous step ih => exact ih.tail ((h.narrow (Depends.in_view previous)).row step)

theorem leaf (use : NeedsInitial s.dag s.log i b) : NeedsInitial t.dag t.log i b := by
  obtain ⟨j,path,need⟩ := use
  exact ⟨j,h.depends path,(h.narrow path.in_view).initial need⟩

theorem mask : least s.dag s.log i = least t.dag t.log i := by
  have init : (least s.dag s.log i).initial = (least t.dag t.log i).initial := by
    funext u
    apply Bool.eq_iff_iff.mpr
    rw [least_initial, least_initial]
    exact ⟨h.leaf, h.symm.leaf⟩
  have rows : (least s.dag s.log i).row = (least t.dag t.log i).row := by
    funext r
    apply Bool.eq_iff_iff.mpr
    rw [least_row, least_row]
    exact ⟨h.depends, h.symm.depends⟩
  exact congrArg₂ Mask.mk init rows

end Same

end Proofs.BeeKEM.Security.Live.Wide.Select.PastLog
