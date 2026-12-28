module

public import Proofs.BeeKEM.Security.PhaseLearningSteadyDirect
public import Proofs.BeeKEM.Security.PhaseLearningSteadyTeach

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open Wide Wide.Select Wide.Select.Common
open Pack (Feature throughRow)

variable {m q W B : Nat} {i j : Wide.Slot q} {v u : Transcript (User m)}

def Preserves (F : Feature m q W) (v u : Transcript (User m)) : Prop :=
  ∀ i, (least q u).row i = true → F.row v i = F.row u i →
    (∀ b, RosterInitial v.dag v.log i b → RosterInitial u.dag u.log i b) ∧
    ∀ j, RosterRow v.dag v.log i j → RosterRow u.dag u.log i j ∧ F.row v j = F.row u j

namespace Preserves

variable {F : Feature m q W} (test : Replayed v) (train : Replayed u)
include test train

theorem of_prefix (separate : ∀ i, (least q u).row i = true → F.row v i = F.row u i →
    throughRow i v.log = throughRow i u.log) : Preserves F v u := by
  intro i active same
  have eq := separate i active same
  have pair := test.equal_at train eq
  refine ⟨fun _ ↦ pair.initial test.toGround train.toGround,?_⟩
  intro j edge
  refine ⟨pair.row test.toGround train.toGround edge,?_⟩
  have pre : throughRow j v.log = throughRow j u.log := by
    rw [← Journal.take test.serial (Nat.succ_pos _) edge.lt,eq,
      Journal.take train.serial (Nat.succ_pos _) edge.lt]
  rw [Feature.row,Feature.row,pre]

theorem of_word (based : ∀ j xs ys, Journal.key xs = Journal.key ys → F.get j xs = F.get j ys)
    (separate : ∀ i, (least q u).row i = true → F.row v i = F.row u i →
      Journal.word i v = Journal.word i u) : Preserves F v u := by
  intro i active same
  have eq := separate i active same
  constructor
  · intro b
    rw [← Journal.initial_iff test,← Journal.initial_iff train,eq]
    exact id
  intro j edge
  refine ⟨?_,?_⟩
  · rw [← Journal.row_iff train,← eq]
    exact (Journal.row_iff test).mpr edge
  rw [Feature.row,Feature.row,based j _ _ (Journal.earlier test train eq edge.lt)]

end Preserves

namespace Teach.Plan

variable (C : Teach.Plan m q B W) {a : Fin B}

theorem project_initial (v u : Transcript (User m)) (a : Fin B) (b : User m) :
    (C.project v u a).initial b = true ↔
      C.keep u = true ∧ C.group u = a ∧ (least q u).initial b = true := C.report_iff u

theorem project_row (v u : Transcript (User m)) (a : Fin B) (i : Wide.Slot q) :
    (C.project v u a).row i = true ↔ C.keep u = true ∧ C.group u = a ∧
      (least q u).row i = true ∧ C.field.row v i = C.field.row u i := by
  simp only [project,mark,Pack.Feature.row,required,Bool.and_eq_true,beq_iff_eq,
    Sum.inr.injEq,Prod.mk.injEq,true_and,and_assoc]
  rw [eq_comm (a := C.field.get i (throughRow i u.log))]

variable {C}

theorem project_rostered (covers : C.keep u = true → C.group u = a → Preserves C.field v u) :
    (C.project v u a).Rostered v.dag v.log := by
  intro i mark
  obtain ⟨keep,group,on,same⟩ := (C.project_row v u a i).mp mark
  obtain ⟨init,row⟩ := covers keep group i on same
  obtain ⟨leaf,earlier⟩ := closed q u i on
  constructor
  · exact fun b edge ↦ (C.project_initial v u a b).mpr ⟨keep,group,leaf b (init b edge)⟩
  intro j edge
  obtain ⟨past,eq⟩ := row j edge
  exact (C.project_row v u a j).mpr ⟨keep,group,earlier j past,eq⟩

end Teach.Plan

end Proofs.BeeKEM.Security.Live.Phase.Learning
