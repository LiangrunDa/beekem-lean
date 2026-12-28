module

public import Proofs.BeeKEMVariants.D1.Index.ReadyScheduleProgram

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

def beforeQuery (d k : ℕ) (y : Probe.Bits d) :=
  execute (population d k) (preprocess d k ++ write d k y)

theorem beforeQuery_eq (d k : ℕ) (y : Probe.Bits d) :
    beforeQuery d k y =
      station (calendar (population d k)) (rows d k) (reader d k) (choicesOf y) := by
  rw [beforeQuery,preprocess_eq,write_eq]
  rfl

theorem reached (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    Realized (calendar (population d k)) (rows d k) (reader d k) (choicesOf y) (row f b) :=
  realize _ _ _ _ _ (choice_distinct y) (calendar_mono _ (top _))

theorem posted (d k : ℕ) (f : Probe.Row d k) (b : Probe.Bits k) :
    let t := execute (population d k) (preprocess d k)
    let i := row f b
    let j := number (w := 2*d) i
    t.index ((population d k).a i) 3 = some j ∧
      t.hist.event j = .update ((population d k).a i) ∧
      t.hist.dag.past j = room (population d k) i ∪ (labels f b).map (ordinal (2*d)) := by
  have pub := (prepared_row (calendar (population d k)) (rows d k) (row f b)).2
  have idx := pub.index
  rw [third] at idx
  rw [preprocess_eq]
  exact ⟨idx,pub.event,by rw [← rows_at f b]; exact pub.past⟩

theorem loaded (d k : ℕ) (y : Probe.Bits d) :
    Accepted (Ledger.init (population d k).root) (preprocess d k ++ write d k y) ∧
    (beforeQuery d k y).hist.inbox (recipient d k) =
      room (population d k) (reader d k) ∪ (choicesOf y).toFinset.map (ordinal (2*d)) := by
  rw [preprocess_eq,write_eq,beforeQuery_eq]
  exact ⟨late_ok _ _ _ _ (choice_distinct y),late_box _ _ _ _ (choice_distinct y)⟩

theorem plan (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    Ledger.plan (beforeQuery d k y) (ask d k f b) =
      if ∀ j, y (f j) = b j then .receive (recipient d k) (number (w := 2*d) (row f b))
      else .deny := by
  rw [beforeQuery_eq,ask_eq,(reached d k y f b).plan]
  simp only [rows_at,labels_iff,recipient]

theorem valid_iff (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    Accepted (Ledger.init (population d k).root) (requests d k y f b) ↔
      ∀ j, y (f j) = b j := by
  rw [requests_eq,(reached d k y f b).all,rows_at,labels_iff]

theorem same_answer (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    Accepted (Ledger.init (population d k).root) (requests d k y f b) ↔
    Accepted (Ledger.init (population d k).root)
      (build d k ++ privateSteps d k y ++ [lookup d k f b]) :=
  (valid_iff d k y f b).trans (accepts_iff d k y f b).symm

theorem yes (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) :
    Accepted (Ledger.init (population d k).root) (yesScript d k y f) ∧
      Ledger.plan (beforeQuery d k y) (positive d k y f) =
       .receive (recipient d k) (number (w := 2*d) (row f (y ∘ f))) := by
  refine ⟨(valid_iff d k y f (y ∘ f)).mpr (fun _ ↦ rfl),?_⟩
  simp [positive,plan]

end BeeKEMVariants.Dynamic.D1ReadySchedule
