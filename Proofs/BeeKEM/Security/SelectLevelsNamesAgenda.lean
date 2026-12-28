module

public import Proofs.BeeKEM.Security.SelectLevelsNamesEntry

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Shapes

open History (Catalog Label Decoder Resolves)
open Attention (eligible serves noEdit pending_iff)
open Names (Form FitsEntry untouched mandatory)
open LeafChoice (blocked)

variable {d : Target.Selectors m q} {z k : Nat}

abbrev Agenda (m q : Nat → Nat) := Catalog fun z ↦ Names.Entry (m z) (q z)
abbrev Patterns (q : Nat → Nat) := Catalog fun z ↦ Form (q z)

noncomputable def decode (d : Target.Selectors m q) :
    Decoder (fun z ↦ Names.Entry (m z) (q z)) m q :=
  fun z _ ↦ Names.seed (Varying.positive q z) (d z).2.2.1

noncomputable def plans (d : Target.Selectors m q) (C : Agenda m q) : References m q :=
  (C.translate (decode d)).choose

theorem width (d : Target.Selectors m q) (C : Agenda m q) : (plans d C).width = C.width :=
  (C.translate (decode d)).choose_spec.1

def needs (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦ Screen.Accept k (d z).2.2.1.val t ∧
    ¬ (Profile.entire (m z) (q z)).OutsideWallet t.log k

def admits (d : Target.Selectors m q) (C : Agenda m q) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    needs d z k t → ∃ e ∈ C.items z k, Names.form i t = e.1 ∧
      Disjoint e.2 (blocked k t) ∧
      ((TracePlan.Regular i t ∧ untouched i t ⊆ e.2) ∨
       (TracePlan.CheckedOld (Varying.positive q z) k i t ∧
          mandatory (Varying.positive q z) i t ⊆ e.2))

def regular (d : Target.Selectors m q) (C : Agenda m q) : PublicEvent m :=
  fun z k t ↦ needs d z k t → TracePlan.Regular (d z).2.2.1 t ∧
    ∃ e ∈ C.items z k, FitsEntry k (d z).2.2.1 t e

variable {C : Agenda m q} {t : Transcript (User (m z))}

theorem of_regular (good : regular d C z k t) : admits d C z k t := by
  intro need
  obtain ⟨reg,e,mem,eq,sub,free⟩ := good need
  exact ⟨e,mem,eq,free,.inl ⟨reg,sub⟩⟩

theorem handles (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (need : needs d z k t) (good : admits d C z k t) :
    ∃ j, serves d z k ((plans d C).table z k j) t := by
  obtain ⟨e,mem,eq,free,old⟩ := good need
  obtain ⟨j,get⟩ := (C.translate (decode d)).choose_spec.2 z k e mem
  refine ⟨j,?_⟩
  unfold plans
  rw [get]
  rcases old with ⟨reg,sub⟩|⟨checked,sub⟩
  · exact (Names.regular_seed_iff run need.1 reg eq).mpr ⟨eq,sub,free⟩
  exact (Names.seed_iff run need.1 eq).mpr ⟨checked,sub,free⟩

theorem between (d : Target.Selectors m q) (C : Agenda m q) :
    BetweenEvents q (overdue d) ((plans d C).pending noEdit d) (exceptFor (admits d C)) := by
  intro z k pos le t run
  refine ⟨fun late ↦ (pending_iff _ _ z k pos le t run).mpr (.inl late),
    fun bad ↦ .inr fun good ↦ ?_⟩
  exact bad.2.1 ((Attention.covered_iff (d := d) (C := plans d C) run).mpr (handles run ⟨bad.1,bad.2.2⟩ good))

theorem overdue_sub (d : Target.Selectors m q) (C : Agenda m q) :
    RealSub q (overdue d) (exceptFor (admits d C)) := by
  intro z k pos le t run late
  have lost := (between d C z k pos le t run).1 late
  intro good
  exact lost.2.1 ((Attention.covered_iff (d := d) (C := plans d C) run).mpr (handles run ⟨lost.1,lost.2.2⟩ good))

end Shapes

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
