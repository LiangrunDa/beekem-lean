module

public import Proofs.BeeKEM.Security.SelectLevelsNamesPlan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {f g : Equiv.Perm (User m)} {t r s : Transcript (User m)}
    {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

inductive Change (U : Type) where
  | add (x : U)
  | remove (x : U)
  | update (x : U)

def effect {U : Type} : Roster.Event U → Change U
  | .add _ b => .add b
  | .remove _ b => .remove b
  | .update b => .update b

def rename {U V : Type} (e : U → V) : Change U → Change V
  | .add b => .add (e b)
  | .remove b => .remove (e b)
  | .update b => .update (e b)

def step (t : Transcript (User m)) (j : Nat) := (Roster.eventAt t.log j).map effect

structure Same (f : Equiv.Perm (User m)) (c : Nat) (t r : Transcript (User m)) : Prop where
  founder : f (HeaderLog.founder t.dag t.log) = HeaderLog.founder r.dag r.log
  graph : Cone.SamePast t.dag r.dag (t.dag.atEvent c)
  action : ∀ j ∈ t.dag.atEvent c, (step t j).map (rename f) = step r j

theorem Same.view (eq : Same f c t r) : t.dag.atEvent c = r.dag.atEvent c := by
  rw [DAG.atEvent,DAG.atEvent,eq.graph _ (mem_insert_self ..)]

theorem Same.refl (c : Nat) (t : Transcript (User m)) : Same (Equiv.refl _) c t t := by
  refine ⟨rfl,fun _ _ ↦ rfl,fun j _ ↦ ?_⟩
  match step t j with
  | none | some (.add _) | some (.remove _) | some (.update _) => rfl

theorem Same.symm (eq : Same f c t r) : Same f.symm c r t := by
  refine ⟨f.symm_apply_eq.mpr eq.founder.symm,?_,?_⟩
  · intro j mem
    exact (eq.graph j (eq.view.symm ▸ mem)).symm
  intro j mem
  rw [← eq.action _ (eq.view.symm ▸ mem)]
  match step t j with
  | none => rfl
  | some (.add _) | some (.remove _) | some (.update _) => simp [rename]

theorem Same.trans (eq : Same f c t r) (eq' : Same g c r s) :
    Same (f.trans g) c t s := by
  refine ⟨(congrArg g eq.founder).trans eq'.founder,?_,?_⟩
  · exact fun j mem ↦ (eq.graph _ mem).trans (eq'.graph j (eq.view ▸ mem))
  intro j mem
  rw [← eq'.action _ (eq.view ▸ mem),← eq.action _ mem]
  match step t j with
  | none | some (.add _) | some (.remove _) | some (.update _) => rfl

def alike (c : Nat) (t r : Transcript (User m)) : Prop := ∃ f, Same f c t r

theorem equivalent (c : Nat) : Equivalence (alike (m := m) c) :=
  ⟨fun _ ↦ ⟨_,Same.refl ..⟩,fun ⟨_,e⟩ ↦ ⟨_,e.symm⟩,
    fun ⟨_,e⟩ ⟨_,d⟩ ↦ ⟨_,e.trans d⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
