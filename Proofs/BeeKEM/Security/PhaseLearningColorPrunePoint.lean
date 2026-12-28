module

public import Proofs.BeeKEM.Security.PhaseLearningColorPruneFit
public import Proofs.BeeKEM.Security.PhaseLearningColorCostFamily
public import Proofs.BeeKEM.Security.PhaseLearningPrunePlan
public import Proofs.BeeKEM.Security.PhaseCostBatchFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune

open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord value)
open Pack (Feature Labeling Online)
open Pack.Labeling (Palette Site Limits Buckets)
open HeldOut (Trace)
open Joint (limits)

open Joint.Meter.Color (Program Features Quick)
open Cost (Tick)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly)
open Learning.Meter (TraceCode)

variable {m q B W k t p u : Nat} {F : Feature m q W} {P : Palette m q B}
    {pool : Set (Trace m)}

theorem Points.ready (ok : Points F P k pool) (pos : 0 < B) :
    Ready (points F P pos) k t {v | Joint.Eligible k pool v} := by
  intro Y inside
  exact ok.pairs pos (Y := Joint.combine k Y) fun a ↦ Greedy.screened (inside _ _)

namespace Direct

variable (U : Program P) (pos : 0 < B) (D : Feature.Program F)

def code : BatchFit.Meter.Code (points F P pos) where
  field := D
  label j n Y :=
    let V := U.code pos D j
    let ids := Cost.Path.table fun a ↦ V.group (Y a)
    ⟨Vector.ofFn ids.value,ids.steps+4*n+3⟩
  correct j n Y := by simp only [table_value,Teach.Meter.Code.group_value]; rfl

def cost (m q t p u : Nat) :=
  fillBound t (Program.codeCost m q p u) + 4*t + 3 + p

theorem code_within (k t : Nat) (cheap : U.Within u) (short : D.Within p) :
    (code U pos D).Within k t (cost m q t p u) := by
  constructor
  · exact fun s xs l v ↦ (short s xs l v).trans (Nat.le_add_left _ _)
  intro Y len
  apply le_trans _ (Nat.le_add_right _ p)
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add_right _ (4*t)
  apply table_steps
  exact fun i ↦ (U.code_within pos D k cheap short).group (Y i) (len i).1 (len i).2

theorem cost_poly {m q t p u : Nat → Nat}
    (pm : PolyBound m) (pq : PolyBound q) (pt : PolyBound t) (pp : PolyBound p)
    (pu : PolyBound u) : PolyBound (fun z ↦ cost (m z) (q z) (t z) (p z) (u z)) :=
  (((fill_poly pt (Program.code_poly pm pq pp pu)).add
    ((PolyBound.const 4).mul pt)).add (PolyBound.const 3)).add pp

section Family

variable {bits m q N B W p u : Nat → Nat}
    {F : Joint.Fields bits m q N W} {P : Joint.Palettes bits m q N B}

def plans (F : Joint.Fields bits m q N W) (P : Joint.Palettes bits m q N B)
    (pos : ∀ z, 0 < B z) : BatchFit.Plans bits m q N B W :=
  fun z k d ↦ points (F z k d) (P z k d) (pos z)

def codes (pos : ∀ z, 0 < B z) (R : Features F) (V : Joint.Meter.Color.Programs P) :
    BatchFit.Meter.Codes (plans F P pos) :=
  fun z k d ↦ ⟨code (V z k d).value (pos z) (R z k d).value,
    (R z k d).steps+(V z k d).steps+3⟩

theorem fast (pos : ∀ z, 0 < B z) {R : Features F} {V : Joint.Meter.Color.Programs P}
    (pm : PolyBound m) (pq : PolyBound q) (pp : PolyBound p) (pu : PolyBound u)
    (quick : Quick R p) (ready : Joint.Meter.Color.Ready V u) :
    BatchFit.Meter.Fast (codes pos R V) := by
  intro n pn
  refine ⟨_,(((pp.add pu).add (PolyBound.const 3)).add (cost_poly pm pq pn pp pu)),?_⟩
  intro z k hk d
  obtain ⟨loadR,short⟩ := quick z k hk d
  obtain ⟨loadU,cheap⟩ := ready z k hk d
  have f := code_within _ (pos z) _ k (n z) cheap short
  exact ⟨(Nat.add_le_add_right (Nat.add_le_add loadR loadU) 3).trans (Nat.le_add_right _ _),
    fun s xs l h ↦ (f.field s xs l h).trans (Nat.le_add_left _ _),
    fun Y len ↦ (f.label Y len).trans (Nat.le_add_left _ _)⟩

end Family

end Direct

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
