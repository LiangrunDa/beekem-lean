module

public import Proofs.BeeKEM.Security.PhaseLearningColorCostBucket
public import Proofs.BeeKEM.Security.PhaseCostTeachFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter.Color

open Wide Wide.Select Wide.Select.Common
open Pack (Feature)
open Neighborhood (Coord)
open Cost (Tick)
open Teach.Meter (Code Codes Fast)

variable {bits m q N B W p u : Nat → Nat} {F : Fields bits m q N W}
    {D : Palettes bits m q N B}

theorem code_mono {m q B W p u : Nat} {C : Teach.Plan m q B W} {U : Code C}
    (ok : U.Within p) (h : p ≤ u) : U.Within u :=
  ⟨fun j xs l b ↦ (ok.field j xs l b).trans h,fun v l b ↦ (ok.keep v l b).trans h,
    fun v l b ↦ (ok.group v l b).trans h⟩

abbrev Features (F : Fields bits m q N W) :=
  ∀ z k d, Tick (Feature.Program (F z k d))

abbrev Programs (D : Palettes bits m q N B) :=
  ∀ z k d, Tick (Program (D z k d))

def Quick (R : Features F) (p : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ d, (R z k d).steps ≤ p z ∧ (R z k d).value.Within (p z)

def Ready (U : Programs D) (u : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ d, (U z k d).steps ≤ u z ∧ (U z k d).value.Within (u z)

def codes (pos : ∀ z, 0 < B z) (R : Features F) (U : Programs D) :
    Codes (classified D pos F) :=
  fun z k d ↦
    let r := R z k d
    let x := U z k d
    ⟨x.value.code (pos z) r.value k,r.steps+x.steps+3⟩

theorem codes_fast (pos : ∀ z, 0 < B z) {R : Features F} {U : Programs D}
    (pm : PolyBound m) (pq : PolyBound q) (pp : PolyBound p) (pu : PolyBound u)
    (quick : Quick R p) (ready : Ready U u) : Fast (codes pos R U) := by
  refine ⟨_,(((pp.add pu).add (PolyBound.const 3)).add (Program.code_poly pm pq pp pu)),?_⟩
  intro z k hk d
  obtain ⟨loadR,short⟩ := quick z k hk d
  obtain ⟨loadU,cheap⟩ := ready z k hk d
  exact ⟨(Nat.add_le_add_right (Nat.add_le_add loadR loadU) 3).trans (Nat.le_add_right _ _),
    code_mono (Program.code_within _ (pos z) _ k cheap short) (Nat.le_add_left _ _)⟩

abbrev Watch (bits m q N d : Nat → Nat) :=
  ∀ z, Nat → Seeds bits q N z → Tick (Vector (Coord (m z) (q z)) (d z))

def survey (X : Watch bits m q N B) : Surveys bits m q N B :=
  fun z k d i ↦ (X z k d).value[i.val]

def direct (X : Watch bits m q N B) (R : Features F) : Codes (watched (survey X) F) :=
  fun z k d ↦
    let r := R z k d
    let x := X z k d
    ⟨signalCode x.value r.value,r.steps+x.steps+3⟩

theorem direct_fast {R : Features F} {X : Watch bits m q N B}
    (pm : PolyBound m) (pq : PolyBound q) (pb : PolyBound B)
    (pp : PolyBound p) (pu : PolyBound u) (quick : Quick R p)
    (fast : ∀ z k, 1 ≤ k → ∀ d, (X z k d).steps ≤ u z) :
    Fast (direct X R) := by
  refine ⟨_,(((pp.add pu).add (PolyBound.const 3)).add
    (((group_poly pm pq pb).add pp).add (PolyBound.const 1))),?_⟩
  intro z k hk d
  obtain ⟨loadR,short⟩ := quick z k hk d
  exact ⟨(Nat.add_le_add_right (Nat.add_le_add loadR (fast z k hk d)) 3).trans
      (Nat.le_add_right _ _),
    code_mono (signalCode_within (X z k d).value short) (Nat.le_add_left _ _)⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter.Color
