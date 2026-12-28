module

public import Proofs.BeeKEM.Security.SelectLevelsShareVariation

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

namespace Share

open Attention Concentration
open History (Tables Label region)

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}
    {C : References m q} {a b z k : Nat} {R U : Nat → Nat}
    {t : Transcript (User (m z))} {i : Tables m q z}

variable {G H : Grouping m q} {u : Spot.Test m q}

def joint (G H : Grouping m q) : Grouping m q where
  size z := G.size z * H.size z
  poly := G.poly.mul H.poly
  part z k i t := finProdFinEquiv (G.part z k i t,H.part z k i t)
  code z k := {
    run := fun i t ↦
      let a := (G.code z k).run i t
      let b := (H.code z k).run i t
      ⟨finProdFinEquiv (a.value,b.value),a.steps + b.steps + 8⟩
    correct := fun i t ↦ by simp only [(G.code z k).correct,(H.code z k).correct] }
  time := by
    obtain ⟨u,pu,hu⟩ := G.time
    obtain ⟨v,pv,hv⟩ := H.time
    refine ⟨_,(pu.add pv).add (PolyBound.const 8),fun z k pos i t len views ↦ ?_⟩
    exact Nat.add_le_add_right
      (Nat.add_le_add (hu z k pos i t len views) (hv z k pos i t len views)) 8

noncomputable def inspect (W : Law m) (d : Target.Selectors m q) (b : Nat)
    (u : Spot.Test m q) : Spot.Test m q where
  run z k t := ((gate W d b).run z k t).both (u.run z k t)
  cheap := by
    obtain ⟨c,pc,hc⟩ := u.cheap
    refine ⟨_,((PolyBound.const 1).add pc).add (PolyBound.const 1),
      fun z k pos t len views ↦ ?_⟩
    exact Nat.add_le_add_right (Nat.add_le_add_left (hc z k pos t len views) 1) 1

def portion (p : PublicEvent m) (W : Law m) (d : Target.Selectors m q) (b : Nat) :
    PublicEvent m := fun z k t ↦ high W d b z k t ∧ p z k t

theorem piece_eq (read : Spot.Reads u d p) (W : Law m) (b : Nat) (pos : 1 ≤ k)
    (le : k ≤ q z+2) :
    Spot.piece d (directory W d b) (inspect W d b u) z k = portion p W d b z k := by
  funext t
  simp only [portion,← piece,Spot.piece,inspect,Cost.Tick.both_true]
  apply propext
  constructor
  · exact fun h ↦ ⟨⟨h.1,h.2.1.1,h.2.2⟩,(read z k pos le t h.1).mp h.2.1.2⟩
  exact fun h ↦ ⟨h.1.1,⟨h.1.2.1,(read z k pos le t h.1.1).mpr h.2⟩,h.1.2.2⟩

noncomputable def pair (W : Law m) (d : Target.Selectors m q) (G : Grouping m q) (z k : Nat)
    (t : Transcript (User (m z))) :=
  (owner W d z k t,Spot.label d G z k t)

noncomputable def total (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m)
    (G : Grouping m q) (F : Spot.Score m) : Amount :=
  fun z k ↦ variation (F z k) (p z k) (pair W d G z k)

end Share

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
