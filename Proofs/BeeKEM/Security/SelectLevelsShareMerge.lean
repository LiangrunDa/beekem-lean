module

public import Proofs.BeeKEM.Security.SelectLevelsShareJointGroup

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
variable {G : Grouping m q} {u : Spot.Test m q} {F : Spot.Score m}

noncomputable def groups (pm : PolyBound m) (pq : PolyBound q)
    (W : Law m) (d : Target.Selectors m q) (G : Grouping m q) (b : Nat) :=
  joint (classes pm pq W d b) G

theorem merge_high (pm : PolyBound m) (pq : PolyBound q) (read : Spot.Reads u d p)
    (W : Law m) (G : Grouping m q) (b : Nat) (pos : 1 ≤ k) (le : k ≤ q z+2)
    (add : Spot.Additive (F z k)) :
    total W d (portion p W d b) G F z k ≤
      Spot.variation d (Spot.piece d (directory W d b) (inspect W d b u))
        (groups pm pq W d G b) F z k := by
  let H := classes pm pq W d b
  let lift := fun i : Fin (H.size z * G.size z) ↦
    let a : Fin (H.size z) × Fin (G.size z) := finProdFinEquiv.symm i
    (entry W d z k (a.1.val-1),a.2)
  simp only [Spot.variation,Spot.component,piece_eq read W b pos le]
  apply merge add _ _ (Spot.label d (groups pm pq W d G b) z k) lift
  intro x hx
  change (owner W d z k x,Spot.label d G z k x) =
    lift (finProdFinEquiv (Spot.label d H z k x,Spot.label d G z k x))
  simp only [lift,Equiv.symm_apply_apply]
  exact Prod.ext (read_owner pm pq hx.1) rfl

def Controlled (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m)
    (G : Grouping m q) (F : Spot.Score m) :=
  ∀ b, WindowSmall q (total W d (portion p W d b) G F)

theorem controlled (pm : PolyBound m) (pq : PolyBound q) (read : Spot.Reads u d p)
    (add : ∀ z k, Spot.Additive (F z k))
    (small : ∀ b, WindowSmall q (Spot.variation d
      (Spot.piece d (directory W d b) (inspect W d b u)) (groups pm pq W d G b) F)) :
    Controlled W d p G F := by
  intro b
  obtain ⟨ε,tiny,bound⟩ := small b
  refine ⟨ε,tiny,fun z k pos le ↦ ?_⟩
  apply le_trans _ (bound z k pos le)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_of_nonneg (show 0 ≤ total W d (portion p W d b) G F z k from nonneg ..)]
  exact (merge_high pm pq read W G b pos le (add z k)).trans (le_abs_self _)

end Share

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
