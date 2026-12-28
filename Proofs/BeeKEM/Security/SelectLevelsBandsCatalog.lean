module

public import Proofs.BeeKEM.Security.SelectLevelsBandsKey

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

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

namespace Gap

open Replay.Nearby (Near)
variable {R : Nat → Nat} {C : References m q} {G : Grouping m q} {r l : Nat}

def paths (m : Nat → Nat) (pq : PolyBound q) : References m q :=
  ⟨_,(poly_height pq).add (PolyBound.const 1),fun z _ ↦ Bands.paths (m z) (q z)⟩

def join (C D : References m q) : References m q :=
  ⟨_,C.poly.add D.poly,fun z k ↦ Strata.join (C.table z k) (D.table z k)⟩

variable (pm : PolyBound m) (pq : PolyBound q)

noncomputable def catalog (D : EditBudget q R) (C : References m q) (r l : Nat) :=
  join (Admission.unfoldRefs pm pq D C)
    (Admission.unfoldRefs pm pq (EditBudget.fixed pq (r+l)) (paths m pq))

variable {t : Transcript (User (m z))}

theorem forbid (D : EditBudget q R)
    (ok : Attention.eligible d z k t)
    (gone : ¬ Near ((Admission.unfoldRefs pm pq D C).table z k) k 0 (d z).2.2.1 t) :
    ¬ Near (C.table z k) k (R z) (d z).2.2.1 t :=
  fun near ↦ gone (Density.expand ok.2.1 (D.rich_at C (.full R) z k) ok.2.2.1 near)

theorem both (D : EditBudget q R) (gone : Attention.missed d (catalog pm pq D C r l) z k t) :
    ¬ Near (C.table z k) k (R z) (d z).2.2.1 t ∧
    ¬ Near (Bands.paths (h := height q z) (m z) (q z)) k (r+l) (d z).2.2.1 t := by
  have ok := gone.1
  have no : ¬ Near ((catalog pm pq D C r l).table z k) k 0 (d z).2.2.1 t := by
    intro near
    obtain ⟨a,serv⟩ := (RowBox.near_iff _).mp near
    exact gone.2 a ((Density.serves_zero ok.2.1).mp serv)
  unfold catalog join at no
  dsimp only at no
  rw [Strata.join_iff,not_or] at no
  refine ⟨forbid pm pq D ok no.1,fun near ↦ ?_⟩
  exact forbid pm pq (C := paths m pq) (EditBudget.fixed pq (r+l)) ok no.2
    (near.mono (Nat.le_succ _))

end Gap

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
