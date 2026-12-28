module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofCommon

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

namespace LeafTests

open Replay.Nearby (Near)
variable {R : Nat → Nat} {C : References m q} {G : Grouping m q} {r l : Nat}

variable (pm : PolyBound m) (pq : PolyBound q)

def price (r l : Nat) := (r+l+2)*8+(l+1)*20+(l+1)*(l+1)*5+15

def classify (r l : Nat) : Grouping m q where
  size z := LeafProof.width (m z) (q z) (height q z) r l
  poly := LeafProof.width_poly pm pq (poly_height pq) r l
  part z k i t :=
    LeafProof.encode _ _ _ _ _ (LeafProof.collect (height q z) r l k i t).value
  code z k := ⟨fun i t ↦
    let res := LeafProof.collect (height q z) r l k i t
    ⟨LeafProof.encode _ _ _ r l res.value,res.steps + price r l⟩,fun _ _ ↦ rfl⟩
  time := ⟨_,(LeafProof.total_poly pm pq (poly_height pq) r l).add (PolyBound.const (price r l)),
    fun _ k _ i _ len views ↦ Nat.add_le_add_right (LeafProof.collect_steps _ r l k i len views) _⟩

def groups (G : Grouping m q) (r l : Nat) := Share.joint G (classify pm pq r l)

abbrev Keys (G : Grouping m q) (r l : Nat) :=
  ∀ z, Fin (G.size z) × LeafProof.DataSet (m z) (q z) (height q z) r l

def decode (j : Gap.Keys (groups pm pq G r l) r l) : Keys G r l :=
  fun z ↦
    let val : Fin (G.size z) × Fin (LeafProof.width (m z) (q z) (height q z) r l) :=
      finProdFinEquiv.symm (j z).1
    (val.1,(LeafProof.encode _ _ _ r l).symm val.2)

def one (j : Keys G r l) : Gap.Keys G r l :=
  fun z ↦ ((j z).1,(j z).2.2.1 0,(j z).2.1)

def Marked (d : Target.Selectors m q) (C : References m q) (R : Nat → Nat)
    (j : Keys G r l) (z k : Nat) (t : Transcript (User (m z))) : Prop :=
  Gap.Marked d C R (one j) z k t ∧
    LeafProof.Supports (Varying.positive q z) k (d z).2.2.1 (j z).2 t

theorem marked {j : Gap.Keys (groups pm pq G r l) r l} {t : Transcript (User (m z))}
    (pos : 0 < k) (yes : Gap.Marked d C R j z k t) :
    Marked d C R (decode pm pq j) z k t := by
  obtain ⟨ok,eq,far,skip,_⟩ := yes
  let e := LeafProof.encode (m z) (q z) (height q z) r l
  let x := (LeafProof.collect (height q z) r l k (d z).2.2.1 t).value
  have pair : (Spot.label d G z k t,e x) = finProdFinEquiv.symm (j z).1 :=
    finProdFinEquiv.eq_symm_apply.mpr eq
  have same : x = (decode pm pq j z).2 := e.eq_symm_apply.mpr (congrArg Prod.snd pair)
  have run := ok.2.1
  have len : t.log.length ≤ q z+1 := by
    cases run with
    | mk K key f draw tape w B lim _ _ =>
      exact lim.length ((generate _ _ _ (Varying.positive q z) K key).derived f).game k w (draw,tape)
  have hit := ok.2.2.1
  have full := (run.checked hit).mpr ok.2.2.2.2
  have facts : LeafProof.Records (Varying.positive q z) k (d z).2.2.1 t (decode pm pq j z).2 := by
    rw [← same]
    exact LeafProof.records_collect run pos len hit full skip
  exact ⟨⟨ok,congrArg Prod.fst pair,far,skip,(facts.1.2 0).1.report,facts.1.1⟩,run,full,facts⟩

end LeafTests

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
