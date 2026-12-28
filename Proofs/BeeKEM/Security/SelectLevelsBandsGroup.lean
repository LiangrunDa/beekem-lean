module

public import Proofs.BeeKEM.Security.SelectLevelsBandsCatalog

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

variable (pm : PolyBound m) (pq : PolyBound q)

def readGroups (r l : Nat) : Grouping m q where
  size z := Bands.width (m z) (q z) (height q z) r l
  poly := Bands.width_poly pm pq (poly_height pq) r l
  part z k i t := Bands.encode _ _ _ _ _ (Bands.readKey (height q z) r l k i t)
  code z k := ⟨fun i t ↦
    let one := WalletGap.read (height q z) k i t
    let two := Bands.read (height q z) r l k i t
    ⟨Bands.encode _ _ _ r l (one.value,two.value),one.steps+two.steps+((r+l+2)*8+30)⟩,
    fun _ _ ↦ rfl⟩
  time := ⟨_,((WalletGap.poly pm pq).add (Bands.poly pm pq (poly_height pq) r l)).add
    (PolyBound.const ((r+l+2)*8+30)),fun _ k _ i _ len views ↦ Nat.add_le_add_right
      (Nat.add_le_add (WalletGap.read_steps _ k i len views)
        (Bands.read_steps _ r l k i len views)) _⟩

def groups (G : Grouping m q) (r l : Nat) :=
  Share.joint G (readGroups pm pq r l)

abbrev Keys (G : Grouping m q) (r l : Nat) :=
  ∀ z, Fin (G.size z) × Bands.Key (m z) (q z) (height q z) r l

def decode (j : Choice (groups pm pq G r l)) : Keys G r l :=
  fun z ↦
    let val : Fin (G.size z) × Fin (Bands.width (m z) (q z) (height q z) r l) :=
      finProdFinEquiv.symm (j z)
    (val.1,(Bands.encode _ _ _ r l).symm val.2)

theorem split (j : Choice (groups pm pq G r l)) (z k : Nat) (t : Transcript (User (m z)))
    (ok : Spot.label d (groups pm pq G r l) z k t = j z) :
    Spot.label d G z k t = (decode pm pq j z).1 ∧
      Bands.readKey (height q z) r l k (d z).2.2.1 t = (decode pm pq j z).2 := by
  let e := Bands.encode (m z) (q z) (height q z) r l
  let x := Bands.readKey (height q z) r l k (d z).2.2.1 t
  have pair : (Spot.label d G z k t,e x) = finProdFinEquiv.symm (j z) :=
    finProdFinEquiv.eq_symm_apply.mpr ok
  exact ⟨congrArg Prod.fst pair,e.eq_symm_apply.mpr (congrArg Prod.snd pair)⟩

def Marked (d : Target.Selectors m q) (C : References m q) (R : Nat → Nat)
    (j : Keys G r l) (z k : Nat) (t : Transcript (User (m z))) : Prop :=
  Attention.eligible d z k t ∧ Spot.label d G z k t = (j z).1 ∧
    ¬ Near (C.table z k) k (R z) (d z).2.2.1 t ∧
    ¬ Near (Bands.paths (h := height q z) (m z) (q z)) k (r+l) (d z).2.2.1 t ∧
    WalletGap.Report (Varying.positive q z) k (d z).2.2.1 t (j z).2.1 ∧
    Bands.Fixed k (d z).2.2.1 t (j z).2.2

theorem marked (D : EditBudget q R) (j : Choice (groups pm pq G r l))
    {t : Transcript (User (m z))} (pos : 0 < k) (cap : k ≤ q z+2)
    (run : Replay.RealLog (q z) (Varying.positive q z) k t) (len : t.log.length ≤ q z+1)
    (yes : event (region pm pq d (catalog pm pq D C r l) (groups pm pq G r l) j) z k t) :
    Marked d C R (decode pm pq j) z k t := by
  rw [region,event_cell] at yes
  obtain ⟨gone,eq⟩ := yes
  have skip := (FinalTests.missed_iff pm pq d _ z k pos cap t run).mp gone
  obtain ⟨far,left⟩ := both pm pq D skip
  obtain ⟨same,name⟩ := split pm pq j z k t eq
  have hit := skip.1.2.2.1
  have full := (run.checked hit).mpr skip.1.2.2.2.2
  refine ⟨skip.1,same,far,left,?_⟩
  rw [← name]
  exact Bands.key_correct run pos len hit full left

end Gap

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
