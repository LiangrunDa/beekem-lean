module

public import Proofs.BeeKEM.Security.SelectLevelsShareSearch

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

open Replay.Mixed (encode models)

def menu (C : References m q) : ReplayMenu m q where
  rows := C.width
  width _ := 1
  cheapRows := C.poly
  cheapWidth := PolyBound.const 1
  entry z k i := ⟨fun j ↦ encode i (C.table z k j),models _ _ _⟩
  ready _ _ _ _ := (Replay.Mixed.deep ..).ge

def partition (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q)
    (C : References m q) : Grouping m q where
  size z := C.width z + 1
  poly := C.poly.add (PolyBound.const 1)
  part z k := ((menu C).plans d z k).part
  code := (menu C).code d
  time := (menu C).cheap d pm pq

theorem first_active (yes : high W d b z k t) :
    ∃ j < length W d b z k,
      owner W d z k t = entry W d z k j ∧ serves d z k (entry W d z k j) t ∧
      ∀ i < j, ¬ serves d z k (entry W d z k i) t := by
  classical
  have found : ∃ j, j < length W d b z k ∧ serves d z k (entry W d z k j) t := by
    obtain ⟨_,⟨j,lt,rfl⟩,safe⟩ :=
      (show ∃ i, (∃ j < length W d b z k, entry W d z k j = i) ∧ serves d z k i t by
        simpa only [large_entry] using (high_iff.mp yes).2)
    exact ⟨j,lt,safe⟩
  let j := Nat.find found
  obtain ⟨lt,safe⟩ := Nat.find_spec found
  have early : ∀ i < j, ¬ serves d z k (entry W d z k i) t :=
    fun _ h ok ↦ Nat.find_min found h ⟨h.trans lt,ok⟩
  refine ⟨j,lt,?_,safe,early⟩
  exact (W z k).assign_now _ _ _ (((W z k).rest_iff _ _ _ _).mpr ⟨yes.1,early⟩) safe

noncomputable def classes (pm : PolyBound m) (pq : PolyBound q)
    (W : Law m) (d : Target.Selectors m q) (b : Nat) :=
  partition pm pq d (directory W d b)

variable (pm : PolyBound m) (pq : PolyBound q)

theorem read_owner (yes : high W d b z k t) :
    owner W d z k t =
      entry W d z k ((Spot.label d (classes pm pq W d b) z k t).val-1) := by
  obtain ⟨n,lt,eq,safe,early⟩ := first_active yes
  let C := directory W d b
  let j : Fin (C.width z) := ⟨n,lt.trans_le (length_le ..)⟩
  let F := fun i ↦ encode (d z).2.2.1 (C.table z k i)
  have hit : serves d z k (C.table z k j) t := by
    simpa only [C,j,directory,ite_eq_left lt] using safe
  have no (a : Fin (C.width z)) (le : a < j) : ¬ serves d z k (C.table z k a) t := by
    have less : a.val < n := le
    simpa only [C,directory,ite_eq_left (less.trans lt)] using early a.val less
  have result := Replay.first_valid yes.1.2.1 F j hit no
  change owner W d z k t = entry W d z k
    ((Wallet.label (Replay.search (Varying.positive q z) k F (models _ _ _) t).value).val-1)
  rw [result]
  simp only [Wallet.label,Option.map_some,Option.getD_some,Fin.val_succ,Nat.add_sub_cancel]
  exact eq

end Share

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
