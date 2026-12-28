module

public import Proofs.BeeKEM.Security.PhaseLearningColorPolar

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar

open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord value)
open Pack (Feature Labeling Online)
open Pack.Labeling (Palette Site Limits Buckets)
open HeldOut (Trace)
open Joint (limits)

open Pack.Labeling (coords mem_coords coor)
open Joint (Pair combine)

variable {m q n W k R B : Nat} {F : Feature m q W} {pool : Set (Trace m)}
    {Y : Fin n → Trace m} {x y : Trace m} {c : Coord m q} {b : Bool}

open Pack.Labeling (encodeList decode_encodeList)

def side (F : Feature m q W) (k : Nat) (Y : Fin n → Trace m) (a : Fin n) :=
  decide ((row F k Y a true).length ≤ (row F k Y a false).length)

def short (F : Feature m q W) (k R : Nat) (Y : Fin n → Trace m) (a : Fin n) :
    Fin (2*Neighborhood.size m q R) :=
  let t := side F k Y a
  finProdFinEquiv (finTwoEquiv.symm t,encodeList R (row F k Y a t))

def quick (F : Feature m q W) (R : Nat) : Plan m q (2*Neighborhood.size m q R) W :=
  ⟨Nat.mul_pos (by decide) (Neighborhood.positive m q R),F,fun k _ Y ↦ short F k R Y⟩

variable (inside : ∀ a, Y a ∈ Greedy.allowed pool)

include inside in
theorem Few.side_length (ok : Few F k R pool) (a : Fin n) :
    (row F k Y a (side F k Y a)).length ≤ R := by
  obtain ⟨b,h⟩ := ok.length inside a
  unfold side
  by_cases p : (row F k Y a true).length ≤ (row F k Y a false).length
  · rw [decide_eq_true p]
    cases b <;> omega
  rw [decide_eq_false p]
  cases b <;> omega

include inside in
theorem Few.agree (ok : Few F k R pool) {a j : Fin n}
    (h : short F k R Y a = short F k R Y j) :
    ∃ b, ∀ c, flag F k Y a b c = flag F k Y j b c := by
  obtain ⟨e,r⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
  have same := finTwoEquiv.symm.injective e
  have eq := (decode_encodeList (ok.side_length inside a)).symm.trans
    ((congrArg (Neighborhood.changes m q R) r).trans (decode_encodeList (ok.side_length inside j)))
  rw [same] at eq
  refine ⟨side F k Y j,fun c ↦ ?_⟩
  rw [Bool.eq_iff_iff,← mem_row,← mem_row,← List.mem_toFinset,eq,List.mem_toFinset]

include inside in
theorem Few.proper (ok : Few F k R pool) :
    (F.data Y (short F k R Y) (Common.all m)).WalletPairs k := by
  apply wallet_iff.mpr
  intro a j hit same
  obtain ⟨b,eq⟩ := ok.agree inside same
  obtain ⟨c,d,u,v⟩ := opposed hit
  have apart (a : Fin n) := disjoint (a := a) (F := F) inside (k := k) (fun x hx ↦ (ok x hx).1) (c := c)
  cases b <;> cases d
  · exact apart (a := j) v ((eq c).symm.trans u)
  · exact apart (a := a) u ((eq c).trans v)
  · exact apart (a := a) ((eq c).trans v) u
  exact apart (a := j) ((eq c).symm.trans u) v

theorem Few.ready (ok : Few F k R pool) {t : Nat} :
    Ready (quick F R) k t {v | Joint.Eligible k pool v} := by
  intro P good
  exact ok.proper (Y := combine k P) (fun _ ↦ Greedy.screened (good _ _))

theorem poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (R : Nat) :
    PolyBound (fun z ↦ 2*Neighborhood.size (m z) (q z) R) :=
  (PolyBound.const 2).mul (Neighborhood.poly pm pq R)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar
