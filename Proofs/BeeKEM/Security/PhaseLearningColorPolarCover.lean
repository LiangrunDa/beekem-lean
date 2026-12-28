module

public import Proofs.BeeKEM.Security.PhaseLearningColorPolarRows
public import Proofs.BeeKEM.Security.PhaseLearningColorPolarShort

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

def board (F : Feature m q W) (k : Nat) (Y : Fin n → Trace m) : Board (Coord m q) n :=
  ⟨fun c a ↦ active F k Y a c,fun c a ↦ flag F k Y a true c⟩

def cover (F : Feature m q W) (B : Nat) (pos : 0 < B) : Plan m q B W :=
  ⟨pos,F,fun k _ Y ↦ (board F k Y).label (coords m q) B pos⟩

variable (inside : ∀ a, Y a ∈ Greedy.allowed pool)

include inside in
theorem Small.request (ok : Small F k R pool) {a : Fin n}
    (req : flag F k Y a b c = true) :
    (board F k Y).uses c a = true ∧ (board F k Y).wants c a = b := by
  constructor
  · cases b <;> simp [board,active,req]
  cases b
  · exact Bool.eq_false_iff.mpr fun hit ↦ disjoint inside (fun _ h ↦ (ok _ h).1) hit req
  exact req

include inside in
theorem Small.proper (ok : Small F k R pool) {r : Nat} (enough : n < 2^r)
    (pos : 0 < 2^R * r) :
    (F.data Y ((cover F _ pos).label k n Y) (Common.all m)).WalletPairs k := by
  apply wallet_iff.mpr
  intro a j hit same
  obtain ⟨c,d,u,v⟩ := opposed hit
  obtain ⟨left,li⟩ := ok.request inside u
  obtain ⟨right,rj⟩ := ok.request inside v
  have eq := (board F k Y).labeled (coords m q) (ok.length inside) enough pos
    (mem_coords _) left right same
  have no := li.symm.trans (eq.trans rj)
  cases d <;> contradiction

theorem Small.ready (ok : Small F k R pool) {r t : Nat} (enough : t*2 < 2^r)
    (pos : 0 < 2^R * r) :
    Ready (cover F _ pos) k t {v | Joint.Eligible k pool v} := by
  intro Y inside
  exact ok.proper (Y := combine k Y) (fun _ ↦ Greedy.screened (inside _ _)) enough pos

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar
