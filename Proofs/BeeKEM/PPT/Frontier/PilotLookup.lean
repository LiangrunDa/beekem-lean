module

public import Proofs.BeeKEM.PPT.Frontier.PilotBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Pilot

variable {P : Suite} {n m q h : Nat}
    {ids : Wide.Slot q → P.PK} {pk : User m → P.PK} {sk sk' : User m → P.SK}
    {hh : 0 < h} {x : Draw P m q h}

open Training (blank)
open Adaptive (bridge)

theorem lookup_at (F : Mask m q) (fill : P.SK)
    (inj : Function.Injective (Wide.table x)) (a : Address m q h) (on : F.mark a = false) :
    Select.lookup fill (Select.book F x) (Wide.table x a) = (x.1 a).2 := by
  have mem : x.1 a ∈ Select.book F x := (Select.book_mem F x _).mpr ⟨a,on,rfl⟩
  unfold Select.lookup
  cases eq : (Select.book F x).find? (fun t ↦ decide (t.1 = Wide.table x a)) with
  | none =>
    exact (List.find?_eq_none.mp eq _ mem (decide_eq_true rfl)).elim
  | some r =>
    have key : r.1 = Wide.table x a := by
      simpa only [decide_eq_true_eq] using List.find?_some eq
    obtain ⟨b,_,same⟩ := (Select.book_mem F x _).mp (List.mem_of_find?_eq_some eq)
    obtain rfl : b = a := inj ((congrArg Prod.fst same).trans key)
    exact congrArg Prod.snd same.symm

theorem lookup_same (fill : P.SK)
    (inj : Function.Injective (Wide.table (graft ids pk sk x)))
    {u : User m} (eq : ∀ v, v ≠ u → sk v = sk' v)
    (a : Address m q h) (ne : a ≠ Wide.init u) (on : (blank m q).leaves.mark a = false) :
    Select.lookup fill (Select.book (blank m q).leaves (graft ids pk sk x))
        (Wide.table (graft ids pk sk x) a) =
      Select.lookup fill (Select.book (blank m q).leaves (graft ids pk sk' x))
        (Wide.table (graft ids pk sk x) a) := by
  rw [lookup_at _ _ inj a on]
  rw [public_eq ids pk sk sk' x] at inj ⊢
  rw [lookup_at _ _ inj a on, outside_eq u eq ne]

end Pilot

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
