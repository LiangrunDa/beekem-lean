module

public import Proofs.BeeKEM.PPT.Frontier.PoolBook

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training.Pool

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Layers (Seat card cardEncoding)
open Neighborhood (Coord value)

variable {P : Nat → Suite} {bits m q r N L : Nat → Nat}
    {S : Setup P bits} {W : Wire P} {F : Signals S m q r L}

def markAt (u : Program F) (N : Nat → Nat) (x : Moving.Label) (c : Nat) : Bool :=
  let z := x.1.1.1.1
  let a := recover (r z) (extra S m q N z) x.1.1.2
  let base := ((x.1.1.1,a),x.1.2)
  Inspect.someBelow (N z) fun j ↦
    u.run (base,x.2,Inspect.fairBlock (width S m q z) (N z) j x.1.1.2,c)

def sheet (u : Program F) (N : Nat → Nat) (x : Moving.Label) : MaskCode :=
  let z := x.1.1.1.1
  Inspect.flatMask (m z) (q z) (markAt u N x)

theorem markAt_value (u : Program F) (t : Seat m q (tape S m q r N)) (l : Fin (L t.z))
    (c : Coord (m t.z) (q t.z)) :
    markAt u N (card t,l.val) (finSumFinEquiv c).val =
      value (table F t.z t.k (label S m q r N t.z t.a).1 t.i (N t.z)
        (label S m q r N t.z t.a).2 l) c := by
  let a := (label S m q r N t.z t.a).1
  let seat : Seat m q r := ⟨t.z,t.k,a,t.i,t.j,t.b⟩
  rw [Bool.eq_iff_iff,table,pool_iff]
  dsimp only [markAt,card]
  rw [recover_value t.a,Inspect.someBelow_iff]
  apply exists_congr
  intro j
  rw [block_value t.a j]
  exact iff_of_eq (congrArg (· = true) (u.correct seat l (draw S m q r N t.z t.a j) c))

theorem sheet_value (u : Program F) (t : Seat m q (tape S m q r N)) (l : Fin (L t.z)) :
    sheet u N (card t,l.val) =
      maskBits (table F t.z t.k (label S m q r N t.z t.a).1 t.i (N t.z)
        (label S m q r N t.z t.a).2 l) := by
  rw [sheet,Inspect.flatMask_value]
  exact congrArg maskBits (congrArg₂ Mask.mk
    (funext fun x ↦ markAt_value u t l (.inl x))
    (funext fun i ↦ markAt_value u t l (.inr i)))

theorem sheet_time (p : Inputs S W m q r) (u : Program F)
    (time : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (sheet u N) Moving.labelEnc maskEncoding := by
  have base := ComputableInPolyTime.fst cardEncoding encUnary
  have l := ComputableInPolyTime.snd cardEncoding encUnary
  have z := base.fst'.fst'.fst'
  have a := recover_time (p.size.privateBits.comp z) ((extra_time p time).comp z) base.fst'.snd'
  have seat := (base.fst'.fst'.prod a).prod base.snd'
  have x := ComputableInPolyTime.fst Moving.labelEnc encUnary
  have c := ComputableInPolyTime.snd Moving.labelEnc encUnary
  have par := ComputableInPolyTime.fst (encProd Moving.labelEnc encUnary) encUnary
  have j := ComputableInPolyTime.snd (encProd Moving.labelEnc encUnary) encUnary
  have src := x.comp par
  have sample := Inspect.fairBlock_time ((width_time p).comp (z.comp src))
    (time.comp (z.comp src)) j (base.fst'.snd'.comp src)
  have test := u.time.comp ((seat.comp src).prod ((l.comp src).prod (sample.prod (c.comp par))))
  exact Inspect.flatMask_time (p.size.members.comp z) (p.size.queries.comp z)
    (Inspect.someBelow_time (time.comp (z.comp x)) test)

def printer (p : Inputs S W m q r) {L : Nat → Nat} {F : Signals S m q r L}
    (u : Program F) (time : ComputableInPolyTime N encUnary encUnary) :
    Moving.Printed (plan F N) where
  count := u.cardTime
  initial x := (sheet u N x).1
  initTime := (sheet_time p u time).fst'
  initValue t l := congrArg Prod.fst (sheet_value u t l)
  read x := (sheet u N x.1).2
  readTime := (sheet_time p u time).snd'.comp (ComputableInPolyTime.fst _ _)
  readValue t l _ _ := congrArg Prod.snd (sheet_value u t l)
  test _ := false
  testTime := .const false
  testValue _ _ _ _ := rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training.Pool
