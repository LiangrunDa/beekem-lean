module

public import Proofs.BeeKEM.PPT.Frontier.LayerCode
public import Proofs.BeeKEM.PPT.Frontier.LayerObserveBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Levels.Meter

variable {P : Nat → Suite} {bits m q r L : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {G : Plans m q (Varying.height q) L r}

abbrev Cell := (Card × Nat) × ((Nat × Bool) × Word)

def cellEnc := encProd (encProd cardEncoding encUnary) (encProd (encProd encUnary encBool) encBits)

def decode (q r L : Nat → Nat) (x : Observation) : Cell :=
  let z := x.1.1.1
  let n := q z + 1
  let block := n * L z
  let row := x.1.2.1 / n
  let j := min n (x.1.2.1 % n)
  let tape := BitString.lowBits (r z) (row / block)
  let sub := row % block
  let i := min n (sub / L z)
  let a := min (L z) (sub % L z)
  let b := if j ≤ i then x.1.2.2 else false
  ((((x.1.1,tape),i),a),(j,b),x.2)

theorem decode_time (p : Inputs S W m q r) (u : Printed G) :
    ComputableInPolyTime (decode q r L) encoding cellEnc := by
  let code := encProd (encProd encUnary encUnary) (encProd encNat encBool)
  have x := ComputableInPolyTime.fst code encBits
  have z := x.fst'.fst'
  have ix := x.snd'.fst'
  have n := unary_add' (p.size.queries.comp z) (.const 1)
  have l := u.rows.comp z
  have block := unary_to_binary.comp (unary_mul' n l)
  have row := binary_div' ix (unary_to_binary.comp n)
  have j := binary_min_unary' n (binary_mod' ix (unary_to_binary.comp n))
  have tape := (Source.low_at p.size.privateBits).comp (z.prod (binary_div' row block))
  have sub := binary_mod' row block
  have i := binary_min_unary' n (binary_div' sub (unary_to_binary.comp l))
  have a := binary_min_unary' l (binary_mod' sub (unary_to_binary.comp l))
  have b := (unary_le' j i).ite_decide x.snd'.snd' (.const false)
  exact (((x.fst'.prod tape).prod i).prod a).prod
    ((j.prod b).prod (ComputableInPolyTime.snd code encBits))

theorem decode_value (z k : Nat) (ix : Fin (width (rowCount q L r) q z)) (b : Bool) :
    let pair := (finProdFinEquiv.symm ix : Fin (rowCount q L r z) × Wide.Slot (q z))
    let v := (splitRow pair.1 : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (L z))
    let t : Seat m q r := ⟨z,k,v.1,v.2.1,pair.2,direction v.2.1 pair.2 b⟩
    ∀ w : Word, decode q r L (((z,k),ix.val,b),w) = ((card t,v.2.2.val),(t.j.val,t.b),w) := by
  intro pair v t w
  change (((((z,k),BitString.lowBits (r z) v.1.val),min (q z + 1) v.2.1.val),
      min (L z) v.2.2.val), (min (q z + 1) pair.2.val,
        if min (q z + 1) pair.2.val ≤ min (q z + 1) v.2.1.val then b else false), w) = _
  rw [min_eq_right v.2.1.isLt.le, min_eq_right v.2.2.isLt.le, min_eq_right pair.2.isLt.le,
    word_rank (w := r z) v.1]
  rfl

theorem position_time (p : Inputs S W m q r) (u : Printed G) :
    ComputableInPolyTime (width (rowCount q L r) q) encUnary encNat := by
  have n := unary_add' p.size.queries (.const 1)
  have count := binary_two_pow.comp p.size.privateBits
  exact binary_mul' (binary_mul' count (unary_to_binary.comp (unary_mul' n u.rows)))
    (unary_to_binary.comp n)

theorem locations (p : Inputs S W m q r) (u : Printed G) :
    Locates q (rowCount q L r) (fun z k ↦ AllowedTargets.combine (G z k).site) := by
  refine ⟨fun x ↦
    let y := decode q r L ((x.1,x.2,false),[])
    (y.2.1.1,layerKeep (u.entry y.1) y.2.1.1), ?_, ?_⟩
  · let params := encProd encUnary encUnary
    have zk := ComputableInPolyTime.fst params encNat
    have ix := ComputableInPolyTime.snd params encNat
    have y := (decode_time p u).comp ((zk.prod (ix.prod (.const false))).prod (.const []))
    have j := y.snd'.fst'.fst'
    exact j.prod (layerKeep_time (u.fast.comp y.fst') j)
  · intro z k ix
    let pair := (finProdFinEquiv.symm ix : Fin (rowCount q L r z) × Wide.Slot (q z))
    let v := (splitRow pair.1 : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (L z))
    let t : Seat m q r := ⟨z,k,v.1,v.2.1,pair.2,direction v.2.1 pair.2 false⟩
    dsimp only
    rw [decode_value z k ix false []]
    change (t.j.val, layerKeep (u.entry (card t,v.2.2.val)) t.j.val) = _
    rw [u.correct t v.2.2, layerKeep_value]
    rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers
