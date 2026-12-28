module

public import Proofs.BeeKEM.Security.CommonPrefixWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

namespace Stock

variable (a : Stock P m q h) (hh : 0 < h) (fill : P.SK)

def present (op : Nat) : Bool := (a.earlier (Repeated.slot q op)).isSome

def processor : Public.Inputs (User m) P where
  initial u := (a.start u).1
  patch u op t :=
    let i := Repeated.slot q op
    match a.earlier i with
    | none => ⟨(a.start u).1,[]⟩
    | some v => ((a.material hh i v).calculate u t).2
  compromise _ ps := ps.map fun p ↦ (p, Select.lookup fill a.wallet p)

def output (g : MapKey P n) (p : Public.Root (User m) P) : Bits n :=
  let i := Repeated.slot q p.op
  match a.earlier i with
  | none => g (a.start p.author).1 fill
  | some v => g v.2.1.1 ((a.material hh i v).pair p.tree.depth).2

end Stock

variable (mark : User m → Bool) {d : Nat} (hh : 0 < h) (fill : P.SK)
    {K : Keys P} {x : Draw P m q h}

theorem present_iff (op : Nat) :
    (real mark d x).present op = true ↔ (Repeated.slot q op).val < d := by
  simp [Stock.present, real]

theorem patch_eq (e : P.SK ↪ Bits n) (u : User m) (op : Nat) (t : Tree (User m) P)
    (yes : (real mark d x).present op = true) (v : Wide.Valid K x) :
    ((real mark d x).processor hh fill).patch u op t =
      ((generate m q h hh K e).publicInputs x).patch u op t := by
  let i := Repeated.slot q op
  have less := (present_iff mark op).mp yes
  have row : (real mark d x).earlier i = some (readEpoch x i) := ite_eq_left less
  simp only [Stock.processor, show (real mark d x).earlier (Repeated.slot q op) = _ from row]
  rw [Material.correct _ (old_valid mark hh x v d i) u t, old_tape mark hh x less]
  rfl

theorem output_eq {e : P.SK ↪ Bits n} {g : MapKey P n} {f : Transform (Draw P m q h) n}
    (matchKey : Matches g e f) (p : Public.Root (User m) P)
    (yes : (real mark d x).present p.op = true) (v : Wide.Valid K x) :
    (real mark d x).output hh fill g p =
      f x p.op ((generate m q h hh K e).rootOutput x p) := by
  let i := Repeated.slot q p.op
  have less := (present_iff mark p.op).mp yes
  have row : (real mark d x).earlier i = some (readEpoch x i) := ite_eq_left less
  let z := (real mark d x).material hh i (readEpoch x i)
  have correct : K.sk (z.pair p.tree.depth).1 = (z.pair p.tree.depth).2 :=
    old_valid mark hh x v d i _
  have key : (z.pair p.tree.depth).1 = (Wide.tape hh x i).key p.tree.depth :=
    congrArg (fun a : Tape P ↦ a.key p.tree.depth) (old_tape mark hh x less)
  rw [key] at correct
  simp only [Stock.output, show (real mark d x).earlier (Repeated.slot q p.op) = _ from row,
    Data.rootOutput, generate]
  rw [matchKey x p.op]
  exact congrArg (g (Derived.tags x i)) correct.symm

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
