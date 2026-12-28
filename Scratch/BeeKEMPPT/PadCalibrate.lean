import Scratch.BeeKEMPPT.PadExperiment
import Proofs.BeeKEM.PPT.Scalar.Calibration

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

variable {P : ℕ → Suite} {bits m q r u : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r) (T : Test → Bool)

open Finset

abbrev Tape (S : Setup P bits) (z : ℕ) := Bits (S.pairs z).length
abbrev Coins (S : Setup P bits) (z : ℕ) := Bits (S.coins z).length
abbrev pair (S : Setup P bits) (z : ℕ) (x : Tape S z) := ((S.pairs z).run x).value
abbrev key (S : Setup P bits) (z : ℕ) (k : Bits (bits z)) := (S.key z).symm k
abbrev box (S : Setup P bits) (z : ℕ) (k : Bits (bits z)) (x : Tape S z) (t : Coins S z) :=
  (P z).enc (key S z k) (pair S z x).2 ((S.coins z).run t).value

def along (S : Setup P bits) (W : Wire P) (T : Test → Bool) (z : ℕ) (ω : Word)
    (k j : Bits (bits z)) (x : Tape S z) (t : Coins S z) (y : Tape S z) :=
  value (S.key z) (fun l ↦ ((S.coins z).run l).value) (observe S W T z ω)
    (key S z k) (key S z j) (pair S z x) (pair S z y) t

def bias (S : Setup P bits) (W : Wire P) (T : Test → Bool) (z : ℕ) (ω : Word)
    (k j : Bits (bits z)) (x : Tape S z) (t : Coins S z) :=
  𝔼 y, along S W T z ω k j x t y

def extra (S : Setup P bits) (u : ℕ → ℕ) (z : ℕ) :=
  u z + ((S.pairs z).length + bits z)

theorem extra_time (hu : ComputableInPolyTime u encUnary encUnary) (p : Inputs S W m q r) :
    ComputableInPolyTime (extra S u) encUnary encUnary :=
  unary_add' hu (unary_add' p.size.pairs p.size.secret)

def splitTest (z : ℕ) (ω y v j a b c w : Word) : Bool :=
  let l := p.program.pair (z,y)
  let score := fun k ↦ T (z,ω,j,a,l.1,c,k)
  let d := (score (p.program.share (z,a,l.2)),score v)
  Indexed.orient d (T (z,ω,j,a,b,c,w))

def squared (u : ℕ → ℕ) (a : Test) : Bool :=
  let z := a.1
  let ω := a.2.1
  let d := ω.drop (u z)
  let e := (S.pairs z).length
  let row := a.2.2
  splitTest p T z (ω.take (u z)) (d.take e) (d.drop e)
    row.1 row.2.1 row.2.2.1 row.2.2.2.1 row.2.2.2.2

theorem squared_time (ht : Time T) (hu : ComputableInPolyTime u encUnary encUnary) :
    Time (squared p T u) := by
  have a : ComputableInPolyTime (@id Test) code code := id'
  have z := a.fst'
  have x := a.snd'.fst'
  have y := a.snd'.snd'
  have ω := take_time x (hu.comp z)
  have r := Product.Machine.skip_time x (hu.comp z)
  have b := take_time r (p.size.pairs.comp z)
  have v := Product.Machine.skip_time r (p.size.pairs.comp z)
  have l := p.good.time.pair.comp (z.prod b)
  have pub := y.snd'.fst'
  have ct := y.snd'.snd'.snd'.fst'
  have sh := p.good.time.share.comp (z.prod (pub.prod l.snd'))
  have yes := ht.comp (z.prod (ω.prod (y.fst'.prod
    (pub.prod (l.fst'.prod (ct.prod sh))))))
  have no := ht.comp (z.prod (ω.prod (y.fst'.prod
    (pub.prod (l.fst'.prod (ct.prod v))))))
  have val := ht.comp (z.prod (ω.prod y))
  exact yes.ite (bool_and.comp ((bool_not.comp no).prod val))
    (bool_and.comp (no.prod (bool_not.comp val)))

theorem opposite (z : ℕ) (x y : Tape S z) :
    (P z).share (pair S z x).1 (pair S z y).2 =
    (P z).share (pair S z y).1 (pair S z x).2 := by
  unfold pair
  rw [← S.pointwise z x,← S.pointwise z y]
  apply (S.K z).symmetry

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad
end
