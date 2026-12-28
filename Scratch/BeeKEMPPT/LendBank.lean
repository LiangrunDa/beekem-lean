module

public import Scratch.BeeKEMPPT.LendBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def filler (p : Inputs S W m q r) (z : Nat) : Word :=
  (p.program.pair (z, List.replicate (S.pairs z).length false)).2

private theorem filler_value (p : Inputs S W m q r) (z : Nat) :
    filler p z = message S z (S.fill z) := by
  rw [filler, ← List.ofFn_const, p.good.keys]
  rfl

def fetch (p : Inputs S W m q r) (x : (Nat × Word × Word) × Word) : Word :=
  let z := x.1.1
  let H := Varying.height q z
  tab (Copies.seats (m z) (q z)) fun j ↦
    if markAt (m z) (q z) H x.1.2 (Copies.slotId (m z) (q z) H j) then filler p z
    else Copies.bankRow (m z) (q z) H j x.2

theorem fetch_value (p : Inputs S W m q r) (z : Nat) (F : Mask (m z) (q z))
    (s : Plain.Tapes P bits m q (Varying.height q) z) :
    fetch p ((z, maskBits F), p.reserve.code z s) =
      Copies.encode S z (funds F (Varying.positive q z) (S.fill z) s.1.1.1) := by
  unfold fetch Copies.encode
  apply tab_eq
  intro j
  obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective j
  have marked : F.mark (Copies.location (Varying.positive q z) c) = Neighborhood.value F c := by
    cases c <;> rfl
  simp only [Copies.slotId_value (Varying.positive q z), markAt_value, marked, filler_value,
    Copies.bankRow_value p z c s, funds, restrict, Equiv.symm_apply_apply]
  split <;> rfl

theorem fetch_time (p : Inputs S W m q r) : ComputableInPolyTime (fetch p)
    (encProd (encProd encUnary (encProd encBits encBits)) encBits) encBits := by
  let input := encProd (encProd encUnary maskEncoding) encBits
  have hz := (ComputableInPolyTime.fst (encProd encUnary maskEncoding) encBits).fst'
  have size := unary_add' (unary_add' (p.size.members.comp hz) (.const 1))
    (unary_add' (p.size.queries.comp hz) (.const 1))
  have base := ComputableInPolyTime.fst input encUnary
  have i := ComputableInPolyTime.snd input encUnary
  have z := hz.comp base
  have M := p.size.members.comp z
  have Q := p.size.queries.comp z
  have H := p.size.height.comp z
  have marked := markAt_time M Q H base.fst'.snd' (Copies.slotId_time M Q H i)
  have fill : ComputableInPolyTime (filler p) encUnary encBits := by
    rw [show filler p = fun a ↦ message S a (S.fill a) from funext (filler_value p)]
    exact pad_time p.size p.good
  unfold fetch
  exact tab_time size (marked.ite (fill.comp z) (Copies.bankRow_time M Q H i base.snd'))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend
