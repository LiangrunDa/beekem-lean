module

public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingTrace

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Routing

open Stage Feedback D1Wire
open Live.Wide.Select.Meter (Actor)

variable {z : ℕ} {A : Type} {p : ℕ → ℕ}
    {i : Fin (q z+1)} {req : Request (Fin (m z+1))}
    (I : Inputs S W m q r) (g : Labels) (a : Program)
    (x : Bits (s z)) (y : Bits (t z))
    (v : Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A)
    (X : Side.Supply S q m z)
    (tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A))

structure Correct (p : ℕ → ℕ) (i : Fin (q z+1)) : Prop where
  apply :
    (Play.state tr (i.val+1)).2 =
      (v.resume (Play.state tr i.val).2 (Send.raw tr i,(Play.state tr (i.val+1)).1.2)).value
  cache : right (Play.state tr (i.val+1)).1.1 =
    state z (List.ofFn y) (history S W true tr (i.val+1))
  observed : (Play.state tr (i.val+1)).1.2 =
    pair (sent tr i) (a.read (state z (List.ofFn y) (history S W true tr (i.val+1))))
  wrapped : ∀ req, tr.cmd i = .inr req → sent tr i = pair (frame tr i) (number S W tr i req)
  main : ∀ e, tr.Posted i e →
    frame tr i = (Meta.submit I tr X i e (padded id (p z)) (g.group z)
      (Send.mainTag g (p z) (List.ofFn x) W tr i e)).value
  delivery : ∀ u j, Send.received tr i u j →
    let old := (Meta.station tr i u).files
    let fresh := (Meta.afterStation tr i u).files
    (fresh = old ∧ frame tr i = []) ∨
    ∃ rs, 3 ≤ rs.length ∧ rs.length ≤ Meta.missing tr i u j+4 ∧ Send.Issued tr i u rs ∧
      frame tr i = Meta.encode tr.anchor (Send.letter tr g z (List.ofFn x) i (Meta.issued tr i u rs))
  silent : (∀ e, ¬tr.Posted i e) → (∀ u j, ¬Send.received tr i u j) → frame tr i = []

theorem correct (ok : Send.fits S W p) (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (hc : tr.client = client S W g a x y v q p)
    (zero : tr.anchor.val = 0) (cmd : tr.cmd i = .inr req) :
    Correct I g a x y v X tr p i := by
  obtain ⟨prev,before⟩ := prefix_state S W g a x y v tr hc zero i.val i.isLt.le
    (fun j h ↦ all_before tr cmd j h.le)
  obtain ⟨eq,out⟩ := step S W g a x y v tr hc cmd prev before
  have actual : frame tr i = notice S W g x tr p i prev := by
    rw [frame,eq,left_pair]
  unfold notice at actual
  constructor
  · rw [react S W g a x y v tr hc cmd]
  · rw [out]
    exact right_pair ..
  · rw [out]
    rfl
  · intro r same
    rw [← Sum.inr.inj (cmd.symm.trans same),actual]
    exact eq
  · intro e pub
    rw [actual]
    exact Send.submit g (p z) (List.ofFn x) W tr I pub ordinary honest (ok z) prev
      (contents tr.k (tr.idx i) i (tr.cmd i) (tr.keys i))
      (selectWord (tr.idx i) i (tr.cmd i) (tr.deposited i)).1
  · intro u j got
    dsimp only
    rw [actual]
    rcases Meta.received tr (q:=i) (i:=j) (y:=u) got with same | ⟨rs,l,h,issued⟩
    · exact .inl ⟨same,Send.no_attach tr g z _ got same _ _ _⟩
    exact .inr ⟨rs,l,h,issued,Send.attach tr g z _ cmd got issued _ _ _⟩
  · intro none hidden
    rw [actual]
    exact Send.quiet tr g z _ none hidden _ _ _

end Routing
end BeeKEMVariants.Dynamic.D1Transit
