module

public import Proofs.BeeKEM.PPT.Frontier.CutFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Levels Levels.Family
open Oracle.RandomBits (clipped)
open Phase.Private (Tagged rawPlayer flexPlayer fix_eq)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

namespace ScreenLog

abbrev Plan (m r : Nat → Nat) :=
  ∀ z : Nat, Nat → Fin (Phase.Private.count r z) → Veil.Plan (User (m z))

def Fast (q : Nat → Nat) (u : Plan m r) : Prop :=
  ∃ f, TrimClient.Fast f ∧ ∀ z k (t : Fin (Phase.Private.count r z)),
    TrimClient.Matches f z k (toss t) (u z (clipped q z k) t)

def raw (S : Setup P bits) (q : Nat → Nat) (u : Plan m r)
    (D : Phase.Private.Original P bits m σ r) (a : Nat) :
    Phase.Private.Original P bits m (Disclosure.Memory P m (Disclosure.PublicKeys.Memory P bits m σ)) r :=
  let inner := Disclosure.PublicKeys.original S.fill (PPT.window q a) D
  fun z t ↦ ⟨Veil.protectedCode (u z a t) ((PPT.window q a).win z) (inner z t).value,
    (inner z t).steps + 2⟩

def flex (S : Setup P bits) (u : Plan m r) (T : Tagged P bits m q σ r) (a : Nat) :
    Tagged P bits m q (Disclosure.Memory P m (Disclosure.PublicKeys.Memory P bits m σ)) r :=
  let inner := Disclosure.PublicKeys.tagged S.fill (PPT.window q a) T
  fun z t ↦ ⟨Veil.tagged (u z a t) ((PPT.window q a).win z) (inner z t).value,
    (inner z t).steps + 2⟩

end ScreenLog

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
