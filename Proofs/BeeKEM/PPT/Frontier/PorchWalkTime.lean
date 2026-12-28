module

public import Proofs.BeeKEM.PPT.Frontier.PorchWalkValue

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Porch

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Layers (Card cardEncoding)
open Select.Meter (Actor)
open Intake

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {T : Phase.Private.Tagged P bits m q σ r}

theorem walk_time (p : Inputs S W m q r) (client : FlexClient (channel S W m) W T) :
    ∃ f : Card × (Word × Word) × Word → Word,
      ComputableInPolyTime f (encProd cardEncoding (encProd (encProd encBits encBits) encBits))
        encBits ∧
      ∀ (t : Layers.Seat m q r) (ids : Wide.Slot (q t.z) → (P t.z).PK)
        (pk : User (m t.z) → (P t.z).PK) (sk : User (m t.z) → (P t.z).SK),
      f (Layers.card t,(publicCode W t.z ids,publicCode W t.z pk),arr fun j ↦ message S t.z (sk j)) =
        List.ofFn (walk pk sk (Phase.Private.flexPlayer T t.a.val t.z ids (.inl (.ready pk)))) := by
  obtain ⟨a,bound,fast,poly,ok⟩ := client
  obtain ⟨c,d,fit⟩ := polynomiallyBounded_iff_le.mp poly
  refine ⟨run m q a c d, run_time p fast c d, ?_⟩
  intro t ids pk sk
  let x := packet S W t ids pk sk
  let V := ((T t.z t.a).value ids).value
  let start := (channel S W m).initial t.z (toss t.a) (publicCode W t.z ids)
  let resp := (channel S W m).response t.z
  let y : Phase.Answer (User (m t.z)) (P t.z) (bits t.z) := .inl (.ready pk)
  obtain ⟨e,acts⟩ := ok t.z t.a ids
  have drives : Acts a V requestCode start resp e (q t.z+1) bound := acts
  have seen : Limited V start resp (room x) 0 (V.boot y).value :=
    .boot y (Nat.le_add_right (ready x).length _)
  have boot : (present (a.boot (ready x))).take (cap c d x) = present (e (V.boot y).value) := by
    rw [show ready x = start y from rfl, drives.boot,
      List.take_of_length_le (state_short drives fit seen (Nat.zero_le _))]
  simp only [Phase.Private.flexPlayer, Actor.tagged, Phase.Private.fix_eq]
  change bitTab (m t.z+1) (fun j ↦ test q a c d (x,j)) =
    List.ofFn (walk pk sk (V.compile (q t.z+1) (V.boot y).value))
  apply bitTab_value
  intro j
  simp only [test, boot]
  exact loop_value pk sk drives fit (reply_value S W t ids pk sk) (reply_short S W t ids pk sk)
    j (q t.z+1) seen (by simp)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Porch
