module

public import Scratch.BeeKEMPPT.LendBooks

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private (flexPlayer count)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {T : Phase.Private.Tagged P bits m q σ r}

def guard (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (a : Fin (count r z)) : Family (P z) (bits z) (m z) (q z) :=
  fun u ids ↦ Veil.guard (Polar.mask (User (m z)) k ∅) ((PPT.window q k).win z)
    (Redact.overlay (S.fill z) ((PPT.window q k).win z)
      (Copies.player u (flexPlayer T a.val z ids)))

theorem control (p : Inputs S W m q r) (client : FlexClient (channel S W m) W T) :
    ∃ (τ : Nat → Type) (U : Nat → Phase.Private.Tagged P bits m q τ (width bits m q r)),
      FlexControl (channel S W m) W U ∧
        ∀ z k (a : Fin (count r z)) (u : Copies.Bank (P z) (m z) (q z)),
          flexPlayer (U k) (joint S m q r z a u).val z = guard S T z k a u := by
  obtain ⟨f,fast,read⟩ := Copies.extractor p
  obtain ⟨v,run⟩ := program p client fast
  let R := width bits m q r
  have base := Machine.tagged_client (ch := channel S W m) p.size.members
    (fun _ ↦ rfl) v W q R
  have screen := (Polar.Fast.empty R).screen (longer p)
  refine ⟨_,_,base.screen (longer p) screen,?_⟩
  intro z k a u
  have eq := run R z a u (joint S m q r z a u) (by
    rw [joint_value]
    exact read z a u)
  rw [ScreenLog.flex_play, eq]
  rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend
