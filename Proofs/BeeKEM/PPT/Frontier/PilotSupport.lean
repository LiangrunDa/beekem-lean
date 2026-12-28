module

public import Proofs.BeeKEM.PPT.Frontier.PilotTarget

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot

open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private (count)
open Training (Draws side)
open Classical

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {T : Phase.Private.Tagged P bits m q σ r}

noncomputable def support (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool)
    (c : Draws S m q z) : Finset (Mask (m z) (q z)) :=
  let w (x : Draws S m q z) := combine (side S m q z c) (side S m q z x)
  (Finset.univ.filter fun x ↦ Good S T z k a i b (w x)).image fun x ↦
    Training.allowed (q z) k (view S T z k a i b (w x))

theorem packedAt_of_support {z k l : Nat} {a : Fin (count r z)} {i : Wide.Slot (q z)} {b : Bool}
    (bound : ∀ c, (support S T z k a i b c).card ≤ l) : PackedAt S T z k a i b l := by
  intro c V good apart
  let w (x : Draws S m q z) := combine (side S m q z c) (side S m q z x)
  let mask (x : Draws S m q z) := Training.allowed (q z) k (view S T z k a i b (w x))
  refine (Finset.card_le_card_of_injOn mask ?_ ?_).trans (bound c)
  · intro x hx
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,good x hx⟩,rfl⟩
  intro x hx y hy eq
  by_contra ne
  obtain ⟨v,yes⟩ := self S T z k a i b (w y) (good y hy)
  exact apart x hx y hy ne ⟨v,yes.trans (congrArg some eq.symm)⟩

theorem packed_of_support (bound : ∃ e : Nat, ∀ᶠ z in Filter.atTop,
    ∀ k, 1 ≤ k → k ≤ q z + 2 → ∀ a i b c, (support S T z k a i b c).card ≤ (z+1)^e) :
    Packed S T := by
  obtain ⟨e,small⟩ := bound
  refine ⟨e,?_⟩
  filter_upwards [small] with z hz
  exact fun k lo hi a i b ↦ packedAt_of_support (hz k lo hi a i b)

theorem packed_of_poly {l : Nat → Nat} (hl : PolyBound l) (bound : ∀ᶠ z in Filter.atTop,
    ∀ k, 1 ≤ k → k ≤ q z + 2 → ∀ a i b c, (support S T z k a i b c).card ≤ l z) :
    Packed S T := by
  obtain ⟨e,n,poly⟩ := hl
  refine packed_of_support ⟨e,?_⟩
  filter_upwards [bound,Filter.eventually_ge_atTop n] with z hz large
  intro k lo hi a i b c
  exact (hz k lo hi a i b c).trans ((poly z large).trans (Nat.pow_le_pow_left (Nat.le_succ z) e))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot
