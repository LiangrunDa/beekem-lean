module

public import Proofs.BeeKEM.Security.SelectLevelsReplaySignature

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open HeaderLog
open Cost (Tick scanBound scan_poly every every_steps)

abbrev Codes (m q h W : Nat) :=
  Fin W → HeaderLog.Equality m q h × Description m q h

def bits (q h N W : Nat) := (N*N + (N+N*h*(q+1))) * W

local instance : Fintype (HeaderLog.Equality m q h) :=
  @Pi.instFintype (Address m q h) (fun _ ↦ Address m q h → Bool) _ _ (fun _ ↦ inferInstance)

theorem count_codes (m q h W : Nat) :
    Fintype.card (Codes m q h W) = 2 ^ bits q h (count m q h) W := by
  have n : Fintype.card (Address m q h) = count m q h :=
    (Fintype.card_congr (code m q h)).trans (Fintype.card_fin _)
  simp only [Codes,Description,HeaderLog.Equality,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_finset,Fintype.card_bool,n,Slot,bits,pow_add,pow_mul]

theorem bits_poly {q h N W : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pw : PolyBound W) :
    PolyBound (fun z ↦ bits (q z) (h z) (N z) (W z)) :=
  ((pn.mul pn).add (pn.add ((pn.mul ph).mul (pq.add (PolyBound.const 1))))).mul pw

open Finset

variable {Ω : Type} [Fintype Ω] {W B : Nat} (trial : Ω → Profile m q)

noncomputable def accepted (c : Codes m q h W) : Finset Ω := by
  classical
  exact univ.filter (fun x ↦ ∀ b, Consistent (trial x) (c b).1 (c b).2)

noncomputable def successful (hh : 0 < h) (models : Fin W → HeaderLog.Equality m q h)
    (k : Nat) (t : Transcript (User m)) : Finset Ω := by
  classical
  exact univ.filter (fun x ↦ ∀ b, (trial x).Admitted hh k t (models b))

theorem successful_iff (hh : 0 < h) (models : Fin W → HeaderLog.Equality m q h)
    (k : Nat) (t : Transcript (User m)) (x : Ω) :
    x ∈ successful trial hh models k t ↔ ∀ b, (trial x).Admitted hh k t (models b) := by
  classical
  rw [successful,mem_filter,and_iff_right (mem_univ _)]

def length (m q h W B : Nat) := B * (bits q h (count m q h) W + 1)

theorem compression [Nonempty Ω] (hh : 0 < h) (W : Nat) (pos : 0 < B)
    (cap : ∀ x i, (trial x).keep i ≤ h) :
    ∃ f : Fin (length m q h W B) → Ω, ∀ models : Fin W → HeaderLog.Equality m q h,
      ∀ k (t : Transcript (User m)),
        Fintype.card Ω ≤ B * (successful trial hh models k t).card →
          ∃ j, ∀ b, (trial (f j)).Admitted hh k t (models b) := by
  classical
  let β := {c : Codes m q h W // Fintype.card Ω ≤ B * (accepted trial c).card}
  have few : Fintype.card β < 2^(bits q h (count m q h) W + 1) := by
    have le : Fintype.card β ≤ Fintype.card (Codes m q h W) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [count_codes] at le
    exact le.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  obtain ⟨f,works⟩ := Biased.hit_all (fun c : β ↦ accepted trial c.val) (fun c ↦ c.property) pos few
  refine ⟨f,fun models k t high ↦ ?_⟩
  let c : Codes m q h W := fun b ↦ (models b,describe k t (models b) hh)
  have eq : accepted trial c = successful trial hh models k t := by
    ext x
    rw [successful_iff,accepted,mem_filter,and_iff_right (mem_univ _)]
    exact forall_congr' fun b ↦ consistent_iff (trial x) k t (models b) hh (cap x)
  obtain ⟨j,hit⟩ := works ⟨c,by rwa [eq]⟩
  change f j ∈ accepted trial c at hit
  rw [eq,successful_iff] at hit
  exact ⟨j,hit⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
