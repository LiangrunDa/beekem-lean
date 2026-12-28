module

public import Proofs.BeeKEM.Security.SelectLevelsLocalCellsPrecision

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

namespace LocalCells

open Spot (Score Dominated)
open Finset
variable {s : Schedule q} {W V : Law m} {C : References m q} {l c : Nat}

theorem spread_mono (thin : Spread s b d W)
    (part : ∀ z (p : Transcript (User (m z)) → Prop), (∀ t, p t → t.guess = true) →
      (V z (s.win z)).value p = (W z (s.win z)).value
        (fun t ↦ p t ∧ (u.run z (s.win z) t).value = true)) :
    Spread s b d V := by
  intro z j
  rw [part _ _ (fun _ yes ↦ yes.1.2.2.1.1.2)]
  exact (mul_le_mul_right ((W z (s.win z)).mono fun _ yes ↦ yes.1) _).trans (thin z j)

theorem covered (d : Target.Selectors m q) (C : References m q) (W : Law m)
    (F : Score m) (ok : ∀ z k, Dominated (F z k) (W z k)) :
    ∃ r : Single m q, ∀ z k,
      ENNReal.ofReal |F z k (Attention.eligible d z k) - F z k (missed d C z k)| ≤
        C.width z * (W z k).value (Attention.captured d (Attention.eligible d) r z k) := by
  obtain ⟨r,high⟩ := Attention.dominant W d (Attention.eligible d)
  refine ⟨r,fun z k ↦ ?_⟩
  have sub : ∀ t, missed d C z k t → Attention.eligible d z k t := fun _ yes ↦ yes.1
  rw [(ok z k).1.remove sub]
  let p := fun (j : Fin (C.width z)) t ↦ Attention.eligible d z k t ∧ serves d z k (C.table z k j) t
  refine ((ok z k).2 _).trans ((W z k).mono ?_ |>.trans
    (((W z k).exists_le p univ).trans ?_))
  · rintro t ⟨yes,no⟩
    by_contra away
    exact no ⟨yes,fun j hit ↦ away ⟨j,mem_univ j,yes,hit⟩⟩
  refine (sum_le_sum fun j _ ↦ high z k (C.table z k j)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem drop (poly : ∀ z ≥ l, C.width z ≤ z^c)
    (thin : Spread s b d W) (enough : a+c ≤ b)
    (F : Score m) (ok : ∀ z k, Dominated (F z k) (W z k)) :
    Precise s a (magnitude (fun z k ↦
      F z k (Attention.eligible d z k) - F z k (missed d C z k))) := by
  obtain ⟨r,high⟩ := covered d C W F ok
  refine scale (r := fun z k ↦ (W z k).value
    (Attention.captured d (Attention.eligible d) r z k)) poly (fun z ↦ high z _) ?_
  refine ⟨1,fun z one ↦ ?_⟩
  have le := pow_le_pow_right₀ (by exact_mod_cast one : (1 : ℝ≥0∞) ≤ z) enough
  exact (mul_le_mul_left le _).trans (thin z (r z (s.win z)))

end LocalCells

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
