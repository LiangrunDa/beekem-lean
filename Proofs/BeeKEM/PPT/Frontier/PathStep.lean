module

public import Proofs.BeeKEM.PPT.Frontier.PathDecision
public import Proofs.BeeKEM.PPT.Frontier.PathRun

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open VisibleRoute.Secret (reply player adapt)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Paths

variable {U R Ω S : Type} {m n j k q : Nat} {P : Suite}

variable {r a d : Nat} {fill : P.SK} {A X Y : Forest m P n r} {s t : Finset (Fin r)}
    {D : Data (User m) Ω P n} {f : Transform Ω n} {ω : Coins Ω (Bits n)}
    {w : Nat → Bool} {st : Backend (User m) Ω P}

local notation "G" => Source.game (D.derived f)

theorem avg_eq {s : Finset (Fin r)} {u v : Fin r → ℝ} (eq : ∀ i ∈ s, u i = v i) :
    avg s u = avg s v := by
  rw [avg,avg,Finset.sum_congr rfl eq]

theorem avg_stop {Z : Strategy (User m) (Messages m P n) → ℝ}
    {b : Bool} (live : (fiber s (decideAt ∘ X) (.inl b)).Nonempty) :
    avg (fiber s (decideAt ∘ X) (.inl b)) (fun i ↦ Z (X i)) = Z (.stop b) := by
  let u := fiber s (decideAt ∘ X) (.inl b)
  have eq (i : Fin r) (hi : i ∈ u) : Z (X i) = Z (.stop b) := by
    have go : decideAt (X i) = .inl b := (mem_at.mp hi).2
    cases h : X i with
    | ask => simp [h,decideAt] at go
    | stop c =>
      simp only [h,decideAt,Sum.inl.injEq] at go
      rw [go]
  rw [avg_eq eq,avg,Finset.sum_const,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (Finset.card_pos.mpr live).ne')

theorem avg_call (u : Request (User m)) (p : Transcript (User m) → ℝ) :
    let e := (G).call k ω st u (resulting u (w j))
    avg (chooseAt s X u) (fun i ↦ p ((G).execute k ω w j st (X i))) =
    avg (chooseAt s X u) (fun i ↦ p (((G).execute k ω w (j+u.cost) e.state
      (advance X e.reply i)).record u e)) := by
  intro e
  refine avg_eq fun i live ↦ ?_
  have move := (chooseAt_iff.mp live).2
  unfold advance
  cases h : X i with
  | stop => simp [h,decideAt] at move
  | ask v next =>
    simp only [h,decideAt,Sum.inr.injEq] at move
    subst v
    rfl

theorem avg_adapt (u : Request (User m)) (p : Transcript (User m) → ℝ) :
    let e := (G).call k ω st u (resulting u (w j))
    avg (chooseAt s X u) (fun i ↦ p ((G).execute k ω w j st (adapt fill a d (X i)))) =
    avg (chooseAt s X u) (fun i ↦ p (((G).execute k ω w (j+u.cost) e.state
      (adapt fill a (d+1) (advance X (reply fill a d u e.reply) i))).record u e)) := by
  intro e
  refine avg_eq fun i live ↦ ?_
  have move := (chooseAt_iff.mp live).2
  unfold advance
  cases h : X i with
  | stop => simp [h,decideAt] at move
  | ask v next =>
    simp only [h,decideAt,Sum.inr.injEq] at move
    subst v
    rfl

end Paths

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
