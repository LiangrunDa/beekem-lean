module

public import Proofs.BeeKEM.PPT.Frontier.PathStep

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

variable {ε δ : ℝ}

private theorem step (bound : CloseActions fill A ε) (nd : 0 ≤ δ)
    (pair : Paired fill A d s X t Y) (hs : s.Nonempty) (ht : t.Nonempty)
    (p : Transcript (User m) → ℝ) (hp : ∀ u, p u ∈ Set.Icc (0:ℝ) 1)
    (next : ∀ u, (chooseAt s X u).Nonempty → (chooseAt t Y u).Nonempty →
      |avg (chooseAt s X u) (fun i ↦ p ((G).execute k ω w j st (X i))) -
        avg (chooseAt t Y u) (fun i ↦ p ((G).execute k ω w j st (adapt fill a d (Y i))))| ≤ δ) :
    |avg s (fun i ↦ p ((G).execute k ω w j st (X i))) -
      avg t (fun i ↦ p ((G).execute k ω w j st (adapt fill a d (Y i))))| ≤ ε + δ := by
  refine mix s t (decideAt ∘ X) (decideAt ∘ Y) _ _ nd
    (fun _ _ ↦ hp _) (fun _ _ ↦ hp _) (bound d s X t Y pair hs ht) ?_
  rintro (b|u) left right
  · rw [avg_stop (Z := fun v ↦ p ((G).execute k ω w j st v)) left,
      avg_stop (Z := fun v ↦ p ((G).execute k ω w j st (adapt fill a d v))) right]
    simpa only [adapt,sub_self,abs_zero] using nd
  exact next u left right

theorem propagate (bound : CloseActions fill A ε) (ne : 0 ≤ ε) (pos : 0 < k)
    (src : D.Sourced st.1.1) (pair : Paired fill A d s X t Y) (hs : s.Nonempty) (ht : t.Nonempty)
    (lim : ∀ i ∈ s, (X i).Within q)
    (p : Transcript (User m) → ℝ) (hp : ∀ u, p u ∈ Set.Icc (0:ℝ) 1) :
    |avg s (fun i ↦ p ((G).execute k ω w j st (X i))) -
      avg t (fun i ↦ p ((G).execute k ω w j st (adapt fill a d (Y i))))| ≤
    ((q : ℝ)+1) * ε := by
  induction q generalizing d j st s t X Y p with
  | zero =>
    rw [Nat.cast_zero,zero_add,one_mul,← add_zero ε]
    exact step bound le_rfl pair hs ht p hp (fun _ live _ ↦ (no_ask lim live).elim)
  | succ q ih =>
    rw [Nat.cast_succ,add_comm ((q:ℝ)+1),add_mul,one_mul]
    refine step bound (by positivity) pair hs ht p hp fun u left right ↦ ?_
    rw [avg_call,avg_adapt]
    let e := (G).call k ω st u (resulting u (w j))
    have src' : D.Sourced e.state.1.1 := by
      dsimp only [e,resulting]
      rw [(D.derived_step f k ω st u (w j)).1]
      exact (D.call_progress k ω st u _).sourced src
    have sub : Replace fill u e.reply (reply fill a d u e.reply) :=
      admissible_step (D := D) (f := f) (ω := ω) src pos u (w j)
    exact ih (j := j+u.cost) src' (.ask pair sub) left right (remaining e.reply lim)
      (fun v ↦ p (v.record u e)) (fun _ ↦ hp _)

end Paths

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
