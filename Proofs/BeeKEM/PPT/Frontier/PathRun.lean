module

public import Proofs.BeeKEM.PPT.Frontier.PathBalance
public import Proofs.BeeKEM.PPT.Frontier.PathCount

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

variable {r a d : Nat} {fill : P.SK} {A : Forest m P n r}
    {D : Data (User m) Ω P n} {f : Transform Ω n} {ω : Coins Ω (Bits n)}
    {w : Nat → Bool} {st : Backend (User m) Ω P}

local notation "G" => Source.game (D.derived f)

theorem admissible_step (src : D.Sourced st.1.1) (pos : 0 < k)
    (u : Request (User m)) (b : Bool) :
    let y := ((G).call k ω st u (resulting u b)).reply
    Replace fill u y (reply fill a d u y) := by
  cases u with
  | compromise x =>
    let v := D.snapshot st.1.1 k x
    change Replace fill (.compromise x) (.inl (.snapshot v))
      (reply fill a d (.compromise x) (.inl (.snapshot v)))
    rw [reply]
    split
    · exact .keep _ _
    rename_i no
    have dark : VisibleRoute.lit v = false := Bool.eq_false_iff.mpr (fun h ↦ no (.inr h))
    have rep := VisibleRoute.repeated D st.1.1 x src dark
    have covered : Redact.cover fill 0 v.held = List.replicate v.held.length
        (D.initial st.1.1.seed x,fill) := by
      simp only [Redact.cover,List.take_zero,List.drop_zero,List.nil_append]
      conv =>
        lhs
        rw [show v.held = _ from rep]
      rw [List.map_replicate]
    rw [covered]
    exact .secret x v dark _ _ _ (VisibleRoute.held_pos D st.1.1 x pos) rep
  | _ => exact .keep _ _

theorem trace_admissible (src : D.Sourced st.1.1) (pos : 0 < k)
    (s : Strategy (User m) (Messages m P n)) :
    Admissible fill a d (trace (G) k ω w j st s).1 := by
  induction s generalizing d j st with
  | stop => exact True.intro
  | ask u next ih =>
    let e := (G).call k ω st u (resulting u (w j))
    have src' : D.Sourced e.state.1.1 := by
      dsimp only [e,resulting]
      rw [(D.derived_step f k ω st u (w j)).1]
      exact (D.call_progress k ω st u _).sourced src
    exact ⟨admissible_step (D := D) (f := f) (ω := ω) src pos u (w j),
      ih e.reply src'⟩

open Classical in
theorem count_execute (src : D.Sourced st.1.1) (pos : 0 < k)
    (ok : Balanced fill A) (p : Transcript (User m) → Prop) :
    (Finset.univ.filter (fun i ↦ p ((G).execute k ω w j st (adapt fill a d (A i))))).card =
      (Finset.univ.filter (fun i ↦ p ((G).execute k ω w j st (A i)))).card := by
  refine count_eq (fun i ↦ adapt fill a d (A i)) A
    (fun s ↦ p ((G).execute k ω w j st s)) (trace (G) k ω w j st) ?_ ?_
  · intro s _ y eq
    have same := (trace_agree (G) k ω w j st s y ((trace_iff (G) k ω w j st s y).mp eq)).2
    rw [same]
  intro s _
  have good : Admissible fill a d (trace (G) k ω w j st s).1 := trace_admissible src pos s
  let t := trace (G) k ω w j st s
  have reduce (B : Forest m P n r) :
      (Finset.univ.filter (fun i ↦ trace (G) k ω w j st (B i) = t)).card = count B t.1 t.2 :=
    congrArg Finset.card (Finset.filter_congr fun i _ ↦ trace_iff (G) k ω w j st s (B i))
  exact (reduce _).trans ((ok.equate good t.2).trans (reduce _).symm)

end Paths

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
