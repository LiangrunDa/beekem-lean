module

public import Proofs.BeeKEM.PPT.Frontier.PathPropagate
public import Proofs.BeeKEM.PPT.Frontier.PathIntegral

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

open MeasureTheory
open Classical

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    {r : Nat} {fill : P.SK}

def fee (q : Nat) (ε : ℝ) := ((q:ℝ)+1)*ε

theorem rate_bound (D : Data (User m) Ω P n) (f : Transform Ω n)
    (μ : Measure (Coins Ω (Bits n))) [IsProbabilityMeasure μ]
    (A : Fin r → Ω → Game.Player (User m) (Messages m P n))
    (pos : 0 < k) (a : Nat) {ε : ℝ} (ne : 0 ≤ ε) (hr : 0 < r)
    (lim : ∀ i x, Game.QueryBound (A i x) q)
    (ok : ∀ ω : Coins Ω (Bits n), CloseActions fill
      (fun j ↦ A j ω.1 (((D.derived f).game.init k ω).2)) ε) :
    |mean (fun j ↦ diff fun b ↦ μ.real (D.derivedEvent f (A j) k b)) -
      mean (fun j ↦ diff fun b ↦ μ.real (D.derivedEvent f (fun x ↦ player fill a (A j x)) k b))| ≤
      fee q ε + fee q ε := by
  apply mean_diff_bound
  intro b
  apply mean_event_bound _ _ _ (fun _ ↦ D.derived_measurable ..) (fun _ ↦ D.derived_measurable ..)
  intro ω
  let p := fun t : Transcript (User m) ↦ @_root_.ite ℝ (Game.Accept k true t)
    (Classical.propDecidable _) 1 0
  have hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    unfold p
    split <;> simp
  have live : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0,hr⟩,Finset.mem_univ _⟩
  have le := propagate (D := D) (f := f) (ω := ω) (w := fun _ ↦ b) (j := 0)
    (st := ((D.derived f).game.init k ω).1) (a := a) (ok ω) ne pos (D.empty_sourced _)
    .start live live (fun i _ ↦ lim i _ _) p hp
  rw [avg,avg,Finset.card_univ,Fintype.card_fin] at le
  exact le

variable {h : Nat} [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable {ε : ℝ}

theorem tagged_bound (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (enc : P.DK → Bits n) (decode : Bits n → P.SK) (S : Sources P Unit)
    (A : Fin r → Derived.Tagged P n m q) (pos : 0 < k) (a : Nat) (ne : 0 ≤ ε) (hr : 0 < r)
    (lim : ∀ i ids, Game.QueryBound (A i ids) (q+1))
    (ok : ∀ ids y, CloseActions fill (fun j ↦ A j ids y) ε) :
    |mean (fun j ↦ diff (Derived.rate hh K e enc decode S (A j) k)) -
      mean (fun j ↦ diff (Derived.rate hh K e enc decode S
        (fun ids ↦ player fill a (A j ids)) k))| ≤ fee (q+1) ε + fee (q+1) ε :=
  rate_bound (generate m q h hh K e) (Derived.transform enc decode)
    (law (draws S m q h) (uniform n)) (fun j x ↦ A j (Derived.tags x)) pos a ne hr
    (fun i _ ↦ lim i _) (fun _ ↦ ok _ _)

theorem original_bound (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (S : Sources P Unit) (q : Nat) (A : Fin r → Player P n m) (pos : 0 < k) (a : Nat)
    (ne : 0 ≤ ε) (hr : 0 < r) (lim : ∀ i, Game.QueryBound (A i) (q+1))
    (ok : ∀ y, CloseActions fill (fun j ↦ A j y) ε) :
    |mean (fun j ↦ diff (Plain.rate (q := q) hh K e S (A j) k)) -
      mean (fun j ↦ diff (Plain.rate (q := q) hh K e S (player fill a (A j)) k))| ≤
      fee (q+1) ε + fee (q+1) ε := by
  have le := rate_bound (generate m q h hh K e) Data.unchanged
    (law (draws S m q h) (uniform n)) (fun j _ ↦ A j) pos a ne hr (fun i _ ↦ lim i)
    (fun _ ↦ ok _)
  unfold Data.derivedEvent at le
  simp only [Data.original] at le
  exact le

end Paths

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
