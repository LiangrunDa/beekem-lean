module

public import Proofs.BeeKEM.Security.SelectLevelsFilterRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Finset
open Reserve (Covers Protects Policy skip tip)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
    (L : Nat)

noncomputable def rest :=
  diff (Groups.publicRate hh K e f k A S (Heavy L k i))

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
variable {a : Target.Choice m q}

theorem difference (before : ∀ tags, Target.Before a (A tags))
    (lim : ∀ tags, Game.QueryBound (A tags) (q+1)) :
    let D := generate m q h hh K e
    let μ := law (draws S m q h) (uniform n)
    let B := fun x : Draw P m q h ↦ A (Derived.tags x)
    diff (fun b ↦ μ.real (D.derivedEvent f B k b)) - rest hh K e f k A a.2.2.1 S L =
      ∑ d : Fin (count q L), diff (fun b ↦ μ.real (event D f B k b a.2.2.1 d)) := by
  intro D μ B
  let j := a.2.2.1
  let R := Groups.publicRate hh K e f k A S
  have eq (b : Bool) : R (Heavy L k j) b = R (Screen.Accept k j.val) b -
      ∑ d : Fin (count q L), μ.real (event D f B k b j d) := by
    rw [← mass _ _ _ _ _ _ _ L]
    exact Groups.public_sdiff hh K e f k A S (w := Light L k j) (fun _ h ↦ h.1)
      (fun t ↦ by simp only [Heavy,Light,← not_le]; tauto) b
  have main := Groups.target_score hh K e f k A j S ⟨a,rfl,before⟩ lim
  refine Eq.trans (congrArg (· - rest hh K e f k A j S L) main) ?_
  change diff (R (Screen.Accept k j.val)) - diff (R (Heavy L k j)) =
    ∑ d : Fin (count q L), diff (fun b ↦ μ.real (event D f B k b j d))
  simp only [diff,eq,Finset.sum_sub_distrib]
  ring
theorem flex_sum (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (A : Derived.Tagged P n m q) (before : ∀ ids, Target.Before a (A ids))
    (lim : ∀ ids, Game.QueryBound (A ids) (q+1)) :
    diff (Derived.rate hh K e enc decode S A k) -
      rest hh K e (Derived.transform enc decode) k A a.2.2.1 S L =
    ∑ d : Fin (count q L), diff (Derived.rate hh K e enc decode S
      (fun ids ↦ part k a.2.2.1 d (A ids)) k) :=
  difference hh K e (Derived.transform enc decode) k A S L before lim

theorem raw_sum (A : Veil.Player (User m) P n) (before : Target.Before a A)
    (lim : Game.QueryBound A (q+1)) :
    diff (Plain.rate (q := q) hh K e S A k) -
      rest hh K e Data.unchanged k (fun _ ↦ A) a.2.2.1 S L =
    ∑ d : Fin (count q L), diff (Plain.rate (q := q) hh K e S (part k a.2.2.1 d A) k) := by
  have eq := difference hh K e Data.unchanged k (fun _ ↦ A) S L
    (fun _ ↦ before) (fun _ ↦ lim)
  unfold event Data.derivedEvent at eq
  simp only [Data.original] at eq
  exact eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook
