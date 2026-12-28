module

public import Proofs.BeeKEM.Security.SelectLevelsPressure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

abbrev Labels (Ω : Type) (m q h : Nat) :=
  Ω → Transcript (User m) → HeaderLog.Equality m q h → Prop

namespace Labels

def actual : Labels (Draw P m q h) m q h :=
  fun x _ same ↦ same = HeaderLog.equalities (table x)

def all {Ω : Type} : Labels Ω m q h :=
  fun _ _ same ↦ Equivalence (fun a b ↦ same a b = true)

def distinct {Ω : Type} : Labels Ω m q h :=
  fun _ _ same ↦ same = Evidence.separate m q h

theorem allows (x : Draw P m q h) (t : Transcript (User m)) :
    all x t (HeaderLog.equalities (table x)) := by
  simp only [all,HeaderLog.equalities,decide_eq_true_eq]
  exact ⟨fun _ ↦ rfl,Eq.symm,Eq.trans⟩

end Labels

namespace Groups

variable {L : Nat} (part : Partition m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

open Links

local notation "ν" => law (draws S m q h) (uniform n)
local notation "θ" => critical part hh K e f k A i S

local notation "C" => marginal part hh K e f k A i S

local notation "D" => generate m q h hh K e
local notation "B" => (fun x : Draw P m q h ↦ A (Derived.tags x))

variable (R : Labels (Draw P m q h) m q h)

def labelEvent (r : Fin L) (p : Evidence m q h → Prop) : Set (Trial P n m q h) :=
  {w | ∃ b, let t := Endpoint.run D f B k b w;
             Screen.Accept k i.val t ∧ part i t = r ∧
             ∃ same, R w.1 t same ∧ p (Evidence.observe k t same)}

noncomputable def labelCost (r : Fin L) (p : Evidence m q h → Prop) :=
  ν (labelEvent part hh K e f k A i R r p)

noncomputable def labelCheck (r : Fin L) (δ : ℝ≥0∞) : Criterion m q h where
  accepts p := labelCost part hh K e f k A i S R r (fun E ↦ ¬ p E) ≤ δ
  yes p yes := by
    have empty : labelEvent part hh K e f k A i R r (fun E ↦ ¬ p E) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_,_,_,_,_,no⟩ ↦ no (yes _)
    rw [labelCost,empty,measure_empty]
    exact bot_le
  mono imp ok := by
    refine le_trans (measure_mono ?_) ok
    rintro w ⟨b,hit,tag,same,hR,no⟩
    exact ⟨b,hit,tag,same,hR,fun h ↦ no (imp _ h)⟩

theorem high_label (r : Fin L) (δ : ℝ≥0∞) (p : Evidence m q h → Prop) :
    High (labelCheck part hh K e f k A i S R r δ) p ↔
      δ < labelCost part hh K e f k A i S R r p := by
  simp only [High,labelCheck,not_not,not_le]

theorem distinct_cost (r : Fin L) (p : Evidence m q h → Prop) :
    labelCost part hh K e f k A i S Labels.distinct r p =
      publicCost part hh K e f k A i S r p := by
  simp only [labelCost,labelEvent,Labels.distinct,publicCost,onLogs,publicEvent,Evidence.byLog,
    exists_eq_left]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem label_measurable (r : Fin L) (p : Evidence m q h → Prop) :
    MeasurableSet (labelEvent part hh K e f k A i R r p) := by
  unfold labelEvent
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro b
  exact Endpoint.measurable D f B k (fun x t ↦ Screen.Accept k i.val t ∧ part i t = r ∧
    ∃ same, R x t same ∧ p (Evidence.observe k t same)) b

open Phase.Private.Single
variable (locked : ∃ d : Target.Choice m q, i = d.2.2.1 ∧ ∀ tags, Target.Before d (A tags))
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
include locked limit

theorem actual_cost (r : Fin L) (p : Evidence m q h → Prop) :
    labelCost part hh K e f k A i S Labels.actual r p =
      ν (occurrences part hh K e f k A i r p) := by
  obtain ⟨d,rfl,before⟩ := locked
  simp only [labelCost,labelEvent,Labels.actual,exists_eq_left]
  exact Endpoint.paired D f B k d (fun _ ↦ before _) (fun _ ↦ limit _) (draws S m q h)
    (fun x t ↦ ∃ b, Screen.Accept k d.2.2.1.val (t b) ∧ part d.2.2.1 (t b) = r ∧
      p (Evidence.observe k (t b) (HeaderLog.equalities (table x))))

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
