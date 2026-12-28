module

public import Proofs.BeeKEM.Security.SelectLevelsPaired

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Evidence

def separate (m q h : Nat) : HeaderLog.Equality m q h := fun a b ↦ decide (a = b)

def byLog (q h k : Nat) (t : Transcript (User m)) : Evidence m q h :=
  observe k t (separate m q h)

theorem byLog_eq {tab : Table P m q h} (inj : Function.Injective tab)
    (k : Nat) (t : Transcript (User m)) :
    byLog q h k t = observe k t (HeaderLog.equalities tab) := by
  have eq : separate m q h = HeaderLog.equalities tab := by
    funext a b
    exact Bool.eq_iff_iff.mpr (by rw [HeaderLog.equalities_faithful]
                                  simp only [separate,decide_eq_true_eq,inj.eq_iff])
  rw [byLog,eq]

theorem byLog_unique {a b : Address m q h} {k : Nat} {t : Transcript (User m)}
    (e : Links.edge false (byLog q h k t) a b) : Links.edge true (byLog q h k t) a b := by
  let tab : Table (Header.labels (Address m q h)) m q h := id
  have inj : Function.Injective tab := Function.injective_id
  rw [byLog_eq inj] at e ⊢
  exact Links.strict_of_injective inj e

end Evidence

namespace Groups

variable {L : Nat} (part : Partition m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

local notation "D" => generate m q h hh K e
local notation "B" => (fun x : Draw P m q h ↦ A (Derived.tags x))

def publicEvent (r : Fin L) (p : Evidence m q h → Prop) (t : Bool → Transcript (User m)) : Prop :=
  ∃ b, Screen.Accept k i.val (t b) ∧ part i (t b) = r ∧ p (Evidence.byLog q h k (t b))

def onLogs (r : Fin L) (p : Evidence m q h → Prop) : Set (Trial P n m q h) :=
  {x | publicEvent part k i r p (fun b ↦ Endpoint.run D f B k b x)}

def viaCuts (r : Fin L) (p : Evidence m q h → Prop) : Set (Trial P n m q h) :=
  {x | publicEvent part k i r p (fun b ↦ outcome hh K e f k A i b x)}

theorem agree_of_injective (r : Fin L) (p : Evidence m q h → Prop)
    {x : Trial P n m q h} (inj : Function.Injective (table x.1)) :
    x ∈ viaCuts part hh K e f k A i r p ↔ x ∈ occurrences part hh K e f k A i r p := by
  simp only [viaCuts,publicEvent,occurrences,Set.mem_ofPred_eq,Evidence.byLog_eq inj]

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
local notation "ν" => law (draws S m q h) (uniform n)

noncomputable def publicCost (r : Fin L) (p : Evidence m q h → Prop) : ℝ≥0∞ :=
  ν (onLogs part hh K e f k A i r p)

noncomputable def publicCheck (r : Fin L) (δ : ℝ≥0∞) : Criterion m q h where
  accepts p := publicCost part hh K e f k A i S r (fun E ↦ ¬ p E) ≤ δ
  yes p yes := by
    have eq : onLogs part hh K e f k A i r (fun E ↦ ¬ p E) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_,_,_,no⟩ ↦ no (yes _)
    rw [publicCost,eq,measure_empty]
    exact bot_le
  mono imp ok := by
    refine le_trans (measure_mono ?_) ok
    rintro _ ⟨b,hit,label,no⟩
    exact ⟨b,hit,label,fun yes ↦ no (imp _ yes)⟩

theorem high_public (r : Fin L) (δ : ℝ≥0∞) (p : Evidence m q h → Prop) :
    Links.High (publicCheck part hh K e f k A i S r δ) p ↔ δ < publicCost part hh K e f k A i S r p := by
  simp only [Links.High,publicCheck,not_not,not_le]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

open Phase.Private.Single

theorem logs_measurable (r : Fin L) (p : Evidence m q h → Prop) :
    MeasurableSet (onLogs part hh K e f k A i r p) := by
  rw [onLogs]
  unfold publicEvent
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro b
  exact Endpoint.measurable D f B k
    (fun _ t ↦ Screen.Accept k i.val t ∧ part i t = r ∧ p (Evidence.byLog q h k t)) b

theorem publicCost_eq (d : Target.Choice m q) (before : ∀ tags, Target.Before d (A tags))
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (r : Fin L) (p : Evidence m q h → Prop) :
    publicCost part hh K e f k A d.2.2.1 S r p = ν (viaCuts part hh K e f k A d.2.2.1 r p) :=
  Endpoint.paired D f B k d (fun _ ↦ before _) (fun _ ↦ limit _) (draws S m q h)
    (fun _ ↦ publicEvent part k d.2.2.1 r p)

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
