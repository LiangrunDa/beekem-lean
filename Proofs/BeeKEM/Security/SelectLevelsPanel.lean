module

public import Proofs.BeeKEM.Security.SelectLevelsFrequent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Groups

variable {L : Nat} (part : Partition m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

def install (h : Nat) (i : Slot q) (a : Bits (Advice.width m h L i)) : Groups m q L where
  part := part
  profile r :=
    let M := Advice.decode m h L i a r
    ⟨M.initial, fun j ↦ if j = i then h else M.keep j⟩

theorem install_deep (h : Nat) (i : Slot q) (a : Bits (Advice.width m h L i)) (r : Fin L) :
    h ≤ ((install part h i a).profile r).keep i := by
  simp [install]

theorem install_eq (F : Fin L → Profile m q) (r : Fin L) (deep : h ≤ (F r).keep i) :
    (install part h i (Advice.encode h i F)).profile r = Evidence.trim h i (F r) := by
  simp only [install, Advice.roundtrip]
  congr 1
  funext j
  by_cases eq : j = i
  · subst j
    simp [deep]
  · exact ite_eq_right eq

def clear (a : Bits (Advice.width m h L i)) : Set (Trial P n m q h) :=
  ((install part h i a).defect hh K e f k A i true ∪
   (install part h i a).defect hh K e f k A i false)ᶜ

theorem mem_clear (a : Bits (Advice.width m h L i)) (x : Trial P n m q h) :
    x ∈ clear part hh K e f k A i a ↔ ∀ b,
      let t := outcome hh K e f k A i b x
      Screen.Accept k i.val t →
        (Evidence.observe k t (HeaderLog.equalities (table x.1))).Valid
          ((install part h i a).profile (part i t)) := by
  simp only [clear, Set.mem_compl_iff, Set.mem_union, defect, Set.mem_ofPred_eq,
    install, Bool.forall_bool]
  tauto

def cluster {t : Nat} (x : Fin t → Trial P n m q h) (r : Fin L) : Set (Evidence m q h) :=
  {E | ∃ j b,
    let u := outcome hh K e f k A i b (x j)
    Screen.Accept k i.val u ∧ part i u = r ∧
      E = Evidence.observe k u (HeaderLog.equalities (table (x j).1))}

theorem fit_iff {t : Nat} (x : Fin t → Trial P n m q h) :
    (∃ a, ∀ j, x j ∈ clear part hh K e f k A i a) ↔
      ∀ r, Evidence.Joint (cluster part hh K e f k A i x r) i := by
  constructor
  · rintro ⟨a,ok⟩ r
    refine ⟨_,install_deep part h i a r,?_⟩
    rintro _ ⟨j,b,hit,rfl,rfl⟩
    exact (mem_clear part hh K e f k A i a _).mp (ok j) b hit
  intro all
  unfold Evidence.Joint at all
  choose F high valid using all
  refine ⟨Advice.encode h i F, fun j ↦ (mem_clear part hh K e f k A i _ _).mpr ?_⟩
  intro b u hit
  rw [install_eq part i F _ (high _)]
  exact (valid _ _ ⟨j,b,hit,rfl,rfl⟩).trim i

theorem clear_compl (a : Bits (Advice.width m h L i)) (b : Bool) :
    (install part h i a).defect hh K e f k A i b ⊆ (clear part hh K e f k A i a)ᶜ := by
  rw [clear,compl_compl]
  cases b
  · exact Set.subset_union_right
  · exact Set.subset_union_left

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem defect_measurable (G : Groups m q L) (b : Bool) :
    MeasurableSet (G.defect hh K e f k A i b) := by
  apply Past.measurableSet (j := FlexEnd.At.cut i b)
  intro x y eq
  simp only [defect, Set.mem_ofPred_eq, outcome, eq.1, ReadTree.cut_prefix eq.2]

theorem clear_measurable (a : Bits (Advice.width m h L i)) :
    MeasurableSet (clear part hh K e f k A i a) :=
  ((defect_measurable hh K e f k A i _ true).union
    (defect_measurable hh K e f k A i _ false)).compl

variable (S : Sources P Unit)

noncomputable def survey : Survey (Advice.width m h L i) where
  Space := Trial P n m q h
  μ := law (draws S m q h) (uniform n)
  good := clear part hh K e f k A i
  measurable := clear_measurable part hh K e f k A i

theorem common_iff {t : Nat} (x : Fin t → Trial P n m q h) :
    x ∈ (survey part hh K e f k A i S).common t ↔
      ∀ r, Family.CompatibleSets (cluster part hh K e f k A i x r) i := by
  exact ((survey part hh K e f k A i S).mem_common x).trans
    ((fit_iff part hh K e f k A i x).trans (forall_congr' fun _ ↦ Evidence.joint_iff i))

noncomputable def chosen : Groups m q L :=
  install part h i (survey part hh K e f k A i S).best

theorem chosen_deep (r : Fin L) : h ≤ ((chosen part hh K e f k A i S).profile r).keep i :=
  install_deep _ _ _ _ _

theorem defect_le (a : Bits (Advice.width m h L i)) (b : Bool) :
    (install part h i a).defectRate hh K e f k A i S b ≤
      (survey part hh K e f k A i S).risk a :=
  measureReal_mono (clear_compl part hh K e f k A i a b)

theorem chosen_loss (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h) :
    |diff ((chosen part hh K e f k A i S).missedRate hh K e f k A i S)| ≤
      (survey part hh K e f k A i S).risk (survey part hh K e f k A i S).best :=
  (missed_diff_le limit room).trans
    (max_le (defect_le _ _ _ _ _ _ _ _ _ _ true) (defect_le _ _ _ _ _ _ _ _ _ _ false))

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
