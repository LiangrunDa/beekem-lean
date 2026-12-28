module

public import Proofs.BeeKEM.Security.SelectLevelsHeightJoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Groups

variable {L : Nat} (part : Partition m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

open Links

variable {H : Nat} (hH : 0 < H) (F : Transform (Slot q → P.PK) n)

def possible (r : Fin L) (X : Finset (Address m q H)) (a : Address m q H)
    (t : Bool → Transcript (User m)) : Prop :=
  ∃ b, Screen.Accept k i.val (t b) ∧ part i (t b) = r ∧
    ∃ same : HeaderLog.Equality m q H, Equivalence (fun u v ↦ same u v = true) ∧
      trapped X a (Evidence.observe k (t b) same)

def Robust (δ : ℝ≥0∞) : Prop :=
  ∀ r : Fin L, ∀ X : Finset (Address m q H), Links.root hH i ∈ X →
    ∃ a ∈ X, Height.pairLaw hh K e S k A F (fun _ ↦ possible part k i r X a) ≤ δ

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem robust_iff (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (queries : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) ≤ h)
    (upper : Nat.clog 2 (q+2) ≤ H) (δ : ℝ≥0∞) :
    Robust part hh K e k A i S hH F δ ↔
      Released part hH K e (F ∘ Derived.tags) k A i S Labels.all δ := by
  unfold Robust
  simp only [Height.pair_eq hh K e S k A F _ independent queries room hH upper]
  rfl

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
