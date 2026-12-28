module

public import Proofs.BeeKEM.Security.PhaseLearningColorPrunePoint
public import Proofs.BeeKEM.Security.PhaseLearningColorCostScan
public import Proofs.BeeKEM.Security.PhaseLearningColorCostThin

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune

open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord value)
open Pack (Feature Labeling Online)
open Pack.Labeling (Palette Site Limits Buckets)
open HeldOut (Trace)
open Joint (limits)

variable {m q W k B d p : Nat} {F : Feature m q W} {pool : Set (Trace m)}

theorem feasible_scan (pos : 0 < B) :
    Feasible F k B pool ↔ ∃ rules : Fin B → Site m q → Bool,
      Points F (Palette.scan pos rules) k pool := by
  simp only [feasible_rules,Points,Palette.scan_iff]

namespace Points

theorem scan (pos : 0 < B) (rules : Fin B → Site m q → Bool) :
    Points F (Palette.scan pos rules) k pool ↔
      ∀ v ∈ pool, ∃ i, (limits F k v).Fits (rules i) := by
  simp only [Points,Palette.scan_iff]

theorem sparse (R : Nat) (base : Site m q → Bool) :
    Points F (Palette.sparse R base) k pool ↔
      ∀ v ∈ pool, Possible q k v ∧ ((limits F k v).errors base).length ≤ R := by
  simp only [Points,Palette.sparse_iff,Joint.sound_iff]

theorem near (R : Nat) (pos : 0 < p) (bank : Fin p → Site m q → Bool) :
    Points F (Palette.near R pos bank) k pool ↔
      ∀ v ∈ pool, Possible q k v ∧ ∃ i, ((limits F k v).errors (bank i)).length ≤ R := by
  simp only [Points,Palette.near_iff,Joint.sound_iff]

theorem buckets (pos : 0 < p) (bank : Fin p → Buckets m q d) :
    Points F (Buckets.bank pos bank) k pool ↔
      ∀ v ∈ pool, ∃ i, (bank i).Separated (limits F k v) := by
  simp only [Points,Buckets.bank_iff]

theorem thin (R : Nat) (D : Buckets m q d) :
    Points F (D.thin R) k pool ↔ ∀ v ∈ pool, D.Separated (limits F k v) ∧
      (Labeling.Thin.ids (D.marked (limits F k v))).length ≤ R := by
  simp only [Points,Buckets.thin_iff]

theorem book (R : Nat) (pos : 0 < p) (bank : Fin p → Buckets m q d) :
    Points F (Buckets.book R pos bank) k pool ↔
      ∀ v ∈ pool, ∃ i, (bank i).Separated (limits F k v) ∧
        (Labeling.Thin.ids ((bank i).marked (limits F k v))).length ≤ R := by
  simp only [Points,Buckets.book_iff]

end Points

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
