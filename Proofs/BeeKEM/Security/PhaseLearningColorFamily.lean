module

public import Proofs.BeeKEM.Security.PhaseLearningColorCriteria
public import Proofs.BeeKEM.Security.PhaseLearningJointSolvable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

open IdealSecret Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling)
open Pack.Labeling (Palette Limits Site Buckets)
open Neighborhood (Coord)
open Phase.Auto (Cuts)
open HeldOut (Trace)

variable {P : Nat → Suite} {bits m q h N B W : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

abbrev Fields (bits m q N W : Nat → Nat) :=
  ∀ z, Nat → Seeds bits q N z → Feature (m z) (q z) (W z)

abbrev Palettes (bits m q N B : Nat → Nat) :=
  ∀ z, Nat → Seeds bits q N z → Palette (m z) (q z) (B z)

abbrev Surveys (bits m q N B : Nat → Nat) :=
  ∀ z, Nat → Seeds bits q N z → Fin (B z) → Coord (m z) (q z)

def classified (D : Palettes bits m q N B) (pos : ∀ z, 0 < B z)
    (F : Fields bits m q N W) : Teach.Plans bits m q N B W :=
  fun z k d ↦ classify (D z k d) (pos z) (F z k d) k

def watched (D : Surveys bits m q N B) (F : Fields bits m q N W) :
    Teach.Plans bits m q N (fun z ↦ 2 ^ B z) W :=
  fun z k d ↦ signals (F z k d) (D z k d)

theorem replayed (z k : Nat) (d : Seeds bits q N z) :
    ∀ v ∈ scored k (outputs J hh K e f A z k d), Replayed v := by
  rintro _ ⟨_,⟨x,y⟩,b,rfl⟩
  exact Replayed.derived _ _ _ _ _ x y

theorem Solvable.of_palette {D : Palettes bits m q N B}
    {F : Fields bits m q N W} {pos : ∀ z, 0 < B z}
    (ok : ∀ z k, 1 ≤ k → ∀ d,
      let pool := scored k (outputs J hh K e f A z k d)
      Keeps (F z k d) pool ∧
        ∀ v ∈ pool, (D z k d).Fits (limits (F z k d) k v)) :
    Solvable J hh K e f A (classified D pos F) :=
  fun z k hk d ↦ by_palette (pos z) (ok z k hk d).1 (ok z k hk d).2

theorem Solvable.of_words {D : Palettes bits m q N B}
    {pos : ∀ z, 0 < B z}
    (book : ∀ z, Nat → Seeds bits q N z → Journal.Words (m z) (q z) (W z))
    (ok : ∀ z k, 1 ≤ k → ∀ d, ∀ v ∈ scored k (outputs J hh K e f A z k d),
      (book z k d).Listed v ∧ (D z k d).Fits (limits (book z k d).field k v)) :
    Solvable J hh K e f A
      (classified (W := fun z ↦ W z+1) D pos (fun z k d ↦ (book z k d).field)) := by
  intro z k hk d
  exact by_words (pos z) (book z k d) (replayed z k d)
    (fun v h ↦ (ok z k hk d v h).1) (fun v h ↦ (ok z k hk d v h).2)

theorem Solvable.of_signals {D : Surveys bits m q N B}
    {F : Fields bits m q N W}
    (ok : ∀ z k, 1 ≤ k → ∀ d,
      let pool := scored k (outputs J hh K e f A z k d)
      Keeps (F z k d) pool ∧ (cohort (F z k d) pool).Attentive k (D z k d) ∧
        ∀ v ∈ pool, Possible (q z) k v) :
    Solvable J hh K e f A (watched D F) := by
  intro z k hk d
  obtain ⟨keep,watch,good⟩ := ok z k hk d
  exact (signals_iff keep watch).mpr good

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
