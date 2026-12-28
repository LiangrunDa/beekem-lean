module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSharedSize

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Many

open Storage.Many (Safe Fixed All)
open Phase.Private.Window
variable {D : Library m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Storage (defects)
open Limit (Near)

variable {t : Transcript (User (m z))} {i : Slot (q z)} {b : Nat}

namespace Trees

open Storage.Branch (Request Word Fork)
open Attention (Law)
variable {p : PublicEvent m} {u : Test m q} {W : Law m} {R d : Nat}

namespace Signed

open Storage.Branch.Cells (Positive oriented)
variable {F : Score m} {sgn : Bool} {τ : Nat → Nat → ℝ}

namespace Leaf

variable {N : Nat → Nat}

namespace Pack

open Storage.Branch (literal focus nonempty)
open Finset (univ mem_univ univ_nonempty)

namespace Column

open Isolated (near far)
open Cutoff (vote)

namespace Shared

open Storage.Branch.Cells (initial)
open Pinned (Schedule)
variable {H : Exempt m} {X : Trial m q N d} {E : Library m q} {v : Test m q}

variable {I : Location q} {J : Regions m d} {V : Label d → Law m}

variable {c : Target.Selectors m q}

open Storage.Branch.Cells.Local (nodes leaves)
variable {w : Nat → Bool}

theorem peak (F : Score m) (H : Exempt m) (u : Test m q) (N : Nat → Nat) (d z k : Nat)
    (i : Slot (q z)) (w : Bool) :
    ∃ X : Label d → Pick (m z) (q z) (N z),
      Group (H z) k i (slice u z k i) X ∧
        ∀ Y : Label d → Pick (m z) (q z) (N z), Group (H z) k i (slice u z k i) Y →
          value k (F z k) w Y ≤ value k (F z k) w X := by
  classical
  let := Fintype.ofFinite (Label d → Pick (m z) (q z) (N z))
  let ok := Group (n := N z) (d := d) (H z) k i (slice u z k i)
  obtain ⟨X,h⟩ := Pack.empty (H z) k i (slice u z k i) (N z) d
  obtain ⟨Y,mem,high⟩ := Finset.exists_max_image (univ.filter ok) (value k (F z k) w)
    ⟨X,Finset.mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨Y,(Finset.mem_filter.mp mem).2,fun T yes ↦ high T (Finset.mem_filter.mpr ⟨mem_univ _,yes⟩)⟩

theorem bound (F : Score m) (add : ∀ z k, Additive (F z k)) (C : Covers D u)
    (pm : PolyBound m) (pq : PolyBound q) (R d : Nat) (H : Exempt m)
    (size : ∀ z, (H z).card ≤ R) (s : Schedule q) (I : Location q) (w : Nat → Bool) :
    ∃ (E : Library m q) (Y : Label d → Plan m q (widthAt D R d)),
      E.size = widthAt D R d ∧ Fits ⟨s,I,w,Y⟩ H u ∧
      ∀ z, Storage.Branch.Cells.oriented (w z) (F z (s.win z)) (initial (E.entry z) (s.win z) (I z)) ≤
        leaves (m z) (q z) d * rate ⟨s,I,w,Y⟩ F z := by
  choose Y good high using fun z ↦ peak F H u (widthAt D R d) d z (s.win z) (I z) (w z)
  let X : Trial m q (widthAt D R d) d := ⟨s,I,w,fun l z ↦ Y z l⟩
  have stop (z : Nat) : ¬ Fork (Storage.Branch.focus (I z)) (s.win z) R
      (Positive (F z (s.win z)) (w z) (widthAt D R d z) (s.win z) (I z) (rate X F z))
      d (slice u z (s.win z) (I z)) := by
    intro tree
    have nonneg : 0 ≤ rate X F z := nn
    obtain ⟨Z,ok,big⟩ := extract (add z (s.win z)) nonneg (size z) tree
    exact ((lt_value nonneg).mpr big).not_ge (high z Z ok)
  choose A low using fun z ↦ Storage.Branch.Cells.Local.bound (add z (s.win z))
    (show 0 ≤ rate X F z from nn) (stop z)
  exact ⟨enlarge D pm pq R A,X.cell,rfl,good,fun z ↦
    low z _ (fun _ ↦ avoid D pm pq R A C (s.cap z))⟩

end Shared

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
