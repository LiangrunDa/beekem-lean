module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPackValue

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

abbrev Exempt (m : Nat → Nat) := ∀ z : Nat, Finset (User (m z))

structure Trial (m q N : Nat → Nat) (d : Nat) where
  s : Schedule q
  slot : ∀ z, Slot (q z)
  sign : Nat → Bool
  cell : Label d → Plan m q N

variable {H : Exempt m} {X : Trial m q N d}

def Fits (X : Trial m q N d) (H : Exempt m) (u : Test m q) :=
  ∀ z, Group (H z) (X.s.win z) (X.slot z) (slice u z (X.s.win z) (X.slot z))
    (fun l ↦ X.cell l z)

noncomputable def rate (X : Trial m q N d) (F : Score m) (z : Nat) :=
  value (X.s.win z) (F z (X.s.win z)) (X.sign z) (fun l ↦ X.cell l z)

theorem best (F : Score m) (H : Exempt m) (u : Test m q) (N : Nat → Nat) (d z : Nat) :
    ∃ k, 1 ≤ k ∧ k ≤ q z+2 ∧ ∃ i v, ∃ X : Label d → Pick (m z) (q z) (N z),
      Group (H z) k i (slice u z k i) X ∧
      ∀ w, 1 ≤ w → w ≤ q z+2 → ∀ j a, ∀ Y : Label d → Pick (m z) (q z) (N z),
        Group (H z) w j (slice u z w j) Y →
          value w (F z w) a Y ≤ value k (F z k) v X := by
  classical
  let I := Fin (q z+3) × Slot (q z) × Bool × (Label d → Pick (m z) (q z) (N z))
  let := Fintype.ofFinite I
  let ok (x : I) := 1 ≤ x.1.val ∧
    Group (H z) x.1.val x.2.1 (slice u z x.1.val x.2.1) x.2.2.2
  let f (x : I) := value x.1.val (F z x.1.val) x.2.2.1 x.2.2.2
  have some : (univ.filter ok).Nonempty := by
    obtain ⟨X,h⟩ := empty (H z) 1 0 (slice u z 1 0) (N z) d
    exact ⟨(⟨1,by omega⟩,0,true,X),Finset.mem_filter.mpr ⟨mem_univ _,le_rfl,h⟩⟩
  obtain ⟨⟨k,i,v,X⟩,mem,high⟩ := Finset.exists_max_image _ f some
  obtain ⟨pos,good⟩ := (Finset.mem_filter.mp mem).2
  refine ⟨k.val,pos,by omega,i,v,X,good,fun w hw cap j a Y valid ↦ ?_⟩
  exact high (⟨w,by omega⟩,j,a,Y) (Finset.mem_filter.mpr ⟨mem_univ _,hw,valid⟩)

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
