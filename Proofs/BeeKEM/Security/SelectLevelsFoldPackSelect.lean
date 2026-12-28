module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPackBest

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

variable {H : Exempt m} {X : Trial m q N d}

theorem select (F : Score m) (add : ∀ z k, Additive (F z k)) (D : Library m q)
    (u : Test m q) (R d : Nat) (H : Exempt m) (size : ∀ z, (H z).card ≤ R) :
    ∃ X : Trial m q (width D R d) d, Fits X H u ∧
      ∀ z k, 1 ≤ k → k ≤ q z+2 → Clear F D u R d (fun z _ ↦ rate X F z) z k := by
  choose w pos cap i v B ok high using best F H u (width D R d) d
  let X : Trial m q (width D R d) d := ⟨⟨w,pos,cap⟩,i,v,fun l z ↦ B z l⟩
  refine ⟨X,ok,?_⟩
  intro z k hk le j a tall
  have nonneg : 0 ≤ rate X F z := nn
  unfold Tall at tall
  obtain ⟨Y,group,big⟩ := extract (add z k) nonneg (size z) tall
  exact ((lt_value nonneg).mpr big).not_ge (high z k hk le j a Y group)

def Small (F : Score m) (H : Exempt m) (u : Test m q) (N : Nat → Nat) (d : Nat) :=
  ∀ X : Trial m q N d, Fits X H u → Negligible fun z ↦ ENNReal.ofReal (rate X F z)

theorem of_tiny (tiny : Tiny F q N) : Small F H u N d := by
  intro X _
  let l : Label d := fun _ ↦ false
  exact (tiny X.s (X.cell l)).mono fun _ ↦ ENNReal.ofReal_le_ofReal (le_abs l)

theorem change_live {m q : Nat} {g : Storage.Branch.Request m q} {p : Storage.Branch.Event m}
    {L M : Storage.Branch.Event m → Prop}
    (f : ∀ p, L p → M p) (h : Fork g k R L d p) : Fork g k R M d p := by
  induction d generalizing p with
  | zero => exact f _ h
  | succ d ih =>
    obtain ⟨i,fan⟩ := h
    refine ⟨i,fun s le ↦ ?_⟩
    obtain ⟨x,out,j,both⟩ := fan s le
    exact ⟨x,out,j,fun v ↦ ih (both v)⟩

theorem Small.absent (small : Small F H u (width D R d) d) (add : ∀ z k, Additive (F z k))
    (size : ∀ z, (H z).card ≤ R) : Absent F D u R d := by
  obtain ⟨X,ok,stop⟩ := select F add D u R d H size
  intro a
  obtain ⟨l,low⟩ := small X ok a
  refine ⟨max 1 l,?_⟩
  intro z hz k pos cap i v tall
  have nonneg : 0 ≤ rate X F z := nn
  have bound : rate X F z ≤ threshold a z k := by
    rw [← abs_of_nonneg nonneg]
    exact le_threshold (by omega) (by rw [abs_of_nonneg nonneg]; exact low z (by omega))
  apply stop z k pos cap i v
  unfold Tall at tall ⊢
  refine change_live ?_ tall
  rintro p ⟨B,C,sub,gt⟩
  exact ⟨B,C,sub,bound.trans_lt gt⟩

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
