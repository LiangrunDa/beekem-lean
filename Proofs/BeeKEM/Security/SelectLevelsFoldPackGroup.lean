module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLeafAll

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

variable {m q n : Nat} {i : Slot q} {p r : Storage.Branch.Event m}
    {U : Finset (User m)} {G : Storage.Branch.Event m → ℝ} {δ : ℝ}
    {X : (Fin d → Bool) → Pick m q n}

abbrev Label (d : Nat) := Fin d → Bool

theorem count (d : Nat) : Fintype.card (Label d) = 2^d := by
  simp [Label]

instance : Finite (Pick m q n) :=
  Finite.of_injective (fun x ↦ (x.slot,x.tables,x.mask)) (by
    rintro ⟨i,A,C⟩ ⟨j,B,D⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    rfl)

def Opposed (U : Finset (User m)) (k : Nat) (i : Slot q) (p r : Storage.Branch.Event m) :=
  nonempty p → nonempty r → ∃ x ∉ U, ∃ j : Slot q, ∃ v : Bool,
    (∀ t, p t → literal k (i,x,j) t v) ∧ (∀ t, r t → literal k (i,x,j) t (!v))

def Group (U : Finset (User m)) (k : Nat) (i : Slot q) (p : Storage.Branch.Event m)
    (X : Label d → Pick m q n) :=
  (∀ l, (X l).slot = i ∧ ∀ t, (X l).scored k t → p t) ∧
    ∀ l l', l ≠ l' → Opposed U k i ((X l).scored k) ((X l').scored k)

theorem empty (U : Finset (User m)) (k : Nat) (i : Slot q) (p : Storage.Branch.Event m)
    (n d : Nat) : ∃ X : Label d → Pick m q n, Group U k i p X := by
  let y : Pick m q n := ⟨i,fun _ _ _ ↦ false,fun _ _ _ ↦ false⟩
  have no (t) (h : y.scored k t) : False := Bool.noConfusion (h.2 (i,0,0) true)
  exact ⟨fun _ ↦ y,fun _ ↦ ⟨rfl,fun t h ↦ (no t h).elim⟩,
    fun _ _ _ ⟨t,h⟩ ↦ (no t h).elim⟩

theorem Opposed.conflict (h : Opposed U k i p r) (B : Storage.Table m q)
    {t t' : Transcript (User m)} (l : p t) (f : r t') (a : Storage.Matches B k i t)
    (b : Storage.Matches B k i t') : False := by
  obtain ⟨x,_,j,v,h₁,h₂⟩ := h ⟨t,l⟩ ⟨t',f⟩
  specialize h₁ _ l
  specialize h₂ _ f
  cases v
  · exact Bool.noConfusion ((a.2 x j h₁).symm.trans (b.1 x j h₂))
  · exact Bool.noConfusion ((a.1 x j h₁).symm.trans (b.2 x j h₂))

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
