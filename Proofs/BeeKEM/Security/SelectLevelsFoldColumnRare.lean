module

public import Proofs.BeeKEM.Security.SelectLevelsFoldColumnThin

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

variable {H : Exempt m} {X : Trial m q N d} {E : Library m q} {v : Test m q}

abbrev Location (q : Nat → Nat) := ∀ z, Slot (q z)
abbrev Regions (m : Nat → Nat) (d : Nat) := ∀ z, Label d → Storage.Branch.Event (m z)

def Fixed (H : Exempt m) (s : Schedule q) (I : Location q) (J : Regions m d) (u : Test m q) :=
  (∀ z l t, J z l t → slice u z (s.win z) (I z) t) ∧
  ∀ z l r, l ≠ r → Opposed (H z) (s.win z) (I z) (J z l) (J z r)

def require (I : Location q) (J : Regions m d) (l : Label d) : Test m q :=
  fun z _ i t ↦ i = I z ∧ J z l t

def touch (s : Schedule q) (I : Location q) (b z : Nat) (B : Storage.Table (m z) (q z))
    (t : Transcript (User (m z))) :=
  t.guess = true ∧ near (m := m) (q := q) b z (s.win z) (I z) B t

abbrev Index (d n : Nat) := Label d × Fin (n+1)

def Rare (V : Label d → Law m) (s : Schedule q) (I : Location q) (b : Nat) (L : Nat → Nat) :=
  ∀ z, ∀ B : Index d (L z) → Storage.Table (m z) (q z), (z : ℝ≥0∞)^b *
    (∑ j, (V j.1 z (s.win z)).value (touch s I b z (B j))) ≤ 1

def amount (d : Nat) (L : Nat → Nat) (z : Nat) := 2^d * (L z+1)

theorem amount_poly (d : Nat) (pl : PolyBound L) : PolyBound (amount d L) :=
  (PolyBound.const _).mul (pl.add (PolyBound.const 1))

variable {I : Location q} {J : Regions m d} {V : Label d → Law m}

theorem rare_of_each
    (low : ∀ z l, ∀ B : Storage.Table (m z) (q z),
      (amount d L z : ℝ≥0∞) * (z : ℝ≥0∞)^b *
        (V l z (s.win z)).value (touch s I b z B) ≤ 1) :
    Rare V s I b L := by
  intro z B
  have pos : 0 < amount d L z := Nat.mul_pos (by positivity) (Nat.succ_pos _)
  apply (ENNReal.mul_le_mul_iff_right (a := (amount d L z : ℝ≥0∞))
    (by exact_mod_cast pos.ne') (ENNReal.natCast_ne_top _)).mp
  rw [mul_one,← mul_assoc,Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ ↦ low z j.1 (B j)).trans_eq ?_
  simp [Index,amount,Label]

def region (X : Trial m q N d) : Regions m d :=
  fun z l ↦ (X.cell l z).scored (X.s.win z)

theorem fixed (ok : Fits X H v) (sub : ∀ z k i t, v z k i t → u z k i t) :
    Fixed H X.s X.slot (region X) u := by
  refine ⟨?_,fun z ↦ (ok z).2⟩
  intro z l t h
  obtain ⟨log,hit,yes⟩ := ((ok z).1 l).2 t h
  exact ⟨log,hit,sub _ _ _ _ yes⟩

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
