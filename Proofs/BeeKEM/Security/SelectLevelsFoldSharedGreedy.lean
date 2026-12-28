module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSharedSide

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

def here (s : Schedule q) (I : Location q) (v : Test m q) : Test m q :=
  fun z k i t ↦ k = s.win z ∧ i = I z ∧ v z k i t

theorem fits_here (ok : Fits X H v) : Fits X H (here X.s X.slot v) := by
  intro z
  refine ⟨?_,(ok z).2⟩
  intro l
  refine ⟨((ok z).1 l).1,fun t h ↦ ?_⟩
  obtain ⟨log,hit,yes⟩ := ((ok z).1 l).2 t h
  exact ⟨log,hit,rfl,rfl,yes⟩

def extra (m q L : Nat → Nat) (b z : Nat) :=
  (2 * (L z * z^b) + 1) * Storage.width (m z) (q z) b

theorem greedy (C : Covers D u) (pm : PolyBound m) (pq : PolyBound q)
    (W : Law m) (b : Nat) (pl : PolyBound L) (s : Schedule q) (I : Location q) :
    ∃ (E : Library m q) (v : Test m q),
      E.size = (fun z ↦ D.size z + extra m q L b z) ∧ Covers E v ∧
      (∀ z k i t, here s I v z k i t → u z k i t) ∧ Thin W (here s I v) b L := by
  let n z := L z * z^b
  let w z := 2*n z+1
  have pw : PolyBound w :=
    ((PolyBound.const 2).mul (pl.mul (Limit.power b))).add (PolyBound.const 1)
  choose A ok using fun z ↦ (W z (s.win z)).exhaust (Screen.Accept (s.win z) (I z).val)
    (near (m := m) (q := q) b z (s.win z) (I z)) (n z)
  let E : Library m q := ⟨w,pw,A⟩
  refine ⟨Isolated.combine D E pm pq b,_,rfl,Isolated.both C pm pq E b,fun _ _ _ _ h ↦ h.2.2.1,?_⟩
  intro z k _ i B
  by_cases eq : k = s.win z ∧ i = I z
  · obtain ⟨hw,hi⟩ := eq
    subst k i
    have low := ok z B
    simp only [n,Nat.cast_mul,Nat.cast_pow] at low
    refine le_trans ?_ low
    refine mul_le_mul_right ((W z _).mono ?_) _
    rintro t ⟨⟨_,hit,_,_,_,miss⟩,close⟩
    exact ⟨⟨hit,miss⟩,close⟩
  refine le_trans (mul_le_mul_right ((W z k).mono (r := fun _ ↦ False) ?_) _) ?_
  · exact fun _ h ↦ eq ⟨h.1.2.2.1,h.1.2.2.2.1⟩
  rw [(W z k).empty,mul_zero]
  exact zero_le

end Shared

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
