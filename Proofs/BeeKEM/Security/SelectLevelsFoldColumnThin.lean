module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPackAll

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

def Thin (W : Law m) (v : Test m q) (b : Nat) (L : Nat → Nat) :=
  ∀ z k, k ≤ q z+2 → ∀ (i : Slot (q z)) (B : Storage.Table (m z) (q z)),
    (L z : ℝ≥0∞) * (z : ℝ≥0∞)^b * (W z k).value
      (fun t ↦ slice v z k i t ∧ near (m := m) (q := q) b z k i B t) ≤ 1

theorem refine_book (C : Covers D u) (pm : PolyBound m) (pq : PolyBound q)
    (W : Law m) (b : Nat) (pl : PolyBound L) :
    ∃ (E : Library m q) (v : Test m q),
      Covers E v ∧ (∀ z k i t, v z k i t → u z k i t) ∧ Thin W v b L := by
  let n z := L z * z^b
  let w z := 2*n z+1
  have pw : PolyBound w :=
    ((PolyBound.const 2).mul (pl.mul (Limit.power b))).add (PolyBound.const 1)
  choose A ok using fun z k (i : Slot (q z)) ↦
    (W z k).exhaust (Screen.Accept k i.val) (near (m := m) (q := q) b z k i) (n z)
  let E : Library m q := {
    size := fun z ↦ (q z+3)*((q z+1)*w z)
    poly := (pq.add (PolyBound.const 3)).mul ((pq.add (PolyBound.const 1)).mul pw)
    entry := fun z a ↦
      let j : Fin (q z+3) × Fin ((q z+1)*w z) := finProdFinEquiv.symm a
      let l : Slot (q z) × Fin (w z) := finProdFinEquiv.symm j.2
      A z j.1.val l.1 l.2 }
  refine ⟨_,_,Isolated.both C pm pq E b,fun _ _ _ _ h ↦ h.1,?_⟩
  intro z k cap i B
  have low := ok z k i B
  simp only [n,Nat.cast_mul,Nat.cast_pow] at low
  refine le_trans ?_ low
  refine mul_le_mul_right ((W z k).mono ?_) _
  rintro t ⟨⟨_,hit,_,miss⟩,close⟩
  refine ⟨⟨hit,fun j ↦ ?_⟩,close⟩
  let v : Fin (q z+3) := ⟨k,Nat.lt_succ_of_le cap⟩
  simpa only [E,Equiv.symm_apply_apply,v] using
    miss (finProdFinEquiv (v,finProdFinEquiv (i,j)))

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
