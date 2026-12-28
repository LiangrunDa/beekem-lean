module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTransferKI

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

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

open Pinned.Ancestry (audit)
open OperationTrace (Safe)

namespace Direct

namespace Multiple

open OperationTrace.Multiple (All)
open Phase.Private.Window
variable {D : Library m q} {t : Transcript (User (m z))}

open OperationTrace (Locked Heavy middle)

def hard (m q : Nat → Nat) : Many.Test m q := fun z k i t ↦
  Locked (height (expanded m q) z) k i t

def obstruction (D : Library m q) (L : Nat → Nat) : Many.Test m q := fun z k i t ↦
  hard m q z k i t ∨ Heavy (OperationTrace.both (family D z))
    (height (expanded m q) z) (L z) k i t

noncomputable def merge (D : Library m q) (pq : PolyBound q) (pL : PolyBound L) :
    Library m q where
  size z :=
    let n := D.size z + 1 + (D.size z + 1)
    (q z + 1) * (n * n * FilterBook.count (q z) (L z))
  poly :=
    let plus := D.poly.add (PolyBound.const 1)
    let n := plus.add plus
    (pq.add (PolyBound.const 1)).mul ((n.mul n).mul (FilterBook.count_poly pq pL))
  entry z a :=
    let b := finProdFinEquiv.symm a
    OperationTrace.mix (OperationTrace.both (family D z)) b.1 (L z) b.2

theorem merge_includes (D : Library m q) (pq : PolyBound q) (pL : PolyBound L) :
    Includes (merge D pq pL) (obstruction D L) := by
  rintro z k _ t log ⟨i,hit,no⟩
  refine ⟨i,hit,or_iff_not_imp_left.mpr fun clear ↦
    OperationTrace.expensive (Varying.positive _ _) log hit clear ?_⟩
  rintro ⟨j,yes⟩
  exact no ⟨finProdFinEquiv (i,j),by simpa only [merge,Equiv.symm_apply_apply] using yes⟩

theorem short_includes (pq : PolyBound q) (few : PolyBound (fun z ↦ middle (q z))) :
    Includes (merge (Cutoff.blank m q) pq few) (hard m q) := by
  intro z k cap t log no
  obtain ⟨i,hit,bad⟩ := merge_includes (Cutoff.blank m q) pq few cap log no
  refine ⟨i,hit,?_⟩
  by_contra clear
  have high := (bad.resolve_left clear).cost log hit clear 0
  exact high.not_ge (OperationTrace.below (Nat.le_of_lt_succ i.isLt)
    (OperationTrace.clean_flip log hit clear _))

end Multiple

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
