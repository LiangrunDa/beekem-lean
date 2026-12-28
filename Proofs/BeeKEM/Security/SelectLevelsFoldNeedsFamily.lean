module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNeedsFee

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

open OperationTrace (Locked Heavy errors flip middle)
open Cutoff (FlexGuess RawGuess Enforces scored)
open FinalTests (both negate)

variable {t : Transcript (User (m z))} {D : Library m q}

def family (D : Library m q) (z : Nat) : Fin (D.size z+1) → Storage.Table (m z) (q z) :=
  Fin.cases (fun _ _ ↦ false) (D.entry z)

noncomputable def combine (D : Library m q) (d : Target.Selectors m q) (pq : PolyBound q)
    (pL : PolyBound L) : Library m q where
  size z :=
    let n := D.size z + 1 + (D.size z + 1)
    n * n * FilterBook.count (q z) (L z)
  poly :=
    let plus := D.poly.add (PolyBound.const 1)
    let n := plus.add plus
    (n.mul n).mul (FilterBook.count_poly pq pL)
  entry z := OperationTrace.mix (OperationTrace.both (family D z)) (d z).2.2.1 (L z)

def locked (d : Target.Selectors m q) : PublicEvent m := fun z k t ↦
  Locked (height (expanded m q) z) k (d z).2.2.1 t

def forced (d : Target.Selectors m q) : PublicEvent m := fun z k t ↦
  scored d z k t ∧ locked d z k t

def spare (D : Library m q) (d : Target.Selectors m q) : PublicEvent m := fun z k t ↦
  missed D d z k t ∧ ¬ locked d z k t

def large (D : Library m q) (d : Target.Selectors m q) (L : Nat → Nat) : PublicEvent m :=
  fun z k t ↦ scored d z k t ∧ ¬ locked d z k t ∧
    Heavy (OperationTrace.both (family D z)) (height (expanded m q) z) (L z) k (d z).2.2.1 t

theorem forced_missed (D : Library m q) (bad : forced d z k t) : missed D d z k t :=
  ⟨bad.1,fun ⟨_,yes⟩ ↦ yes.opened (Varying.positive _ _) bad.2⟩

theorem disjoint (x : spare D d z k t) : ¬ forced d z k t := fun bad ↦ x.2 bad.2

theorem decompose (D : Library m q) (d : Target.Selectors m q) (z k : Nat) :
    missed D d z k = fun t ↦ forced d z k t ∨ spare D d z k t := by
  funext t
  apply propext
  refine ⟨fun yes ↦ or_iff_not_imp_right.mpr fun no ↦ ⟨yes.1,?_⟩,?_⟩
  · exact Classical.byContradiction fun clear ↦ no ⟨yes,clear⟩
  exact fun yes ↦ yes.elim (forced_missed D) And.left

theorem expensive {pq : PolyBound q} {pL : PolyBound L} (log : Timing.Actual t.dag t.log)
    (ok : spare (combine D d pq pL) d z k t) : large D d L z k t :=
  ⟨ok.1.1,ok.2,OperationTrace.expensive (Varying.positive _ _) log ok.1.1 ok.2 ok.1.2⟩

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
