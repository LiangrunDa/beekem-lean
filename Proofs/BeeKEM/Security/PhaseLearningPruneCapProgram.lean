module

public import Proofs.BeeKEM.Security.PhaseLearningPruneCapReplay
public import Proofs.BeeKEM.Security.CommonKeyedTests

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Cap

open IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Keyed (Policy)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

variable {P : Suite} {m q h n Q B : Nat}

theorem valid_iff (k : Nat) (use : Common.Access m) (M : Mask m q)
    {v : Trace m} (len : v.log.length ≤ Q) :
    ValidMask use k v M ↔ ValidMask use (cap Q k) v M := by
  simp only [ValidMask,wallet_iff k M len]

theorem fits_eq (k : Nat) (use : Common.Access m) {v : Trace m} (len : v.log.length ≤ Q)
    (M : Mask m q) : Common.fits use k v M = Common.fits use (cap Q k) v M :=
  Bool.eq_iff_iff.mpr (by rw [Common.fits_iff,Common.fits_iff,valid_iff k use M len])

theorem cells_eq (F : Policy.Family P m q h B) (k : Nat) (p : Bool)
    (r : Fin (Pack.Keyed.Size m q B)) (tags : Wide.Slot q → P.PK) (T : Table P m q h)
    {v : Trace m} (len : v.log.length ≤ Q) :
    (Policy.cells F k p r tags T).test v =
      (Policy.cells F (cap Q k) p r tags T).test v := by
  have ok : ((F tags).design T k).ok v = ((F tags).design T (cap Q k)).ok v := by
    apply Bool.eq_iff_iff.mpr
    rw [Policy.ok, Policy.ok]
    exact exists_congr fun _ ↦ valid_iff k _ _ len
  have chosen : ((F tags).design T k).choose v r =
      ((F tags).design T (cap Q k)).choose v r := by
    simp only [Policy.design,Pack.RowPlan.first,Common.Menu.pick,fits_eq k _ len]
    rfl
  cases p
  · simp only [Policy.cells,Bool.false_eq_true,↓reduceIte,Common.cell,verdict_eq k len,ok,chosen]
  · simp only [Policy.cells,↓reduceIte,Mass.probe,ok,chosen]

section Simulation

variable (F : Policy.Family P m q h B) (hh : 0 < h) (g : MapKey P n)
    (fill : P.SK) (k : Nat) {A : Derived.Tagged P n m q} (pad : Bits n)
    (lim : ∀ a, Game.QueryBound (A a) Q)

include lim

theorem next_eq : Policy.next F hh g fill k A pad =
    Policy.next F hh g fill (cap Q k) A pad := by
  funext j b i v a c
  cases c with
  | inl => rfl
  | inr s => simp only [Policy.next, transcript_eq k _ hh g fill pad j b v lim]

theorem locate_eq (e : P.SK ↪ Bits n) : Policy.locate F hh g fill k A pad e =
    Policy.locate F hh g fill (cap Q k) A pad e := by
  unfold Policy.locate Policy.search
  rw [next_eq F hh g fill k pad lim]

theorem active_eq (p : Bool) :
    Pack.Keyed.active Pack.Keyed.mask (Policy.cells F k p) k hh g fill A pad =
      Pack.Keyed.active Pack.Keyed.mask (Policy.cells F (cap Q k) p) (cap Q k) hh g fill A pad := by
  funext j b r v
  let T := Pack.Keyed.view (Pack.Keyed.mask r) j v
  let replay := fun l ↦ Pack.transcript (Pack.Keyed.mask r) hh g fill l A pad j b v
  have showAt (l : Nat) :
      Pack.Keyed.active Pack.Keyed.mask (Policy.cells F l p) l hh g fill A pad j b r v =
        if (Pack.Keyed.mask r).row j then (Policy.cells F l p r v.tags T).test (replay l)
        else false := by
    let c := Policy.cells F l p r v.tags T
    change (if c.mask.row j then c.test (Pack.transcript c.mask hh g fill l A pad j b v)
      else false) = _
    rw [show c.mask = Pack.Keyed.mask r from Policy.cells_mask ..]
  rw [showAt,showAt,show replay k = replay (cap Q k) from
    transcript_eq k _ hh g fill pad j b v lim]
  exact congrArg (fun z ↦ if (Pack.Keyed.mask r).row j then z else false)
    (cells_eq F k p r v.tags T (transcript_length (cap Q k) _ hh g fill pad j b v lim))

end Simulation

theorem original_eq (D : Policy P m q h B) (hh : 0 < h) (fill : P.SK)
    (k : Nat) (pad : Bits n) (e : P.SK ↪ Bits n) {A : Wide.Player P n m}
    (lim : Game.QueryBound A Q) (p : Bool) :
    D.original hh fill k pad e A p = D.original hh fill (cap Q k) pad e A p := by
  let F := fun _ : Wide.Slot q → P.PK ↦ D
  let a : Derived.Tagged P n m q := fun _ ↦ if p then Mass.track A else A
  have bound (x) : Game.QueryBound (a x) Q := by
    cases p
    · exact lim
    · exact Mass.queries lim
  unfold Policy.original Pack.Keyed.original
  dsimp only
  rw [locate_eq F hh (Select.plain e) fill k pad bound e,
    active_eq F hh (Select.plain e) fill k pad bound p]

theorem exported_eq (F : Policy.Family P m q h B) (hh : 0 < h) (fill : P.SK)
    (k : Nat) (pad : Bits n) (e : P.SK ↪ Bits n) (enc : P.DK → Bits n)
    {A : Derived.Tagged P n m q} (lim : ∀ a, Game.QueryBound (A a) Q) (p : Bool) :
    Policy.exported F hh fill k pad e enc A p =
      Policy.exported F hh fill (cap Q k) pad e enc A p := by
  let a := if p then Mass.tracked A else A
  have bound (x) : Game.QueryBound (a x) Q := by
    cases p
    · exact lim x
    · exact Mass.queries (lim x)
  unfold Policy.exported Pack.Keyed.exported
  dsimp only
  rw [locate_eq F hh (Select.derived enc) fill k pad bound e,
    active_eq F hh (Select.derived enc) fill k pad bound p]

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Cap
