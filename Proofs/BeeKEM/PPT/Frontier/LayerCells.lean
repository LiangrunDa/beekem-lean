module

public import Proofs.BeeKEM.PPT.Frontier.LayerAverage

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Meter (Place source)
open Live.Wide.Select.Levels.Meter
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open scoped ENNReal

namespace Layers

open Select.Meter (Classifier)
open Select.Meter.Actor (Code Tagged fixed select)
open Phase.Private (fix)
open Levels.Meter (perform perform_value verdictAt)

structure Schedule (m q h L t : Nat) where
  groups : Fin t → Wide.Slot q → Groups m q L
  classify : ∀ a i, Classifier (groups a i).part
  deep : ∀ a i r, h ≤ ((groups a i).profile r).keep i

abbrev Plans (m q h L r : Nat → Nat) :=
  ∀ z, Nat → Schedule (m z) (q z) (h z) (L z) (Phase.Private.count r z)

def rowCount (q L r : Nat → Nat) (z : Nat) := rows (Phase.Private.count r z) (q z) (L z)

namespace Schedule

variable {P : Suite} {n m q h t L : Nat} {σ : Type} (G : Schedule m q h L t)
    (hh : 0 < h) (enc : P.DK → Bits n) (e : P.SK ↪ Bits n)
    (fill : P.SK) (k : Nat) (A : Fin t → Tagged P m n q σ)
    (B : Fin t → Code P m n σ) (pad : Bits n)

def site (x : Fin (rows t q L)) (j : Wide.Slot q) : Place m q :=
  let (a,i,r) := splitRow x
  ((G.groups a i).profile r,j)

def flex (x : Fin (rows t q L)) (j : Wide.Slot q) (b : Bool) :=
  let (a,i,r) := splitRow x
  let Y := G.groups a i
  Levels.flexCell (Y.profile r) (judge Y.part k i r) hh fill k
    (select (A a)) pad i j (direction i j b) enc

def raw (x : Fin (rows t q L)) (j : Wide.Slot q) (b : Bool) :=
  let (a,i,r) := splitRow x
  let Y := G.groups a i
  Levels.rawCell (Y.profile r) (judge Y.part k i r) hh e fill k
    ((B a).player (q+1)) pad i j (direction i j b)

def flexSheet : FlexSheet P n m q h (rows t q L) where
  site := G.site
  cell := G.flex hh enc fill k A pad
  device x b :=
    let v := (finProdFinEquiv.symm x : Fin (rows t q L) × Wide.Slot q)
    let a := (splitRow v.1).1
    let i := (splitRow v.1).2.1
    let r := (splitRow v.1).2.2
    let j := v.2
    { run := fun ps w pk vs out ↦
        let cache := Cost.Path.table fun l ↦ (⟨enc (out l),4⟩ : Cost.Tick _)
        let run := perform ((G.groups a i).profile r) (verdictAt (G.classify a i) k i r)
          hh (derived enc) fill k (A a) pad i j (direction i j b) ps w pk vs cache.value
        ⟨run.value,run.steps + cache.steps + 8⟩
      correct := by
        intro ps w pk vs out
        simp only [Cost.Path.table_value,perform_value]
        rfl }

def rawSheet : RawSheet P n m q h (rows t q L) where
  site := G.site
  cell := G.raw hh e fill k B pad
  device x b :=
    let v := (finProdFinEquiv.symm x : Fin (rows t q L) × Wide.Slot q)
    let a := (splitRow v.1).1
    let i := (splitRow v.1).2.1
    let r := (splitRow v.1).2.2
    let j := v.2
    { run := fun ps w vs out ↦
        perform ((G.groups a i).profile r) (verdictAt (G.classify a i) k i r)
          hh (plain e) fill k (fixed q (B a)) pad i j (direction i j b)
          ps w (Derived.tags w.1.1.1 j) vs out
      correct := fun ps w vs out ↦ perform_value _ _ _ _ _ _ _ _ _ _ _ ps w _ vs out }

end Schedule

variable {P : Nat → Suite} {bits m q h L r : Nat → Nat} {σ : Nat → Type}
    (G : Plans m q h L r) (hh : ∀ z, 0 < h z) (S : Setup P bits)

def flexPlan (T : Phase.Private.Tagged P bits m q σ r) :
    FlexSheets P bits m q h (rowCount q L r) :=
  fun z k ↦ (G z k).flexSheet (hh z) (S.enc z) (S.fill z) k
    (fun a ↦ fix T a.val z) (S.pad z)

def rawPlan (A : Phase.Private.Original P bits m σ r) :
    RawSheets P bits m q h (rowCount q L r) :=
  fun z k ↦ (G z k).rawSheet (hh z) (S.e z) (S.fill z) k
    (fun a ↦ fix A a.val z) (S.pad z)

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
