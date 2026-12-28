module

public import Proofs.BeeKEM.Security.CommonCostTemplate
public import Proofs.BeeKEM.Security.CommonIntervalLayout
public import Proofs.BeeKEM.Security.CommonCostMixSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile.TemplateCode

open Cost (Tick)
open Lottery (Short)
open Lottery.Retry (wire read)
open Lottery.Sharing (Layout)
open Neighborhood (Coord)

section Finite

variable {m q L : Nat}

def full (m q : Nat) : TemplateCode (Template.unrestricted m q) :=
  cache (fun _ x a ↦ ⟨x (wire m q (.inl a)),5⟩)
    (fun _ x i ↦ ⟨x (wire m q (.inr i)),5⟩)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

theorem full_within : (full m q).Within (Source.cache m q 5) :=
  cache_within _ _ _ _ (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)

abbrev Advice (m q L : Nat) :=
  Vector (Vector (Bool × Option (Fin (m+1+(q+1)))) (m+1+(q+1))) L

variable (F : Fin L → Layout m q) (pos : 0 < L)

def store : Advice m q L :=
  Vector.ofFn fun i ↦ Vector.ofFn fun j ↦
    let c := (wire m q).symm j
    ((F i).base c, ((F i).switch c).map (wire m q))

def lookup (T : Advice m q L) (i : Fin L) (x : Fin (m+1+(q+1)) → Bool)
    (c : Coord m q) : Tick Bool :=
  let e := T[i.val][(wire m q c).val]
  match e.2 with
  | none => ⟨e.1,7⟩
  | some j => ⟨if x j then !e.1 else e.1,11⟩

theorem lookup_value (i : Fin L) (x : Fin (m+1+(q+1)) → Bool) (c : Coord m q) :
    (lookup (store F) i x c).value = (F i).read (read m q x) c := by
  simp only [lookup, store, Vector.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply, Layout.read, Lottery.Retry.read]
  cases (F i).switch c <;> rfl

theorem lookup_steps (T : Advice m q L) (i : Fin L) (x : Fin (m+1+(q+1)) → Bool)
    (c : Coord m q) : (lookup T i x c).steps ≤ 11 := by
  simp only [lookup]
  split <;> simp

def shared : TemplateCode (Template.layout F pos) :=
  cache (fun j x a ↦ lookup (store F) j x (.inl a))
    (fun j x i ↦ lookup (store F) j x (.inr i))
    (fun j x _ ↦ lookup_value F j x _) (fun j x _ ↦ lookup_value F j x _)

theorem shared_within : (shared F pos).Within (Source.cache m q 11) :=
  cache_within _ _ _ _ (fun _ _ _ ↦ lookup_steps _ _ _ _) (fun _ _ _ ↦ lookup_steps _ _ _ _)

end Finite

abbrev Templates (m q L w : Nat → Nat) :=
  ∀ z : Nat, Nat → Template (m z) (q z) (L z) (w z)

variable {m q L w p : Nat → Nat} {F : Templates m q L w}
    (V : ∀ z k, TemplateCode (F z k))

def catalog (F : Templates m q L w) : Catalog m q (fun z ↦ L z * 2^w z) :=
  fun z k ↦ (F z k).menu

theorem prepared (pl : Short L) (pw : PolyBound w) (pp : PolyBound p)
    (time : ∀ z k, 1 ≤ k → (V z k).Within (p z)) :
    Selected.Prepared (builders V) (unrestrictedReaders m) (unconditional m) :=
  Selected.prepared_all (short pl pw) ⟨_,budget pw pp,bounded V time⟩

def width (m q : Nat → Nat) := fun z ↦ m z+1+(q z+1)

theorem width_poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound (width m q) :=
  (pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))

def independent (m q : Nat → Nat) : Templates m q (fun _ ↦ 1) (width m q) :=
  fun z _ ↦ Template.unrestricted (m z) (q z)

def fullCode (m q : Nat → Nat) : ∀ z k, TemplateCode (independent m q z k) :=
  fun z _ ↦ full (m z) (q z)

theorem full_prepared (pm : PolyBound m) (pq : PolyBound q) :
    Selected.Prepared (builders (fullCode m q)) (unrestrictedReaders m) (unconditional m) :=
  prepared _ (PolyBound.const 1).clog_two (width_poly pm pq)
    (Source.cache_poly pm pq (PolyBound.const 5)) (fun _ _ _ ↦ full_within)

abbrev Tables (m q L : Nat → Nat) := ∀ z : Nat, Nat → Fin (L z) → Layout (m z) (q z)

variable (T : Tables m q L) (pos : ∀ z, 0 < L z)

def layouts : Templates m q L (width m q) :=
  fun z k ↦ Template.layout (T z k) (pos z)

def sharedCode : ∀ z k, TemplateCode (layouts T pos z k) :=
  fun z k ↦ shared (T z k) (pos z)

theorem shared_prepared (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) :
    Selected.Prepared (builders (sharedCode T pos)) (unrestrictedReaders m) (unconditional m) :=
  prepared _ pl.clog_two (width_poly pm pq)
    (Source.cache_poly pm pq (PolyBound.const 11)) (fun _ _ _ ↦ shared_within _ _)

theorem table_size (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) :
    PolyBound (fun z ↦ L z * width m q z * (2 + Nat.clog 2 (width m q z))) :=
  let pn := width_poly pm pq
  (pl.mul pn).mul ((PolyBound.const 2).add pn.clog_two)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile.TemplateCode
