module

public import Proofs.BeeKEM.Security.CommonCostAdaptiveEndpoint
public import Proofs.BeeKEM.Security.CommonCostRouteMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter

open Compile (Source AccessCode Program)

structure Sheet (m q L : Nat) where
  fallback : Fin L
  initial : Vector (Vector Bool (m+1)) L
  rows : Vector (Vector Bool (q+1)) L
  reads : Vector (Vector Bool (q+3)) (m+1)

namespace Sheet

variable {m q L : Nat}

private theorem countableVec {α : Type} [Countable α] (n : Nat) :
    Countable (Vector α n) :=
  Function.Injective.countable (f := Vector.toList) fun _ _ eq ↦ Vector.toList_inj.mp eq

instance : Countable (Sheet m q L) := by
  let : ∀ j, Countable (Vector Bool j) := countableVec
  let : ∀ i j, Countable (Vector (Vector Bool i) j) := fun _ ↦ countableVec
  exact Function.Injective.countable (f := fun s : Sheet m q L ↦
    (s.fallback,s.initial,s.rows,s.reads)) (by
      rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ eq
      simpa only [Prod.mk.injEq, Sheet.mk.injEq] using eq)

def index (q c : Nat) : Fin (q+3) :=
  ⟨min c (q+2),Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem index_small (q c : Nat) (small : c ≤ q+1) :
    (index q c).val = c :=
  Nat.min_eq_left (Nat.le_succ_of_le small)

theorem index_large (q c : Nat) (large : q+1 < c) :
    (index q c).val = q+2 :=
  Nat.min_eq_right large

variable (s : Sheet m q L)

def menu : Menu m q L where
  mask r := ⟨(s.initial.get r).get,(s.rows.get r).get⟩
  fallback := s.fallback

def access : Access m := fun a c ↦ (s.reads.get a).get (index q c)

def design (k : Nat) : Design m q k L 1 := s.menu.design k s.access

theorem sound (k : Nat) : Sound (s.design k) (fun a c ↦ s.access a c = true) :=
  s.menu.sound k s.access

def source : Source s.menu :=
  Source.byBits (fun r a ↦ ⟨(s.initial.get r).get a,3⟩)
    (fun r j ↦ ⟨(s.rows.get r).get j,3⟩) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

def reader : AccessCode s.access where
  run a c := ⟨(s.reads.get a).get (index q c),5⟩
  correct _ _ := rfl

theorem source_within : s.source.Within (Source.cache m q 3) :=
  Source.byBits_within _ _ _ _ (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)

theorem reader_within : s.reader.Within 5 := fun _ _ ↦ le_rfl

def program (k : Nat) : Program (s.design k) := s.source.program s.reader k

def cost (m q L : Nat) := Source.price m q L (Source.cache m q 3) 5

theorem program_within (k : Nat) : (s.program k).Within (cost m q L) :=
  s.source.within s.reader k s.source_within s.reader_within

theorem cost_poly {m q L : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) :
    PolyBound (fun z ↦ cost (m z) (q z) (L z)) :=
  Source.price_poly pm pq pl (Source.cache_poly pm pq (PolyBound.const 3)) (PolyBound.const 5)

end Sheet

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter
