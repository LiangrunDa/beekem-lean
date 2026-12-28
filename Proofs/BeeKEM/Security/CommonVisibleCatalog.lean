module

public import Proofs.BeeKEM.Security.CommonVisibleChoice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

structure Rule (P : Suite) (m q h : Nat) where
  initial : (u : User m) → ({v : User m // v < u} → P.PK) → Bool
  update : (i : Slot q) → Initial P m → ({j : Slot q // j < i} → KeyRow P h) → Bool

namespace Rule

variable (C : Rule P m q h)

def run : Layout P m q h := fun t ↦
  { initial := fun u ↦ C.initial u (fun v ↦ t (init v.val))
    row := fun i ↦ C.update i (fun u ↦ t (init u)) (fun j l ↦ t (focus j.val l)) }

def rank : Address m q h → Nat
  | .inl u => u.val
  | .inr (.inl _) => 0
  | .inr (.inr (j,_)) => (m+1) + j.val

def rounds (m q : Nat) := (m+1)+(q+1)

theorem ordered : Ordered C.run rank (rounds m q) := by
  constructor
  · intro a
    rcases a with u | ⟨j,l⟩ | ⟨j,l⟩ <;> simp only [rank, rounds] <;> omega
  · intro a x y agree
    rcases a with u | ⟨j,l⟩ | ⟨j,l⟩
    · exact congrArg (C.initial u) (funext fun v ↦ agree (init v.val) v.property)
    · rfl
    · have h₁ : (fun u ↦ x (init u)) = (fun u ↦ y (init u)) := by
        funext u
        exact agree _ (by simp only [init, rank]; omega)
      have h₂ : (fun (i : {i : Slot q // i < j}) l ↦ x (focus i.val l)) =
          (fun i l ↦ y (focus i.val l)) := by
        funext i l
        exact agree _ (Nat.add_lt_add_left i.property (m+1))
      simp only [run, Mask.mark, h₁, h₂]

end Rule

structure Catalog (P : Suite) (m q h L : Nat) where
  rules : Fin L → Rule P m q h
  fallback : Fin L

namespace Catalog

variable (C : Catalog P m q h L)

def menu (t : Table P m q h) : Menu m q L :=
  ⟨fun r ↦ (C.rules r).run t, C.fallback⟩

def original (k : Nat) (t : Table P m q h) : Design m q k L 1 :=
  (C.menu t).design k (all m)

def exported (B : Tags P q → Catalog P m q h L) (k : Nat)
    (u : Tags P q × Table P m q h) : Design m q k L 1 :=
  (B u.1).original k u.2

theorem raw_order (k : Nat) (r : Fin L) :
    earlier (branch (C.original k) r) id (Rule.rounds m q) :=
  ⟨Rule.rank, (C.rules r).ordered⟩

theorem flex_order (B : Tags P q → Catalog P m q h L) (k : Nat)
    (r : Fin L) (t : Tags P q) :
    earlier (branch (exported B k) r) (Prod.mk t) (Rule.rounds m q) :=
  (B t).raw_order k r

end Catalog

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible
