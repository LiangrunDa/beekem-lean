module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSymbols

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

theorem consistent_of_injective {α : Type} {f : α → Signal N} {A B : Finset α}
    (inj : Function.Injective fun c ↦ (f c).1) (free : Disjoint A B) :
    Disjoint (changeSet f A B) (changeSet f B A) := by
  refine disjoint_left.mpr fun y l r ↦ ?_
  rcases (change_iff f A B).mp l with ⟨c,ca,b,rfl⟩|⟨c,cb,b,rfl⟩ <;>
    rcases (change_iff f B A).mp r with ⟨d,db,e,eq⟩|⟨d,da,e,eq⟩ <;>
      obtain rfl : d = c := inj eq
  · exact disjoint_left.mp free ca db
  · exact Bool.false_ne_true (b.symm.trans e)
  · exact Bool.false_ne_true (e.symm.trans b)
  exact disjoint_left.mp free da cb

namespace Policy

open Neighborhood (value)

def serial (m q : Nat) : Coord m q ≃ User (m+1+q) := finSumFinEquiv

variable {C : Policy m q} (r : Reader C)

def separate : Encoder m q (m+1+q) where
  initial x := (serial m q (.inl x),C.initial x)
  run t :=
    let rows := r.run t
    let tags := Cost.Path.table fun j : Slot q ↦
      (⟨(serial m q (.inr j),rows.value j),5⟩ : Tick _)
    ⟨tags.value,rows.steps + tags.steps + (m+6)⟩
  past j t s eq := by
    simp only [Cost.Path.table_value,r.correct,C.past j t s eq]

theorem label_sep (t : Transcript (User m)) (c : Coord m q) :
    (separate r).label t c = (serial m q c,value (C.atLog t) c) := by
  cases c with
  | inl => rfl
  | inr =>
    simp only [Encoder.label,separate,Sum.elim_inr,Cost.Path.table_value,r.correct]
    rfl

def sepFee (m q p : Nat) := p + ((q+1)*(5+3)+2) + (m+6)

theorem separate_steps {p : Nat} (small : r.Within p) :
    (separate r).Within (sepFee m q p) := by
  intro t len views
  exact Nat.add_le_add_right
    (Nat.add_le_add (small t len views) (Cost.Path.table_steps (p := 5) fun _ ↦ le_rfl)) _

theorem sep_poly {m q p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pp : PolyBound p) : PolyBound fun z ↦ sepFee (m z) (q z) (p z) :=
  (pp.add (((pq.add (PolyBound.const 1)).mul (PolyBound.const (5+3))).add
    (PolyBound.const 2))).add (pm.add (PolyBound.const 6))

theorem injective (t : Transcript (User m)) :
    Function.Injective fun c ↦ ((separate r).label t c).1 := by
  simp only [label_sep]
  exact (serial m q).injective

theorem sep_consistent (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    (separate r).consistent hh k i t ↔ Cuts.Full hh k i t :=
  ⟨(separate r).full hh k i t run hit,
    fun ok ↦ consistent_of_injective (injective r t) ((full_iff run hit).mp ok)⟩

end Policy

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
