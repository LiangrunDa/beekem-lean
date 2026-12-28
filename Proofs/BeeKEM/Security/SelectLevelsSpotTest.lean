module

public import Proofs.BeeKEM.Security.SelectLevelsSpotError

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Spot

open Attention (eligible serves noEdit)
open Replay.Nearby (Deck Near)
open Cost (Tick ViewBound)

structure Test (m q : Nat → Nat) where
  run : ∀ z, Nat → Transcript (User (m z)) → Tick Bool
  cheap : ∃ u, PolyBound u ∧ ∀ z k, 1 ≤ k → ∀ t : Transcript (User (m z)),
    t.log.length ≤ q z+1 → ViewBound t.log (q z+1) → (run z k t).steps ≤ u z

def always (m q : Nat → Nat) : Test m q :=
  ⟨fun _ _ _ ↦ ⟨true,1⟩,_,PolyBound.const 1,fun _ _ _ _ _ _ ↦ le_rfl⟩

variable (d : Target.Selectors m q) (C : References m q) (u : Test m q)

def base : PublicEvent m :=
  fun z k t ↦ Screen.Accept k (d z).2.2.1.val t ∧ ¬ (Profile.entire (m z) (q z)).OutsideWallet t.log k

def inBook : PublicEvent m :=
  fun z k t ↦ ∃ a, serves d z k (C.table z k a) t

def piece : PublicEvent m :=
  fun z k t ↦ Attention.eligible d z k t ∧ (u.run z k t).value = true ∧ inBook d C z k t

def rest (on : Bool) : PublicEvent m :=
  fun z k t ↦ base d z k t ∧ ¬ (on = true ∧ piece d C u z k t)

theorem subset (z k t) (yes : piece d C u z k t) : base d z k t :=
  ⟨yes.1.2.2.1,yes.1.2.2.2.1⟩

theorem in_book (z k t) (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : base d z k t) (yes : inBook d C z k t) : Attention.eligible d z k t :=
  ⟨trivial,run,hit.1,hit.2,(run.checked hit.1).mp
    ((Attention.covered_iff (C := C) (d := d) run).mpr yes).full⟩

theorem rest_iff (on : Bool) (z k t)
    (run : Replay.RealLog (q z) (Varying.positive q z) k t) :
    rest d C u on z k t ↔ Deck.excluded (C.table z k) k 0 (d z).2.2.1 (u.run z k) on t := by
  have eq : Near (C.table z k) k 0 (d z).2.2.1 t ↔ inBook d C z k t :=
    Attention.covered_iff run
  rw [Deck.excluded,Bool.and_eq_true,eq]
  constructor
  · rintro ⟨yes,no⟩
    exact ⟨yes.1,fun ok ↦ no ⟨ok.1.1,in_book d C z k t run yes ok.2,ok.1.2,ok.2⟩,yes.2⟩
  exact fun yes ↦ ⟨⟨yes.1,yes.2.2⟩,fun ok ↦ yes.2.1 ⟨⟨ok.1,ok.2.2.1⟩,ok.2.2.2⟩⟩

theorem rest_false (z k : Nat) :
    rest d C u false z k = fun t ↦ rest d C u true z k t ∨ piece d C u z k t := by
  funext t
  apply propext
  simp only [rest,Bool.false_eq_true,false_and,true_and,not_false_eq_true,and_true]
  exact ⟨fun hit ↦ or_iff_not_imp_right.mpr (fun no ↦ ⟨hit,no⟩),
    fun ok ↦ ok.elim And.left (subset d C u _ _ _)⟩

theorem apart (z k t) (yes : piece d C u z k t) : ¬rest d C u true z k t :=
  fun no ↦ no.2 ⟨rfl,yes⟩

end Spot

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
