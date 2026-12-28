module

public import Proofs.BeeKEM.Security.SelectLevelsSpotVariation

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

variable (d : Target.Selectors m q) (C : References m q) (u : Test m q) (G : Grouping m q)

abbrev Flags (G : Grouping m q) := ∀ z, Nat → Fin (G.size z) → Bool

def label (z k : Nat) := G.part z k (d z).2.2.1

variable (s : Flags G) (b : Bool)

def testGroup (z k : Nat) (t : Transcript (User (m z))) : Tick Bool :=
  let pass := u.run z k t
  let j := (G.code z k).run (d z).2.2.1 t
  let r := Cost.Pool.lookup j.value.val (List.ofFn (s z k))
  ⟨pass.value && (r.value.getD false == b),pass.steps + j.steps + r.steps + 4⟩

theorem testGroup_iff (z k : Nat) (t : Transcript (User (m z))) :
    (testGroup d u G s b z k t).value = true ↔
      (u.run z k t).value = true ∧ s z k (label d G z k t) = b := by
  simp only [testGroup,(G.code z k).correct,Cost.Pool.lookup_value,List.getElem?_ofFn,
    Fin.isLt,dite_true,Option.getD_some,Bool.and_eq_true,beq_iff_eq,label]

def byLabel : Test m q where
  run := testGroup d u G s b
  cheap := by
    obtain ⟨p,pp,hp⟩ := u.cheap
    obtain ⟨r,pr,hr⟩ := G.time
    refine ⟨_,((pp.add pr).add ((PolyBound.const 2).mul G.poly)).add (PolyBound.const 4),?_⟩
    intro z k pos t len views
    let j := (G.code z k).run (d z).2.2.1 t
    have tab := (Cost.Pool.lookup_steps j.value.val (List.ofFn (s z k))).trans
      (Nat.mul_le_mul_left 2 j.value.isLt)
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (hp z k pos t len views) (hr z k pos _ t len views)) tab) _

theorem piece_byLabel (z k : Nat) :
    piece d C (byLabel d u G s b) z k =
      fun t ↦ piece d C u z k t ∧ s z k (label d G z k t) = b := by
  funext t
  apply propext
  simp only [piece,byLabel,testGroup_iff]
  exact ⟨fun x ↦ ⟨⟨x.1,x.2.1.1,x.2.2⟩,x.2.1.2⟩,
    fun x ↦ ⟨x.1.1,⟨x.1.2.1,x.2⟩,x.1.2.2⟩⟩

end Spot

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
