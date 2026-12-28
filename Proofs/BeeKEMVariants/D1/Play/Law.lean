module

public import Proofs.BeeKEMVariants.D1.Play.Clock
public import Proofs.BeeKEMVariants.D1.Play.Order

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Play
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster Stage Controller Replay
open Live.Wide.Select.Meter (Actor)

variable {Q M : ℕ} {P S W A : Type}
    {q : Fin Q} {s : Public Q M P W} {r : Request (Fin M)}

open Preload Finset
open scoped BigOperators

variable (e : Setup Q M P S W) (x : Fin M)
    (u : Game.Player (Fin M) (Reply M P S W))

def root := diagram e (Public.init x) (u .ready)

theorem root_eq (w : ℕ → Bool) (clock : Fin Q → W) :
    (game e x).run u e.k w clock = (root e x u).run (supply e w clock) :=
  execute e x w clock _ 0 fun _ ↦ rfl

theorem supported (w : ℕ → Bool) (clock : Fin Q → W) :
    ∃ I : Addr Q M → W, (game e x).run u e.k w clock = (root e x u).run (I ∘ Prod.fst) := by
  rw [root_eq]
  obtain ⟨I,h,_⟩ := fill (at_start e x (u .ready)).1 (supply e w clock)
    (fun i ↦ (e.d i).1.word)
  exact ⟨I,h⟩

def inputWord (b : Bool) (I : Addr Q M → W) (a : Addr Q M) :=
  if b then (e.d a).1.word else I a

theorem law [Fintype W] [Nonempty W] (b : Bool) (score : Transcript (Fin M) → ℝ) :
    (𝔼 g : Fin Q → W, score ((game e x).run u e.k (fun _ ↦ b) g)) =
    𝔼 I : Addr Q M → W, score ((root e x u).run (inputWord e b I ∘ Prod.fst)) := by
  simp_rw [root_eq]
  cases b with
  | false =>
    have ht := at_start e x (u .ready)
    exact (preload_eq (root e x u) ht.1 ht.2 score).symm
  | true =>
    unfold supply inputWord
    simp only [Function.comp_def,↓reduceIte,Fintype.expect_const]

end BeeKEMVariants.Dynamic.Play
