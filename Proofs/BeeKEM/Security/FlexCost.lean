module

public import Proofs.BeeKEM.Security.FlexFamily
public import Proofs.BeeKEM.Security.CostPathFrames

@[expose] public section

namespace Proofs.BeeKEM.Security.Flex.Machine

open _root_.Proofs.BeeKEM.Security.Batch
open Cost (Tick)
open Cost.Path (table table_value table_steps assemble assemble_value assemble_steps
  without rebuild rebuild_steps above_disclose entry build_value arrayBound array_poly)

variable {P : Suite} {W : Type} {n h N p : Nat} {D : Delivery P W n h N}

structure Viewer (D : Delivery P W n h N) where
  run : (Fin N → P.PK) → W → P.PK → (Fin h → Version P) → (Fin h → P.DK) → Tick Bool
  correct : ∀ ps w pk vs keys, (run ps w pk vs keys).value = D.observe ps w pk vs keys

def Within (V : Viewer D) (p : Nat) : Prop :=
  ∀ ps w pk vs keys, (V.run ps w pk vs keys).steps ≤ p

variable (V : Viewer D) (i : Fin h) (s : Private P W n h N) (y : Public P N)

def cache (D : Delivery P W n h N) (i : Fin h) (s : Private P W n h N) (y : Public P N)
    (v : Version P) :=
  rebuild s.1.1.1.1.2 D.fill i (without (Pool.place D.fill y.peer s.1.2) i) y.focus v

theorem cache_value (v : Version P) :
    (cache D i s y v).value = D.rebuild i s y v := by
  rw [cache, rebuild, table_value, Delivery.rebuild]
  funext j
  by_cases ne : j ≠ i
  · have facts := above_disclose s.1.1.1.1.2 D.fill i (Pool.place D.fill y.peer s.1.2) y.focus j
    simp only [entry, dite_eq_left ne, Function.update_of_ne ne, Path.frames]
    split
    · rw [build_value, facts.1]; rfl
    · rename_i lt
      rw [build_value, facts.1, facts.2 (Nat.le_of_not_gt lt)]
      rfl
  · have eq := not_ne_iff.mp ne
    subst j
    simp [entry]

def finish (aux : P.PK) (key : P.DK) (v : Tick (Version P)) : Tick Bool :=
  let vs := cache D i s y v.value
  let keys := table (fun j ↦ ⟨replies i s aux key j, 6⟩)
  let result := V.run y.peer s.1.1.2 aux vs.value keys.value
  ⟨result.value, v.steps + vs.steps + keys.steps + result.steps + 8⟩

theorem finish_value (aux : P.PK) (key : P.DK) (v : Tick (Version P)) :
    (finish V i s y aux key v).value = D.observe y.peer s.1.1.2 aux
      (D.rebuild i s y v.value) (replies i s aux key) := by
  simp only [finish, V.correct, cache_value, table_value]

def hkrFinish (pub : Public P (N+1)) (coins : Fin (N+1) → P.Coins)
    (keys : Fin (N+1) → P.DK) : Tick Bool :=
  let p := remaining pub
  let a := D.above i s p
  let v := assemble p a.1 (fun j ↦ ⟨P.enc (keys j.succ) a.2 (coins j.succ), 6⟩)
  finish V i s p (pub.peer 0) (keys 0) v

def messages (D : Delivery P W n h N) (i : Fin h) (s : Private P W n h N) (y : Public P N) :
    Tick (P.SK × P.SK) :=
  ⟨((D.above i s y).2, D.fill), 8⟩

def cpaFinish (ct : Fin N → P.CT) : Tick Bool :=
  let v := assemble y (D.above i s y).1 (fun j ↦ ⟨ct j, 1⟩)
  finish V i s y s.1.1.1.1.1 (s.2 i) v

theorem hkr_value (pub : Public P (N+1)) (coins : Fin (N+1) → P.Coins)
    (keys : Fin (N+1) → P.DK) :
    (hkrFinish V i s pub coins keys).value = (D.nike i).finish s pub coins keys := by
  simp only [hkrFinish, finish_value, assemble_value]
  rfl

theorem messages_value :
    (messages D i s y).value = ((D.se i).choose s y true, (D.se i).choose s y false) := rfl

theorem cpa_value (ct : Fin N → P.CT) :
    (cpaFinish V i s y ct).value = (D.se i).finish s y ct := by
  simp only [cpaFinish, finish_value, assemble_value]
  rfl

def common (h N p : Nat) := N * 10 + 3 + arrayBound h N + (h * 9 + 2) + p + 8

variable {V}

theorem finish_steps (budget : Within V p) (aux : P.PK) (key : P.DK)
    {v : Tick (Version P)} (small : v.steps ≤ N * 10 + 3) :
    (finish V i s y aux key v).steps ≤ common h N p :=
  Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add small
      (rebuild_steps _ _ _ _ _ _ (fun _ ↦ le_refl N)))
      (table_steps (p := 6) fun _ ↦ le_rfl)) (budget _ _ _ _ _)) 8

theorem hkr_steps (budget : Within V p) (pub : Public P (N+1)) (coins : Fin (N+1) → P.Coins)
    (keys : Fin (N+1) → P.DK) :
    (hkrFinish V i s pub coins keys).steps ≤ common h N p :=
  finish_steps i s _ budget _ _ (assemble_steps (u := 6) (fun _ ↦ le_rfl))

theorem cpa_steps (budget : Within V p) (ct : Fin N → P.CT) :
    (cpaFinish V i s y ct).steps ≤ common h N p :=
  finish_steps i s y budget _ _ (assemble_steps (u := 6) (fun _ ↦ (by decide : 1 ≤ 6)))

theorem common_poly {h N p : Nat → Nat} (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) : PolyBound (fun z ↦ common (h z) (N z) (p z)) :=
  (((((pn.mul (PolyBound.const 10)).add (PolyBound.const 3)).add (array_poly ph pn)).add
    ((ph.mul (PolyBound.const 9)).add (PolyBound.const 2))).add pp).add (PolyBound.const 8)

end Proofs.BeeKEM.Security.Flex.Machine
