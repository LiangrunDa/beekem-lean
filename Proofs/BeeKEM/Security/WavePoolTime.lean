module

public import Proofs.BeeKEM.Security.WavePoolCostLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Wave.Machine

open _root_.Proofs.BeeKEM.Security.Batch
open _root_.Proofs.BeeKEM.Security.Batch.Pool

variable {P : Suite} {W : Type} {n h N Q p : Nat} {D : Cells P W n h N Q}
    {V : Code D}

theorem limit_eq (h N p : Nat) : limit h N p = Cost.Path.programBound h N p + setup h N := by
  unfold limit Cost.Pool.bound setup
  omega

theorem hk_steps (budget : Limited V p) (a : Address) (s : Private P W n h N) (y : Public P N)
    (coins : Fin N → P.Coins) (keys : Fin N → P.DK) :
    (hk V a s y coins keys).steps ≤ limit h N p := by
  rw [limit_eq, hk]
  cases selectTarget Q h a with
  | none =>
    change 20 ≤ _
    unfold setup
    omega
  | some t =>
    exact Nat.add_le_add_right (Cost.Path.hkrFinish_steps
      (budget t.first t.second t.branch y.peer) (fun _ ↦ le_refl N)
      t.request.1 t.request.2 s.1 _ y coins keys) _

theorem se_steps (budget : Limited V p) (a : Address) (s : Private P W n h N) (y : Public P N)
    (send : P.SK → P.SK → Fin N → P.CT) :
    (receive (se V a s y) send).steps ≤ limit h N p := by
  rw [limit_eq, se]
  cases selectTarget Q h a with
  | none =>
    change 20 ≤ _
    unfold setup
    omega
  | some t =>
    let C := D t.first t.second t.branch
    let blocks := Cost.Path.without (place C.fill y.peer s.2) t.request.2
    have bound := Cost.Path.cpa_steps (budget t.first t.second t.branch y.peer)
      (fun _ ↦ le_refl N) t.request.1 t.request.2 s.1 blocks y send
    simp only [Cost.Path.cpa, blocks, C] at bound
    simp only [receive]
    omega

theorem out_steps (budget : Limited V p) (y : Root.Output P n) (x : Side P W h N) :
    (out V y x).steps ≤ limit h N p := by
  simp only [out, limit]
  split
  · rename_i hi
    exact Nat.add_le_add (Cost.Pool.output_steps _
      (budget ⟨x.1, hi⟩ ⟨x.1, hi⟩ true) (y, x.2)) (by decide)
  · change 6 ≤ _
    omega

theorem limit_poly {h N p : Nat → Nat} (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) : PolyBound (fun z ↦ limit (h z) (N z) (p z)) :=
  (Cost.Pool.bound_poly ph pn pp).add (PolyBound.const 20)

def KeyTime (F : KeyCode P W n h N) (unit bound : Nat) : Prop :=
  ∀ a s y coins keys, (F a s y coins keys).steps * unit ≤ bound

def EncTime (F : EncCode P W n h N) (unit bound : Nat) : Prop :=
  ∀ a s y send, (receive (F a s y) send).steps * unit ≤ bound

def OutTime (F : OutCode P W n h N) (unit bound : Nat) : Prop :=
  ∀ y x, (F y x).steps * unit ≤ bound

theorem time (budget : Limited V p) (unit : Nat) :
    KeyTime (hk V) unit (limit h N p * unit) ∧
    EncTime (se V) unit (limit h N p * unit) ∧
    OutTime (out V) unit (limit h N p * unit) :=
  ⟨fun _ _ _ _ _ ↦ Nat.mul_le_mul_right _ (hk_steps budget _ _ _ _ _),
   fun _ _ _ _ ↦ Nat.mul_le_mul_right _ (se_steps budget _ _ _ _),
   fun _ _ ↦ Nat.mul_le_mul_right _ (out_steps budget _ _)⟩

end Proofs.BeeKEM.Security.Wave.Machine
