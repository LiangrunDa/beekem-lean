module

public import Proofs.BeeKEM.Security.RawFamily
public import Proofs.BeeKEM.Security.CostPoolProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Raw.Machine

open _root_.Proofs.BeeKEM.Security.Batch
open IdealSecret
open Cost (Tick)
open Cost.Path (table table_steps table_value without)

variable {P : Suite} {W : Type} {n h N p : Nat} {D : Delivery P W n h N}

structure Viewer (D : Delivery P W n h N) where
  run : (Fin N → P.PK) → W → (Fin h → Version P) → (Fin h → Bits n) → Tick Bool
  correct : ∀ ps w vs us, (run ps w vs us).value = D.observe ps w vs us

def Within (V : Viewer D) (p : Nat) : Prop :=
  ∀ ps w vs us, (V.run ps w vs us).steps ≤ p

variable (V : Viewer D) (i : Fin h) (s : Private P W n h N) (y : Public P N)

def fixed (ps : Fin N → P.PK) : Cost.Path.Viewer ((D.fixed i s).fixed ps) where
  run w _ _ vs _ :=
    let us := table fun j ↦ (⟨D.values (i.val + 1) s j, 8⟩ : Tick (Bits n))
    let z := V.run ps w vs us.value
    ⟨z.value, us.steps + z.steps + 4⟩
  correct := by
    intro w _ _ vs _
    simp only [V.correct, table_value]
    rfl

def hkrFinish (coins : Fin N → P.Coins) (keys : Fin N → P.DK) : Tick Bool :=
  Cost.Path.hkrFinish (fixed V i s y.peer) false i s.1.1
    (without (Pool.place D.fill y.peer s.1.2) i) y coins keys

def messages (D : Delivery P W n h N) (i : Fin h) (s : Private P W n h N) (y : Public P N) :=
  Cost.Path.messages ((D.fixed i s).fixed y.peer) i s.1.1
    (without (Pool.place D.fill y.peer s.1.2) i) y

def cpaFinish (ct : Fin N → P.CT) : Tick Bool :=
  Cost.Path.cpaFinish (fixed V i s y.peer) false i s.1.1
    (without (Pool.place D.fill y.peer s.1.2) i) y ct

theorem hkr_value (coins : Fin N → P.Coins) (keys : Fin N → P.DK) :
    (hkrFinish V i s y coins keys).value = (D.nike i).finish s y coins keys :=
  Cost.Path.hkrFinish_value (fixed V i s y.peer) false i
    (Pool.extend D.fill y.peer s.1) y coins keys

theorem messages_value :
    (messages D i s y).value = ((D.se i).choose s y true, (D.se i).choose s y false) :=
  Cost.Path.messages_value ((D.fixed i s).fixed y.peer) false i (Pool.extend D.fill y.peer s.1) y

theorem cpa_value (ct : Fin N → P.CT) :
    (cpaFinish V i s y ct).value = (D.se i).finish s y ct :=
  Cost.Path.cpaFinish_value (fixed V i s y.peer) false i (Pool.extend D.fill y.peer s.1) y ct

def publicFinish (o : Root.Output P n) (r : Side P W n h N) : Tick Bool :=
  let x := plug i r.1 ((o.2.1, D.fill), r.2) o.2.2
  let vs := Cost.Path.seals x.1.1.1.1.1.2.1 D.fill (Cost.Pool.simExtras (Pool.sim x.1))
  let us := table fun j ↦ (⟨Function.update (D.values i.val (hide r.1)) i o.2.2 j, 8⟩ :
    Tick (Bits n))
  let z := V.run r.1.1.2 r.1.1.1.1.2 vs.value us.value
  ⟨z.value, vs.steps + us.steps + z.steps + 12⟩

theorem public_value (o : Root.Output P n) (r : Side P W n h N) :
    (publicFinish V i o r).value = D.publicTest i o r := by
  simp only [publicFinish, V.correct, table_value, Cost.Pool.seals_value, Delivery.publicTest,
    Delivery.versions, Pool.finishFrames_eq]

def inner (h p : Nat) := h * 11 + 2 + p + 4

def common (h N p : Nat) := Cost.Path.programBound h N (inner h p)

variable {V}

theorem fixed_steps (budget : Within V p) (ps : Fin N → P.PK) :
    Cost.Path.Bounded (fixed V i s ps) (inner h p) := by
  intro w _ _ vs _
  exact Nat.add_le_add_right (Nat.add_le_add (table_steps (p := 8) (fun _ ↦ le_rfl))
    (budget _ _ _ _)) 4

theorem hkr_steps (budget : Within V p) (coins : Fin N → P.Coins) (keys : Fin N → P.DK) :
    (hkrFinish V i s y coins keys).steps ≤ common h N p :=
  Cost.Path.hkrFinish_steps (fixed_steps i s budget y.peer) (fun _ ↦ le_refl N)
    false i s.1.1 (without (Pool.place D.fill y.peer s.1.2) i) y coins keys

theorem cpa_steps (budget : Within V p) (ct : Fin N → P.CT) :
    (cpaFinish V i s y ct).steps ≤ common h N p :=
  (Cost.Path.cpaFinish_steps (fixed_steps i s budget y.peer) (fun _ ↦ le_refl N)
    false i s.1.1 (without (Pool.place D.fill y.peer s.1.2) i) y ct).trans
    (Nat.add_le_add_left (by decide : 6 ≤ 15) _)

theorem public_steps (budget : Within V p) (o : Root.Output P n) (r : Side P W n h N) :
    (publicFinish V i o r).steps ≤ common h N p := by
  have lim : ∀ j, Pool.width h N j ≤ N := fun _ ↦ le_rfl
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Cost.Path.seals_steps _ _ _ lim) (table_steps (p := 8) (fun _ ↦ le_rfl)))
    (budget _ _ _ _)) 12)
  unfold common Cost.Path.programBound Cost.Path.common inner
  omega

theorem common_poly {h N p : Nat → Nat} (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) : PolyBound (fun z ↦ common (h z) (N z) (p z)) :=
  Cost.Path.program_poly ph pn
    ((((ph.mul (PolyBound.const 11)).add (PolyBound.const 2)).add pp).add (PolyBound.const 4))

end Proofs.BeeKEM.Security.Raw.Machine
