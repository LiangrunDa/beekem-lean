module

public import Proofs.BeeKEM.Security.CostPathFrames

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Path

open _root_.Proofs.BeeKEM.Security.Batch Batch.Path IdealSecret

variable {P : Suite} {W : Type} {h n R p : Nat} {width : Fin h → Nat}
  {D : Delivery P W n h}

abbrev Side (P : Suite) (W : Type) (n : Nat) := Root.Seed P n × W

structure Viewer (D : Delivery P W n h) where
  run : W → P.PK → P.PK → (Fin h → Version P) → Bits n → Tick Bool
  correct : ∀ w a b vs z, (run w a b vs z).value = D.observe w a b vs z

def Bounded (V : Viewer D) (p : Nat) : Prop :=
  ∀ w a b vs z, (V.run w a b vs z).steps ≤ p

variable (V : Viewer D)

def finish (b : Bool) (i : Fin h) (s : Side P W n) (other : Others P width i)
    (pub : Public P (width i)) (v : Tick (Version P)) : Tick Bool :=
  let path := rebuild s.1.1.2 D.fill i other pub.focus v.value
  let out := V.run s.2 s.1.1.1 s.1.1.2.1 path.value (Root.candidate D.encode b s.1)
  ⟨out.value, v.steps + path.steps + out.steps + 7⟩

theorem finish_value (b : Bool) (i : Fin h) (x : Batch.Path.Sample P W n width)
    (pub : Public P (width i)) (v : Tick (Version P)) :
    (finish V b i x.1 (without x.2 i) pub v).value =
      (D.context width b i).observe x pub v.value := by
  simp only [finish, V.correct, rebuild_value]
  rfl

def hkrFinish (b : Bool) (i : Fin h) (s : Side P W n) (other : Others P width i)
    (pub : Public P (width i)) (coins : Fin (width i) → P.Coins)
    (keys : Fin (width i) → P.DK) : Tick Bool :=
  let a := above s.1.1.2 D.fill i other pub.focus i
  let v := assemble pub a.1 (fun j ↦ ⟨P.enc (keys j) a.2 (coins j), 5⟩)
  let result := finish V b i s other pub v
  ⟨result.value, result.steps + 6⟩

theorem hkrFinish_value (b : Bool) (i : Fin h) (x : Batch.Path.Sample P W n width)
    (pub : Public P (width i)) (coins : Fin (width i) → P.Coins)
    (keys : Fin (width i) → P.DK) :
    (hkrFinish V b i x.1 (without x.2 i) pub coins keys).value =
      (D.hkrTests width b i).finish x pub coins keys := by
  simp only [hkrFinish, finish_value, above_self, assemble_value]
  rfl

def messages (D : Delivery P W n h) (i : Fin h) (s : Side P W n) (other : Others P width i)
    (pub : Public P (width i)) : Tick (P.SK × P.SK) :=
  let a := above s.1.1.2 D.fill i other pub.focus i
  ⟨(a.2, D.fill), 8⟩

theorem messages_value (D : Delivery P W n h) (b : Bool) (i : Fin h)
    (x : Batch.Path.Sample P W n width) (pub : Public P (width i)) :
    (messages D i x.1 (without x.2 i) pub).value =
      ((D.cpaTests width b i).choose x pub true, (D.cpaTests width b i).choose x pub false) := by
  simp only [messages, above_self]
  rfl

theorem messages_fixed (D : Delivery P W n h) (i : Fin h) (s : Side P W n)
    (other : Others P width i) (pub : Public P (width i))
    (len : P.SK → Nat) (fixed : ∀ m, len m = len D.fill) :
    let m := (messages D i s other pub).value
    len m.1 = len m.2 := fixed _

def cpaFinish (b : Bool) (i : Fin h) (s : Side P W n) (other : Others P width i)
    (pub : Public P (width i)) (ct : Fin (width i) → P.CT) : Tick Bool :=
  let a := above s.1.1.2 D.fill i other pub.focus i
  let v := assemble pub a.1 (fun j ↦ ⟨ct j, 1⟩)
  let result := finish V b i s other pub v
  ⟨result.value, result.steps + 6⟩

theorem cpaFinish_value (b : Bool) (i : Fin h) (x : Batch.Path.Sample P W n width)
    (pub : Public P (width i)) (ct : Fin (width i) → P.CT) :
    (cpaFinish V b i x.1 (without x.2 i) pub ct).value =
      (D.cpaTests width b i).finish x pub ct := by
  simp only [cpaFinish, finish_value, above_self, assemble_value]
  rfl

def cpa (b : Bool) (i : Fin h) (s : Side P W n) (other : Others P width i)
    (pub : Public P (width i)) (exchange : P.SK → P.SK → Fin (width i) → P.CT) : Tick Bool :=
  let both := messages D i s other pub
  let ct := exchange both.value.1 both.value.2
  let result := cpaFinish V b i s other pub ct
  ⟨result.value, both.steps + 1 + result.steps⟩

def finalView (x : Delivery.Out P W n width) : Tick Bool :=
  let path := finalFrames x.1.1.2.1 D.fill x.2
  let out := V.run x.1.2 x.1.1.1 x.1.1.2.1 path.value x.1.1.2.2
  ⟨out.value, path.steps + out.steps + 5⟩

theorem finalView_value (x : Delivery.Out P W n width) :
    (finalView V x).value = D.finalView width x := by
  simp only [finalView, V.correct, finalFrames_value]
  rfl

variable {V}

def common (h R p : Nat) := R * 10 + 3 + arrayBound h R + p + 7

def programBound (h R p : Nat) := common h R p + 15

theorem finish_steps (budget : Bounded V p) (limit : ∀ j, width j ≤ R)
    (b : Bool) (i : Fin h) (s : Side P W n) (other : Others P width i)
    (pub : Public P (width i)) {v : Tick (Version P)} (small : v.steps ≤ R * 10 + 3) :
    (finish V b i s other pub v).steps ≤ common h R p :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add small
    (rebuild_steps _ _ _ _ _ _ limit)) (budget _ _ _ _ _)) 7

theorem hkrFinish_steps (budget : Bounded V p) (limit : ∀ j, width j ≤ R)
    (b : Bool) (i : Fin h) (s : Side P W n) (other : Others P width i)
    (pub : Public P (width i)) (coins : Fin (width i) → P.Coins)
    (keys : Fin (width i) → P.DK) :
    (hkrFinish V b i s other pub coins keys).steps ≤ programBound h R p := by
  apply Nat.add_le_add _ (show 6 ≤ 15 from by decide)
  apply finish_steps budget limit
  exact (assemble_steps (u := 6) (fun _ ↦ show 5 ≤ 6 from by decide)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right 10 (limit i)) 3)

theorem cpaFinish_steps (budget : Bounded V p) (limit : ∀ j, width j ≤ R)
    (b : Bool) (i : Fin h) (s : Side P W n) (other : Others P width i)
    (pub : Public P (width i)) (ct : Fin (width i) → P.CT) :
    (cpaFinish V b i s other pub ct).steps ≤ common h R p + 6 := by
  apply Nat.add_le_add_right _ 6
  apply finish_steps budget limit
  exact (assemble_steps (u := 6) (fun _ ↦ show 1 ≤ 6 from by decide)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right 10 (limit i)) 3)

theorem cpa_steps (budget : Bounded V p) (limit : ∀ j, width j ≤ R)
    (b : Bool) (i : Fin h) (s : Side P W n) (other : Others P width i)
    (pub : Public P (width i)) (exchange : P.SK → P.SK → Fin (width i) → P.CT) :
    (cpa V b i s other pub exchange).steps ≤ programBound h R p := by
  simp only [cpa, messages, programBound]
  apply le_trans (Nat.add_le_add_left (cpaFinish_steps budget limit _ _ _ _ _ _) 9)
  omega

theorem finalView_steps (budget : Bounded V p) (limit : ∀ j, width j ≤ R)
    (x : Delivery.Out P W n width) :
    (finalView V x).steps ≤ programBound h R p := by
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (finalFrames_steps _ _ _ limit) (budget _ _ _ _ _)) 5)
  unfold programBound common
  omega

theorem program_poly {h R p : Nat → Nat} (hh : PolyBound h) (hr : PolyBound R)
    (hp : PolyBound p) : PolyBound (fun z ↦ programBound (h z) (R z) (p z)) :=
  ((((((hr.mul (PolyBound.const 10)).add (PolyBound.const 3)).add
    (array_poly hh hr)).add hp).add (PolyBound.const 7)).add (PolyBound.const 15))

end Proofs.BeeKEM.Security.Cost.Path
