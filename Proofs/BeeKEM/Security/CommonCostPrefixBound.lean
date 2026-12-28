module

public import Proofs.BeeKEM.Security.CommonCostPrefixRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter.Driver

open Cost.Exposed (size)
open Adaptive.Meter (Reader)

variable {P : Suite} {n m q h u : Nat} {X σ : Type} (C : Driver P n m X σ)
    {w : Inputs P m q h} (R : Reader w) (mark : User m → Bool) (hh : 0 < h)
    (fill : P.SK) (g : MapKey P n) (k : Nat)

def perStep (m q h u : Nat) := u+askCost m q h+u+2*countReads m q+10

theorem drive_steps (cheap : R.Within) (bound : C.Within (q+1) u)
    (d i : Nat) (s : Public.State (User m) P) (z : σ)
    (fuel : i+d = q+1) (room : size s.1 ≤ i) (reached : C.Reached i z) :
    (C.drive R mark hh fill g k d s z).steps ≤ d*perStep m q h u+u+3 := by
  induction d generalizing i s z with
  | zero =>
    rw [Nat.add_zero] at fuel
    rw [fuel] at reached
    simpa only [drive,Nat.zero_mul,Nat.zero_add] using
      Nat.add_le_add_right (bound.finish z reached) 3
  | succ d ih =>
    have lt : i < q+1 := by omega
    have move := bound.move i z reached lt
    rw [drive,Nat.succ_mul d]
    dsimp only
    cases eq : (C.move z).value with
    | inl a =>
      dsimp only [perStep]
      omega
    | inr r =>
      dsimp only
      have read := request_steps R mark hh fill g k s r cheap (room.trans lt.le)
      have seen := request_length R mark hh fill g k s r
      cases ok : (request R mark hh fill g k s r).value.1 with
      | none =>
        dsimp only [perStep]
        omega
      | some y =>
        have resume := bound.resume i z reached lt r eq y.2
        have newRoom := (request_size R mark hh fill g k s r ok).trans
          (Nat.add_le_add_right room 1)
        have tail := ih (i+1) y.1 _ (by omega) newRoom (.after reached eq y.2)
        dsimp only [perStep] at tail ⊢
        omega

def charge (m q h u : Nat) :=
  price m q h+u+2*countReads m q+((q+1)*perStep m q h u+u+3)+10

theorem run_steps (cheap : R.Within) (bound : C.Within (q+1) u) :
    (C.run R mark hh fill g k).steps ≤ charge m q h u := by
  simp only [run,charge]
  apply Nat.add_le_add_right _ 10
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.add_le_add (load_steps R mark 0 cheap) (bound.boot _))
      (Nat.mul_le_mul_left _ (load_length R mark 0))
  · exact C.drive_steps R mark hh fill g k cheap bound _ 0 _ _ (Nat.zero_add _) le_rfl (.start _)

variable {m q h u : Nat → Nat}

theorem perStep_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pu : PolyBound u) :
    PolyBound (fun z ↦ perStep (m z) (q z) (h z) (u z)) :=
  (((pu.add (ask_poly pm pq ph)).add pu).add
    ((PolyBound.const 2).mul (count_poly pm pq))).add (PolyBound.const 10)

theorem charge_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pu : PolyBound u) :
    PolyBound (fun z ↦ charge (m z) (q z) (h z) (u z)) :=
  let first := ((price_poly pm pq ph).add pu).add ((PolyBound.const 2).mul (count_poly pm pq))
  let rest := (pq.add (PolyBound.const 1)).mul (perStep_poly pm pq ph pu)
  (first.add ((rest.add pu).add (PolyBound.const 3))).add (PolyBound.const 10)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter.Driver
