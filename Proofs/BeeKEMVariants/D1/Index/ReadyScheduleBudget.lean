module

public import Proofs.BeeKEMVariants.D1.Index.ReadyScheduleMeter

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

open Batch

def oldPart {U : Type} {w r : ℕ} (p : Population U w r) : Batch U :=
  each w fun j ↦ block (previous p.root (p.former j) (2+2*j.val))

def pairPart {U : Type} {w r : ℕ} (p : Population U w r) : Batch U :=
  each r fun i ↦ block (partners p.root (p.a i) (p.b i) (2+2*w+3*i.val))

def item (d k : ℕ) (i : Fin (columns d k)) : Batch (User d k) :=
  let xs := digits (2*d) k i.val
  let p := population d k
  bill xs.2 (block (xs.1.map (fun j ↦ Request.deliver (p.former j) 2 (p.a i))))

def rowPart (d k : ℕ) := each (columns d k) (item d k)

def sendPart {U : Type} {w r : ℕ} (p : Population U w r) : Batch U :=
  bill (r+1) (block (announcements p (List.finRange r)))

def warm (d k : ℕ) : Batch (User d k) :=
  let p := population d k
  bill (k+1) ((block [.create p.root [],.update p.root]).next
    ((oldPart p).next ((pairPart p).next ((rowPart d k).next (sendPart p)))))

theorem warm_out (d k : ℕ) : (warm d k).out = preprocess d k := by
  simp only [warm,bill,next,oldPart,pairPart,rowPart,each_out,sendPart,block,preprocess,
    beginWith,past,couples,List.append_assoc]
  rfl

theorem old_bound {U : Type} {w r : ℕ} (p : Population U w r) :
    (oldPart p).out.length ≤ 6*w ∧ (oldPart p).frames ≤ 15*w+2 :=
  each_bound _ _ (k := 7) (w := 6) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)

theorem pair_bound {U : Type} {w r : ℕ} (p : Population U w r) :
    (pairPart p).out.length ≤ 12*r ∧ (pairPart p).frames ≤ 27*r+2 :=
  each_bound _ _ (k := 13) (w := 12) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)

theorem row_bound (d k : ℕ) :
    (rowPart d k).out.length ≤ k*columns d k ∧
    (rowPart d k).frames ≤ (k+1+(k+1)*(k+1)+k+2)*columns d k + 2 := by
  apply each_bound
  · intro i
    simp only [item,bill,block,List.length_map]
    have := digits_size (2*d) k i.val
    omega
  intro i
  simp only [item,bill,block,List.length_map]
  exact (digits_size ..).1

theorem send_bound {U : Type} {w r : ℕ} (p : Population U w r) :
    (sendPart p).frames ≤ 2*r+2 := by
  simp only [sendPart,bill,block,announcements,List.length_map,List.length_finRange]
  omega

def budget (d k : ℕ) := 18+k+42*d+(44+3*k+(k+1)*(k+1))*columns d k

theorem warm_bound (d k : ℕ) : (warm d k).frames ≤ budget d k := by
  have old := old_bound (population d k)
  have pair := pair_bound (population d k)
  have read := row_bound d k
  have post := send_bound (population d k)
  simp only [warm,bill,next,block,List.length_cons,List.length_nil,budget,Nat.add_mul,Nat.mul_assoc]
    at old pair read post ⊢
  omega

end BeeKEMVariants.Dynamic.D1ReadySchedule
