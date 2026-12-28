module

public import Proofs.BeeKEMVariants.D1.Wire.PagedLayout

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

variable {α : Type} {M Q : ℕ} {r : RAM α}
    {m : ℕ → List (ℕ × α)} {is : List ℕ}

namespace RAM

def receive (M : ℕ) (r : RAM α) (known : Bool) (xs : List (ℕ × α)) : Codec.Meter (RAM α) :=
  if known then ⟨r,2⟩ else
    let t := attach M r xs
    ⟨t.val,t.ticks+2⟩

def replay (M : ℕ) (r : RAM α) : List (Bool × List (ℕ × α)) → Codec.Meter (RAM α)
  | [] => ⟨r,1⟩
  | (known,xs)::tail =>
    let t := receive M r known xs
    let u := replay M t.val tail
    ⟨u.val,t.ticks+u.ticks+6⟩

end RAM

def arrivals (m : ℕ → List (ℕ × α)) (seen : List ℕ) : List ℕ → List (Bool × List (ℕ × α))
  | [] => []
  | j::rest => (decide (j ∈ seen),m j)::arrivals m (seen++[j]) rest

def allocation (m : ℕ → List (ℕ × α)) (is : List ℕ) :=
  80*volume ((first is).map m)+84*is.toFinset.card

theorem once (ok : Layout (catalog M m is) r) (j : ℕ) :
    let t := RAM.receive M r (decide (j ∈ is)) (m j)
    Layout (catalog M m (is++[j])) t.val ∧
      t.ticks + allocation m is = allocation m (is++[j])+2 := by
  have l := List.toFinset_card_of_nodup (first_once is)
  rw [first_set] at l
  have t := List.toFinset_card_of_nodup (first_once (is++[j]))
  rw [first_set] at t
  by_cases mem : j ∈ is
  · constructor
    · simpa [RAM.receive,catalog,first_step,mem] using ok
    dsimp only [allocation]
    rw [l,t,first_step,ite_eq_left mem]
    simp [RAM.receive,mem,Nat.add_comm]
  constructor
  · rw [← catalog_step]
    simpa only [RAM.receive,accept,decide_eq_false mem,Bool.false_eq_true,ite_false]
      using ok.extend M (m j)
  simp only [allocation,l,t,RAM.receive,decide_eq_false mem,Bool.false_eq_true,ite_false,
    (RAM.attach_cost ..).2.2,first_step,ite_eq_right mem,volume,List.map_append,List.map_cons,
    List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,List.length_append,List.length_cons,
    List.length_nil]
  omega

theorem later (ok : Layout (catalog M m is) r) (js : List ℕ) :
    let t := RAM.replay M r (arrivals m is js)
    Layout (catalog M m (is++js)) t.val ∧
      t.ticks + allocation m is = allocation m (is++js) + 8*js.length + 1 := by
  induction js generalizing is r with
  | nil => simp [RAM.replay,arrivals,ok,Nat.add_comm]
  | cons j js ih =>
    obtain ⟨extend,step⟩ := once ok j
    obtain ⟨next,t⟩ := ih extend
    rw [List.append_assoc,List.singleton_append] at next t
    refine ⟨next,?_⟩
    simp only [arrivals,RAM.replay,List.length_cons]
    omega

theorem installed (M : ℕ) (m : ℕ → List (ℕ × α)) (is : List ℕ)
    (h : ℕ → ℕ × ℕ) (d : ℕ → Bin α) :
    let t := RAM.replay M (RAM.start h d) (arrivals m [] is)
    Layout (catalog M m is) t.val ∧
      t.val.heads = is.toFinset.card ∧
      t.val.used = 2*volume ((first is).map m)+3*is.toFinset.card ∧
      t.ticks = allocation m is + 8*is.length + 1 := by
  have base : Layout (catalog M m []) (RAM.start h d) := initial_ram h d
  obtain ⟨ok,fee⟩ := later base is
  rw [List.nil_append] at ok fee
  have size := catalog_size M m is
  rw [show allocation m [] = 0 by rfl,Nat.add_zero] at fee
  exact ⟨ok,ok.heads.trans size.1,ok.used.trans size.2,fee⟩

abbrev PublicRAM := RAM (Packet Word Word)

def bank (M : ℕ) (r : PublicRAM) : Bank Q :=
  fun u ↦ (RAM.read M r u.1.val u.2).val.bind Packet.recipient

theorem bank_eq {s : Storage} {r : PublicRAM} (ok : Layout s r) (M Q : ℕ) :
    bank (Q := Q) M r = inspect M s := by
  funext u
  rw [bank,ok.read,inspect]

end BeeKEMVariants.Dynamic.D1Wire.Paged
