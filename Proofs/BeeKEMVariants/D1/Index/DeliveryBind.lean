module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryKeys

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery

open Proofs.BeeKEM.Security.PPT (Word)
open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire Directory

variable {M : ℕ}

abbrev DeviceState (M : ℕ) := Depot M Unit

def follow (h : DeviceState M) (i : ℕ) : Ref (Fin M) → Codec.Meter (Device.Issued Handle)
  | .inl n =>
    let k := nameKey (.inl n)
    ⟨h.dirs.reserve k.val.1 k.val.2,k.ticks+2⟩
  | .inr n =>
    let k := build (some true) n
    ⟨h.dirs.reserveAt i k.val,k.ticks+2⟩

theorem follow_eq (h : DeviceState M) (i : ℕ) (r : Ref (Fin M)) :
    (follow h i r).val = h.follow i r ∧ (follow h i r).ticks ≤ 32*refBits r := by
  cases r with
  | inl n =>
    obtain ⟨key,price⟩ := nameKey_eq (.inl n)
    have pos : 0 < weight (.inl n) := by unfold weight; omega
    simp only [follow,key,refBits]
    exact ⟨rfl,by omega⟩
  | inr n =>
    obtain ⟨key,price⟩ := build_eq (some true) n
    simp only [follow,key,refBits]
    change _ ≤ 28*(1+Meta.width n) at price
    exact ⟨rfl,by omega⟩

def tie (h : DeviceState M) (i : ℕ) : List (Ref (Fin M)) → Codec.Meter (Depot.Links M Unit)
  | [] => ⟨⟨h,[],1,0⟩,1⟩
  | r :: rs =>
    let a := follow h i r
    let tail := tie (h.blank a.val) i rs
    ⟨⟨tail.val.state,a.val.slot :: tail.val.slots,a.val.frames+tail.val.frames+2,
      a.val.lines+tail.val.lines⟩,a.ticks+tail.ticks+2⟩

theorem tie_eq (h : DeviceState M) (i : ℕ) (rs : List (Ref (Fin M))) :
    (tie h i rs).val = h.tie i rs ∧ (tie h i rs).ticks ≤ 34*(rs.map refBits).sum+1 := by
  induction rs generalizing h with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons r rs ih =>
    obtain ⟨eq,price⟩ := follow_eq h i r
    obtain ⟨rest,tail⟩ := ih (h.blank (h.follow i r))
    have pos : 0 < refBits r := by cases r <;> simp only [refBits,weight] <;> omega
    simp only [tie,Depot.tie,eq,rest,List.map_cons,List.sum_cons]
    exact ⟨trivial,by omega⟩

def keyed (h : DeviceState M) (p : Meta.Item M) (key : Bits × Bits) :
    Codec.Meter (Depot.Intake M Unit) :=
  let search := h.dirs.query key.1 key.2
  let fetched := search.1.bind (fun k ↦ (h.cell k).map (Prod.mk k))
  match fetched with
  | some (k,a) => ⟨⟨h,k,a,false,(search.2+2)+1,0⟩,2⟩
  | none =>
    let owner := h.dirs.reserve key.1 key.2
    let children := tie (h.blank owner) owner.slot.who (fields p)
    let a := Directory.Record.mk p children.val.slots false
    ⟨⟨children.val.state.write owner.slot a,owner.slot,a,true,
      (search.2+2)+(owner.frames+children.val.frames+2)+2,owner.lines+children.val.lines⟩,
      children.ticks+4⟩

def register (h : DeviceState M) (p : Meta.Item M) : Codec.Meter (Depot.Intake M Unit) :=
  let key := nameKey p.id
  let out := keyed h p key.val
  ⟨out.val,key.ticks+out.ticks+2⟩

theorem keyed_eq (h : DeviceState M) (p : Meta.Item M) :
    let key := (person (signer p.id),label p.id)
    let out := keyed h p key
    out.val = h.register p ∧ out.ticks ≤ 34*((fields p).map refBits).sum+5 ∧
      ((h.register p).added = false → out.ticks = 2) := by
  let owner := h.dirs.reserve (person (signer p.id)) (label p.id)
  obtain ⟨links,steps⟩ := tie_eq (h.blank owner) owner.slot.who (fields p)
  dsimp only [owner] at links steps
  cases hit : (h.fetch p.id).1 with
  | some a =>
    obtain ⟨k,r⟩ := a
    simp only [Depot.fetch] at hit
    simp only [keyed,Depot.register,Depot.fetch,hit]
    exact ⟨trivial,by omega,fun _ ↦ trivial⟩
  | none =>
    simp only [Depot.fetch] at hit
    simp only [keyed,Depot.register,Depot.fetch,Depot.prepare,hit,links]
    exact ⟨trivial,by omega,fun bad ↦ False.elim (Bool.false_ne_true bad.symm)⟩

theorem register_eq (h : DeviceState M) (p : Meta.Item M) :
    (register h p).val = h.register p ∧ (register h p).ticks ≤ 41*wireBits p ∧
      ((h.register p).added = false → (register h p).ticks ≤ 30*weight p.id+4) := by
  obtain ⟨key,price⟩ := nameKey_eq p.id
  obtain ⟨answer,bound,again⟩ := keyed_eq h p
  have pos : 0 < weight p.id := by unfold weight; omega
  simp only [register,key,answer,wireBits]
  exact ⟨trivial,by omega,fun old ↦ by rw [again old]; omega⟩

end BeeKEMVariants.Dynamic.Delivery
