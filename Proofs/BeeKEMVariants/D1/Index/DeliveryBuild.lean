module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryBind

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery

open Proofs.BeeKEM.Security.PPT (Word)
open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire Directory

variable {M : ℕ}

def identify (h : DeviceState M) : Option (Fin M) → Codec.Meter (Depot.Target M)
  | none => ⟨⟨h,none,1⟩,1⟩
  | some y =>
    let k := personKey y
    let a := h.dirs.enroll k.val
    ⟨⟨⟨a.state,h.cell⟩,some a.slot,a.frames⟩,k.ticks+2⟩

theorem identify_eq (h : DeviceState M) (y : Option (Fin M)) :
    (identify h y).val = h.identify y ∧ (identify h y).ticks ≤ 28*Wire.personBits y+2 := by
  cases y with
  | none => exact ⟨rfl,show 1 ≤ 2 by decide⟩
  | some y =>
    obtain ⟨eq,cost⟩ := personKey_eq y
    simp only [identify,Depot.identify,eq]
    exact ⟨trivial,Nat.add_le_add_right cost 2⟩

def positions (h : DeviceState M) : List (Name (Fin M)) →
    Codec.Meter (List (Option Handle) × ℕ)
  | [] => ⟨([],1),1⟩
  | e :: es =>
    let k := nameKey (.inl e)
    let a := h.dirs.query k.val.1 k.val.2
    let r := positions h es
    ⟨(a.1 :: r.val.1,a.2+r.val.2+1),k.ticks+r.ticks+2⟩

theorem positions_eq (h : DeviceState M) (es : List (Name (Fin M))) :
    (positions h es).val = h.positions es ∧ (positions h es).ticks ≤ 46*Wire.leafBits es+1 := by
  induction es with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons e es ih =>
    obtain ⟨key,price⟩ := nameKey_eq (.inl e)
    have one : 1 ≤ Meta.width e.1.val := Nat.succ_pos _
    have two : 1 ≤ Meta.width e.2 := Nat.succ_pos _
    obtain ⟨eq,later⟩ := ih
    simp only [positions,Depot.positions,key,eq,weight,signer,serial,Wire.leafBits,
      List.map_cons,List.sum_cons] at later price ⊢
    exact ⟨trivial,by omega⟩

def process (h : DeviceState M) (v : Meta.Frame (Fin M)) : Codec.Meter (Depot.ReadyInput M) :=
  let a := identify h (Wire.who v)
  let b := register a.val.state (Meta.cachePacket v)
  let c := positions b.val.state (Wire.names v)
  ⟨⟨b.val.state,b.val.slot,a.val.id,c.val.1,b.val.added,a.val.frames+b.val.frames+c.val.2+2⟩,
    a.ticks+b.ticks+c.ticks+3⟩

theorem process_eq (h : DeviceState M) (x : Fin M) (v : Meta.Frame (Fin M)) :
    (process h v).val = h.process v ∧ (process h v).ticks ≤ 52*Meta.metadataBits x v.info := by
  obtain ⟨id,target⟩ := identify_eq h (Wire.who v)
  obtain ⟨file,charge,_⟩ := register_eq (h.identify (Wire.who v)).state (Meta.cachePacket v)
  obtain ⟨rows,price⟩ := positions_eq
    ((h.identify (Wire.who v)).state.register (Meta.cachePacket v)).state (Wire.names v)
  have sum := Wire.combined_bits x v
  have pos := Archive.refs_le (Meta.cachePacket v)
  simp only [process,Depot.process,id,file,rows]
  exact ⟨trivial,by omega⟩

end BeeKEMVariants.Dynamic.Delivery
