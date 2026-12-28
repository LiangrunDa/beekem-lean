module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireView

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire

variable {α β γ A : Type} {Q M n i j k l : ℕ} {x : Fin M} {q : Fin Q}
  {e f : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}
  {order : Fin Q → List ℕ}
variable (pk : α → Word) (box : γ → Word)

def mapped (p : Packet Q M α γ) : Packet Q M Word Word :=
  ⟨p.id,p.event,represent pk box p.patch,p.op⟩

theorem render_eq (s : Site Q M α γ) (x : Fin M) (p : Packet Q M α γ) :
    (archive pk box s).render x p.id p.event p.op =
      s.render x p.id p.event p.op := by
  cases p.op <;> rfl

theorem apply_eq (s : Site Q M α γ) (x : Fin M) (p : Packet Q M α γ) :
    (archive pk box s).applyOne x (mapped pk box p) =
      archive pk box (s.applyOne x p) := by
  dsimp only [Site.applyOne,mapped]
  rw [render_eq]
  cases s.render x p.id p.event p.op with
  | none => rfl
  | some hdr => exact (archive_commit pk box s _ _ _).symm

theorem device_eq (s : Device Q M α β γ) (x : Fin M) (id : Fin Q)
    (msg : Named M α γ) :
    (deviceView pk box s).receive x id (shown pk box msg) =
      deviceView pk box (s.receive x id msg) := by
  let loc := (s.names.insert msg.label id).resolve id
  have eq : (shown pk box msg).parse loc = mapped pk box (msg.parse loc) := rfl
  dsimp only [Device.receive,deviceView]
  rw [show (shown pk box msg).label = msg.label from rfl,eq,apply_eq]

theorem station_eq (s : Station Q M α β γ) (x : Fin M) (msg : Named M α γ) :
    (station pk box s).receive x (shown pk box msg) =
      (s.receive x msg).map (station pk box) := by
  rw [Station.receive,Station.receive]
  rw [show (station pk box s).size = s.size from rfl]
  split
  · rw [show (station pk box s).device = deviceView pk box s.device from rfl,device_eq]
    rfl
  rfl

theorem store_count (xs : Patch α γ) (M : ℕ) :
    stores M (represent pk box xs) = stores M xs := by
  induction xs with
  | nil => rfl
  | cons hd tail ih =>
    obtain ⟨off,r⟩ := hd
    change stores M ((off,render pk box r)::represent pk box tail) = _
    rw [stores,stores,ih]

theorem charge_eq (s : Site Q M α γ) (x : Fin M) (p : Packet Q M α γ) (reading : Meter) :
    (archive pk box s).charge x (mapped pk box p) reading = s.charge x p reading := by
  have price : (archive pk box s).prepare x (mapped pk box p) = s.prepare x p := by
    dsimp only [Site.prepare,mapped,Packet.reads]
    cases p.op <;> rfl
  rw [Site.charge,Site.charge,price]
  dsimp only [mapped]
  rw [store_count,represent,List.length_map]

end BeeKEMVariants.Dynamic.D1ReadWire
