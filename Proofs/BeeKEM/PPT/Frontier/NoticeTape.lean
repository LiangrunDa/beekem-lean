module

public import Proofs.BeeKEM.PPT.Frontier.NoticeBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Notice

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window
open Layers (Seat Cell cellEnc)

variable {P : Nat → Suite} {bits m q r s : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {Y : Signal P q r s}

def extend (Y : Signal P q r s) (t : Seat m q r)
    (ids : Wide.Slot (q t.z) → (P t.z).PK) : Seat m q (Extra.width r s) :=
  ⟨t.z,t.k,Extra.join r s t.z (t.a,Y t.z t.k t.a t.i ids),t.i,t.j,t.b⟩

def amend (u : Prints W m Y) (x : Cell) : Cell :=
  let tags := Host.tags q true (Moving.prepare (x,default))
  let tape := u.read (x.1.1,tags)
  ((((x.1.1.1.1,tape),x.1.1.2),x.1.2),x.2)

theorem amend_time (p : Inputs S W m q r) (u : Prints W m Y) :
    ComputableInPolyTime (amend u) cellEnc cellEnc := by
  have replay := Moving.prepare_time.comp
    ((ComputableInPolyTime.id' (encIn := cellEnc)).prod (.const default))
  have tags := (Host.tags_time p true).comp replay
  have card := Moving.card_time
  have tape := u.time.comp (card.prod tags)
  exact (((card.fst'.fst'.prod tape).prod card.snd').prod Moving.label_time.snd').prod
    Moving.rest_time

theorem amend_value (p : Inputs S W m q r) (u : Prints W m Y) (t : Seat m q r)
    {n : Nat} (a : Fin n)
    (ps : Wide.Index (m t.z) (q t.z) (Varying.height q t.z) → (P t.z).PK)
    (side : Plain.Reserve (P t.z) (bits t.z) (m t.z) (q t.z) (Varying.height q t.z))
    (aux : (P t.z).PK)
    (vs : Fin (Varying.height q t.z) → Version (P t.z))
    (keys : Fin (Varying.height q t.z) → (P t.z).DK) :
    let w := flexViewCode S W t.z ps (p.reserve.code t.z side) aux vs keys
    amend u (Layers.address (L := fun _ ↦ n) t a w) =
      Layers.address (L := fun _ ↦ n) (extend Y t (Function.update (Derived.tags side.1.1.1) t.j aux)) a w := by
  intro w
  let ids := Function.update (Derived.tags side.1.1.1) t.j aux
  have tags : Host.tags q true (Moving.prepare (Layers.address (L := fun _ ↦ n) t a w,default)) =
      publicCode W t.z ids :=
    (Layers.Scene.flexible p t ps side aux vs keys (Training.blank _ _)).labels
  rw [amend, tags]
  dsimp only [Layers.address]
  rw [u.value]
  rfl

theorem amend_address (p : Inputs S W m q r) (u : Prints W m Y) (t : Seat m q r)
    {L : Nat → Nat} (a : Fin (L t.z))
    (ps : Wide.Index (m t.z) (q t.z) (Varying.height q t.z) → (P t.z).PK)
    (side : Plain.Reserve (P t.z) (bits t.z) (m t.z) (q t.z) (Varying.height q t.z))
    (aux : (P t.z).PK)
    (vs : Fin (Varying.height q t.z) → Version (P t.z))
    (keys : Fin (Varying.height q t.z) → (P t.z).DK) :
    let w := flexViewCode S W t.z ps (p.reserve.code t.z side) aux vs keys
    amend u (Layers.address (L := L) t a w) =
      Layers.address (L := L) (extend Y t (Function.update (Derived.tags side.1.1.1) t.j aux)) a w :=
  amend_value p u t a ps side aux vs keys

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Notice
