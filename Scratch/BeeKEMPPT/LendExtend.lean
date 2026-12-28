module

public import Scratch.BeeKEMPPT.LendBooks

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r L : Nat → Nat}
    {S : Setup P bits} {W : Wire P} {G : Books m q L}

local notation "H" => Varying.height q
local notation "N" => Moving.size L H

def enrich (p : Inputs S W m q r) (u : Printed G) (x : Layers.Cell) : Layers.Cell :=
  let extra := u.extra (Moving.name q x)
  let bank := fetch p ((Moving.zAt x, extra), left (right x.2.2))
  let tape := pair x.1.1.1.2 bank
  ((((x.1.1.1.1, tape), x.1.1.2), x.1.2), x.2)

theorem enrich_time (p : Inputs S W m q r) (u : Printed G) :
    ComputableInPolyTime (enrich p u) Layers.cellEnc Layers.cellEnc := by
  have extra := u.fast.comp (Moving.name_time p)
  have side := left_time (right_time Moving.rest_time.snd')
  have bank := (fetch_time p).comp ((Moving.zAt_time.prod extra).prod side)
  have card := Moving.card_time
  have tape := pair_time card.fst'.snd' bank
  exact (((card.fst'.fst'.prod tape).prod card.snd').prod Moving.label_time.snd').prod
    Moving.rest_time

theorem enrich_value (p : Inputs S W m q r) (u : Printed G) (t : Layers.Seat m q r)
    (l : Fin (N t.z)) (ps : Fin (Wide.count (m t.z) (q t.z) (H t.z)) → (P t.z).PK)
    (s : Plain.Tapes P bits m q H t.z) (aux : (P t.z).PK)
    (vs : Fin (H t.z) → Version (P t.z)) (keys : Fin (H t.z) → (P t.z).DK) :
    let F := G.cover t.z t.k t.i (Moving.index t l).1
    let w := flexViewCode S W t.z ps (p.reserve.code t.z s) aux vs keys
    enrich p u (Layers.address (L := N) t l w) =
      Layers.address (L := N) (extend t S
        (funds F (Varying.positive q t.z) (S.fill t.z) s.1.1.1)) l w := by
  intro F w
  have source : left (right w) = p.reserve.code t.z s := by
    simp only [w, flexViewCode, right_pair, left_pair]
  rw [enrich, Moving.name_value, u.exact]
  dsimp only [Layers.address, Moving.zAt, Layers.card, extend]
  rw [source, fetch_value, joint_value]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend
