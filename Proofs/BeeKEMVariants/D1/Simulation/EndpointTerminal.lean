module

public import Proofs.BeeKEMVariants.D1.Simulation.EndpointOne

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Endpoint

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret Oracle.OneKey.Meter ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller

open UniformEntry

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z B R H : ℕ} {A : Type} {L : Program B (P z).PK (P z).SK (Bits (bits z)) A}
    {G : Goal B A} {q : Header} {E : Engine}

def fields : EndPoint B R → EndFields
  | .personal b u i => ((b.val,false),u.val,i.val)
  | .internal c j i => ((c.val,true),j.val,i.val)

variable (ok : Exact E q S W z L G)
    (a : Address B R H) (v : Input (P z)) (w : Boolean.Tape S z B R H)
include ok

local notation "pkg" => bundle S W z q a v w
local notation "ctl" => Boolean.controller S z L G a a.depth.le
local notation "lane" => D1Exec.laneCode S W z
local notation "work" => D1Exec.workCode S W z
local notation "treeAt" => tree (primitive S z) L

theorem Exact.keyed_eq (b u : Fin B) (d : Env B (MaterialAt P bits z)) :
    (decide ((E.run ((q,lane d),b.val,a.side)).2.1 = (false,u.val+1)) &&
      decide (pick E pkg (lane d) = b.val+1)) = keyed treeAt ctl.1 a.side b u d := by
  rw [ok d b a.side,ok.pick_eq a v w d,answer,keyed]
  cases (treeAt).edge a.side b d <;>
    simp [Loop.link,Loop.tag_eq,Fin.val_inj]

theorem Exact.personal_eq (b u : Fin B) (i : Fin R) :
    personal E pkg b.val u.val i.val =
      (Trials.leaf (generate S z) treeAt ctl.1 R a.side i.val (low a.side) b u
        (plain (supply z (draw S z w.1.2.1) u v.recipient))
        (Boolean.box S z L a.side v b w.1.2.2)
        (Trials.toLocal i.isLt w.2.1)).map fun hit ↦ lane hit.2 := by
  have hs : (pkg).side = a.side := rfl
  have hc : (pkg).count = B := rfl
  have hq : (pkg).1 = q := rfl
  simp only [personal,hs,hc,hq,supplied_eq,D1Exec.plain_eq,ok.keyed_eq,
    ok.embedded_eq,ok.one_eq,Trials.leaf]
  split <;> rfl

theorem Exact.next_eq (c : Fin B) (i : Fin R) (d : Env B (MaterialAt P bits z)) :
    next E pkg i.val (lane d) =
      (Trials.next (generate S z) ctl.1 R a.side i.val (low a.side) d
        (Boolean.box S z L a.side v ((ctl.1 d).getD c) w.1.2.2)
        (Trials.toLocal i.isLt w.2.1)).map fun hit ↦ lane hit.2 := by
  rw [next,ok.pick_eq a v w d,Trials.next]
  cases h : ctl.1 d with
  | none => rfl
  | some b =>
    simp only [Loop.tag,Option.elim_some,Nat.add_eq_zero_iff,one_ne_zero,and_false,
      ↓reduceIte,Nat.add_sub_cancel,Option.getD_some,Option.bind_some]
    rw [ok.embedded_eq,ok.one_eq]

theorem Exact.descend_eq (d : Env B (MaterialAt P bits z)) (c : Fin B) :
    selected E pkg true (lane d) = c.val+1 ↔ down treeAt ctl.1 a.side d = some c := by
  rw [ok.selected_eq,Loop.tag_eq]
  rfl

theorem Exact.enter_eq (c : Fin B) (j i : Fin R) (d : Env B (MaterialAt P bits z))
    (x : Work P bits z B) :
    (if selected E pkg true (lane d) = c.val+1 then
      if (seek E pkg true c.val 2 (lane d) (pkg).tables.2.1.1 0 j.val).isNone then
        let e := D1Exec.start B c.val 2 (lane d) (work x)
        if selected E pkg true e = c.val+1 then next E pkg i.val e else none
      else none
    else none) =
      (Trials.inner (generate S z) treeAt ctl.1 R a.side i.val (low a.side) d c j.val x
        (Boolean.box S z L a.side v ((ctl.1 (start d c 2 x)).getD c) w.1.2.2)
        (Trials.toNested i.isLt j.isLt w.2.1)).map fun hit ↦ lane hit.2 := by
  have begin : D1Exec.start B c.val 2 (lane d) (work x) = lane (start d c 2 x) :=
    D1Exec.start_eq d c 2 x
  simp only [begin,ok.descend_eq a v w,ok.outer_before a v w c j i d,Trials.inner,trial]
  by_cases first : down treeAt ctl.1 a.side d = some c
  · simp only [first,↓reduceIte]
    split
    · by_cases second : down treeAt ctl.1 a.side (start d c 2 x) = some c
      · simp only [second,↓reduceIte,Option.bind_some]
        exact ok.next_eq a v w c i _
      simp only [second,↓reduceIte,Option.bind_none,Option.map_none]
    rfl
  simp only [first,↓reduceIte,Option.map_none]

theorem Exact.internal_eq (c : Fin B) (j i : Fin R) :
    internal E pkg c.val j.val i.val =
      let d := plain (draw S z w.1.1)
      let x := supply z (draw S z w.1.2.1) c v.recipient
      let b := (ctl.1 (start d c 2 x)).getD c
      (Trials.inner (generate S z) treeAt ctl.1 R a.side i.val (low a.side) d c j.val x
        (Boolean.box S z L a.side v b w.1.2.2)
        (Trials.toNested i.isLt j.isLt w.2.1)).map fun hit ↦ lane hit.2 := by
  have hc : (pkg).count = B := rfl
  have hd : (pkg).tables.1.1 = work (draw S z w.1.1) := rfl
  simp only [internal,hc,hd,D1Exec.plain_eq,supplied_eq]
  exact ok.enter_eq a v w c j i _ _

theorem Exact.finish_eq (t : EndPoint B R) :
    run E pkg (fields t) = Boolean.finish S z L ctl.1 ctl.2 a.side t v w := by
  cases t with
  | personal b u i =>
    change conclude E pkg (personal E pkg b.val u.val i.val) = _
    rw [ok.personal_eq,ok.conclude_eq]
    rfl
  | internal c j i =>
    change conclude E pkg (internal E pkg c.val j.val i.val) = _
    rw [ok.internal_eq]
    exact ok.conclude_eq a v w _

theorem Exact.run_eq :
    run E pkg (fields a.target) = Boolean.run S z L G a v w :=
  ok.finish_eq a v w a.target

end BeeKEMVariants.Dynamic.Embedding.Endpoint
