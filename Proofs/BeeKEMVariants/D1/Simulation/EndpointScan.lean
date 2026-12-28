module

public import Proofs.BeeKEMVariants.D1.Simulation.EndpointTime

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

def bundle (S : Setup P bits) (W : Wire P) (z : ℕ) (q : Header) (a : Address B R H)
    (v : Input (P z)) (w : Boolean.Tape S z B R H) : Bundle :=
  (q,(B,R),(a.path,a.side),Wire.keyInput S W frame z v,tablesCode S W z w)

def picker (S : Setup P bits) (z : ℕ)
    (L : Program B (P z).PK (P z).SK (Bits (bits z)) A) (G : Goal B A) (a : Address B R H)
    (descend : Bool) : Select B (MaterialAt P bits z) :=
  let u := (Boolean.controller S z L G a a.depth.le).1
  if descend then down (tree (primitive S z) L) u a.side else u

theorem scan_map {X Y Z : Type} (f : X → Option Y) (g : Y → Z)
    (n : ℕ) (w : Fin n → X) :
    (Trials.scan f n w).map g = Trials.scan (fun x ↦ (f x).map g) n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Trials.scan,Trials.scan]
    cases f (w 0) with
    | some y => rfl
    | none => exact ih (fun j ↦ w j.succ)

theorem lo_eq (r : Bool) : lo r = (Replay.low r).val := by cases r <;> rfl
theorem hi_eq (r : Bool) : hi r = (Replay.high r).val := by cases r <;> rfl

variable (ok : Exact E q S W z L G)
    (a : Address B R H) (v : Input (P z)) (w : Boolean.Tape S z B R H)
include ok

local notation "pkg" => bundle S W z q a v w
local notation "ctl" => Boolean.controller S z L G a a.depth.le
local notation "lane" => D1Exec.laneCode S W z
local notation "work" => D1Exec.workCode S W z
local notation "treeAt" => tree (primitive S z) L

theorem Exact.pick_eq (d : Env B (MaterialAt P bits z)) :
    pick E pkg (lane d) = Loop.tag (ctl.1 d) :=
  Loop.controller_pick S z L G a w.2.2 d a.depth.le (ok.faithful a w.2.2 d)

theorem Exact.selected_eq (descend : Bool) (d : Env B (MaterialAt P bits z)) :
    selected E pkg descend (lane d) = Loop.tag (picker S z L G a descend d) := by
  rw [selected,ok.pick_eq a v w]
  cases descend with
  | false => rfl
  | true =>
    simp only [picker,↓reduceIte,down]
    cases h : ctl.1 d with
    | none => rfl
    | some b =>
      have step : (E.run (((pkg).1,lane d),b.val,(pkg).side)).2.1 =
          Loop.link ((treeAt).edge a.side b d) :=
        congrArg (fun out : Reply ↦ out.2.1) (ok d b a.side)
      simp only [Loop.tag,Option.elim_some,Option.bind_some,Nat.add_sub_cancel,
        Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,step]
      cases (treeAt).edge a.side b d <;> rfl

theorem Exact.embedded_eq (b : Fin B) (d : Env B (MaterialAt P bits z)) :
    embedded E pkg b.val (lane d) = work (Boolean.box S z L a.side v b w.1.2.2) := by
  have role : (E.run (((pkg).1,lane d),b.val,(pkg).side)).2.2 = D1Exec.isSession (L.role b) :=
    congrArg (fun out : Reply ↦ out.2.2) (ok d b a.side)
  rw [embedded,role]
  exact D1Exec.replaceTable_eq L b a.side v w.1.2.2

omit ok in
theorem supplied_eq (b : Fin B) :
    (pkg).supplied b.val = work (supply z (draw S z w.1.2.1) b v.recipient) :=
  D1Exec.supplyTable_eq b v _

theorem Exact.seek_eq (descend : Bool) (b : Fin B) (s : Rule)
    (d : Env B (MaterialAt P bits z)) (bank : Word) (off n : ℕ)
    (rows : Trials.Tapes B (Raw S z) n)
    (reads : ∀ j : Fin n, Fields.get bank (off+j.val) = work (draw S z (rows j))) :
    seek E pkg descend b.val s.val (lane d) bank off n =
      (Trials.scan (attempt (generate S z) (picker S z L G a descend) b s d) n rows).map
        lane := by
  rw [scan_map,seek]
  symm
  apply Loop.scan_find
  intro i
  have generated : candidate (pkg).count b.val s.val (lane d) bank off i.val =
      lane (start d b s (draw S z (rows i))) := by
    rw [candidate,reads i]
    exact D1Exec.start_eq _ _ _ _
  rw [generated,ok.selected_eq,attempt,trial]
  change (if picker S z L G a descend (start d b s (draw S z (rows i))) = some b then
    some (start d b s (draw S z (rows i))) else none).map lane = _
  simp only [decide_eq_true_eq,Loop.tag_eq]
  split <;> rfl

theorem Exact.conclude_eq (hit : Trials.Hit B (MaterialAt P bits z)) :
    conclude E pkg (hit.map fun y ↦ lane y.2) = Trials.observe ctl.2 hit w.2.2 := by
  cases hit with
  | none => rfl
  | some y =>
    exact Loop.controller_score S z L G a w.2.2 y.2 a.depth.le
      (ok.faithful a w.2.2 y.2) y.1

end BeeKEMVariants.Dynamic.Embedding.Endpoint
