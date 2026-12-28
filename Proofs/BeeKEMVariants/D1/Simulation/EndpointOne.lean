module

public import Proofs.BeeKEMVariants.D1.Simulation.EndpointScan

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

theorem before_rows (f : Trials.Fixed B (Raw S z) R) (i : Fin R) (j : Fin i.val) :
    Fields.get (rowCode S W z f.2) (0+j.val) =
      D1Exec.workCode S W z (draw S z ((Trials.toLocal i.isLt f).1 j)) := by
  rw [Nat.zero_add]
  have hj : j.val < R-1 := by omega
  rw [rowCode,Fields.get_arr_of_lt _ hj]
  rfl

theorem after_rows (f : Trials.Fixed B (Raw S z) R) (i : Fin R) (j : Fin (R-1-i.val)) :
    Fields.get (rowCode S W z f.2) (i.val+j.val) =
      D1Exec.workCode S W z (draw S z ((Trials.toLocal i.isLt f).2 j)) := by
  have hj : i.val+j.val < R-1 := by omega
  rw [rowCode,Fields.get_arr_of_lt _ hj]
  rfl

theorem outer_rows (f : Trials.Fixed B (Raw S z) R) (i j : Fin R) (u : Fin j.val) :
    Fields.get (rowCode S W z f.1) (0+u.val) =
      D1Exec.workCode S W z (draw S z ((Trials.toNested i.isLt j.isLt f).1 u)) := by
  rw [Nat.zero_add]
  have hu : u.val < R-1 := by omega
  rw [rowCode,Fields.get_arr_of_lt _ hu]
  rfl

variable (ok : Exact E q S W z L G)
    (a : Address B R H) (v : Input (P z)) (w : Boolean.Tape S z B R H)
include ok

local notation "pkg" => bundle S W z q a v w
local notation "ctl" => Boolean.controller S z L G a a.depth.le
local notation "lane" => D1Exec.laneCode S W z
local notation "work" => D1Exec.workCode S W z
local notation "treeAt" => tree (primitive S z) L

theorem Exact.before (b : Fin B) (i : Fin R) (d : Env B (MaterialAt P bits z)) :
    (seek E pkg false b.val (lo a.side) (lane d) (pkg).tables.2.1.2 0 i.val).isNone =
      Trials.failed (generate S z) ctl.1 i.val (low a.side) b d
        (Trials.toLocal i.isLt w.2.1).1 := by
  rw [lo_eq,ok.seek_eq a v w false b (low a.side) d (pkg).tables.2.1.2 _ _
    (Trials.toLocal i.isLt w.2.1).1 (before_rows w.2.1 i),Option.isNone_map]
  rfl

theorem Exact.after (b : Fin B) (i : Fin R) (d : Env B (MaterialAt P bits z)) :
    seek E pkg false b.val (hi a.side) (lane d) (pkg).tables.2.1.2 i.val (R-1-i.val) =
      (Trials.retry (generate S z) ctl.1 (R-1-i.val) (high a.side) b d
        (Trials.toLocal i.isLt w.2.1).2).map fun y ↦ lane y.2 := by
  rw [hi_eq,ok.seek_eq a v w false b (high a.side) d (pkg).tables.2.1.2 _ _
    (Trials.toLocal i.isLt w.2.1).2 (after_rows w.2.1 i),Trials.retry,Option.map_map]
  rfl

theorem Exact.outer_before (c : Fin B) (j i : Fin R) (d : Env B (MaterialAt P bits z)) :
    (seek E pkg true c.val 2 (lane d) (pkg).tables.2.1.1 0 j.val).isNone =
      Trials.failed (generate S z) (down treeAt ctl.1 a.side) j.val 2 c d
        (Trials.toNested i.isLt j.isLt w.2.1).1 := by
  have eq := ok.seek_eq a v w true c 2 d (pkg).tables.2.1.1 0 j.val
    (Trials.toNested i.isLt j.isLt w.2.1).1 (outer_rows w.2.1 i j)
  exact (congrArg Option.isNone eq).trans Option.isNone_map

theorem Exact.one_eq (b : Fin B) (i : Fin R) (d : Env B (MaterialAt P bits z))
    (y : Work P bits z B) :
    one E pkg b.val i.val (lane d) (work y) =
      (Trials.one (generate S z) ctl.1 R a.side i.val (low a.side) b d y
        (Trials.toLocal i.isLt w.2.1)).map fun hit ↦ lane hit.2 := by
  have hs : (pkg).side = a.side := rfl
  have hc : (pkg).count = B := rfl
  have hr : (pkg).retries = R := rfl
  simp only [one,hs,hc,hr,ok.before a v w b i d,Trials.one,ok.after a v w b i d]
  rw [lo_eq,D1Exec.start_eq,ok.selected_eq,trial]
  have sel : picker S z L G a false = ctl.1 := rfl
  simp only [sel,Loop.tag_eq]
  split_ifs <;> rfl

end BeeKEMVariants.Dynamic.Embedding.Endpoint
