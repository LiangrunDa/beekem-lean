module

public import Proofs.BeeKEMVariants.D1.Simulation.SensorTable

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Sensor

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret Oracle.OneKey.Meter ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller

open Fields (readBit readBit_ofFn bitTab bitTab_value allBelow allBelow_iff)

variable {X : Type} {e : X ↪ Word} {B b q n : X → ℕ} {r : X → Bool}
    {es : X → Edges} {ws : X → Rows} {a : X → Link} {u v : X → Word}

theorem edge_time (hes : ComputableInPolyTime es e edgesEncoding)
    (hb : ComputableInPolyTime b e encUnary) (hr : ComputableInPolyTime r e encBool) :
    ComputableInPolyTime (fun x ↦ edge (es x) (b x) (r x)) e linkEncoding := by
  have row := listGetDWithInput hes hb (empty,empty)
  exact hr.ite row.snd' row.fst'

theorem gatherBit_time (hw : ComputableInPolyTime ws e rowsEncoding)
    (ha : ComputableInPolyTime a e linkEncoding) (hq : ComputableInPolyTime q e encUnary) :
    ComputableInPolyTime (fun x ↦ gatherBit (ws x) (a x) (q x)) e encBool := by
  have row := listGetDWithInput hw (unary_sub' ha.snd' (.const 1)) []
  exact ha.fst'.ite (Fields.readBit_time.comp (row.prod hq))
    (ha.snd'.decide_eq' (unary_add' hq (.const 1)))

theorem combine_time (hB : ComputableInPolyTime B e encUnary)
    (hes : ComputableInPolyTime es e edgesEncoding) (hw : ComputableInPolyTime ws e rowsEncoding)
    (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun x ↦ combine (B x) (es x) (ws x) (b x)) e encBits := by
  have p := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have side (t : Bool) := gatherBit_time (hw.comp p) ((edge_time hes hb (.const t)).comp p) i
  exact Fields.bitTab_time hB (bool_or' (side false) (side true))

theorem step_time :
    ComputableInPolyTime (fun p : (((ℕ × Edges) × Rows) × ℕ) ↦ step p.1.1 p.1.2 p.2)
      (encProd (encProd (encProd encUnary edgesEncoding) rowsEncoding) encUnary)
      rowsEncoding := by
  have x := ComputableInPolyTime.id' (encIn :=
    encProd (encProd (encProd encUnary edgesEncoding) rowsEncoding) encUnary)
  have new := combine_time x.fst'.fst'.fst' x.fst'.fst'.snd' x.fst'.snd' x.snd'
  exact listAppend' x.fst'.snd' ((ComputableInPolyTime.cons encBits).comp
    (new.prod (.const [])))

theorem growth (cfg : ℕ × Edges) (table : Rows) (i : ℕ) :
    (rowsEncoding (step cfg table i)).length =
      (rowsEncoding table).length + (2*cfg.1+1) := by
  simp only [rowsEncoding,step,encList_append,List.length_append,encList_cons,encList_nil,
    length_delimit,List.length_nil,Nat.add_zero,encBits_apply,combine,bitTab,List.length_map,
    List.length_range]

theorem build_time (hB : ComputableInPolyTime B e encUnary)
    (hes : ComputableInPolyTime es e edgesEncoding) (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x ↦ build (B x) (es x) (n x)) e rowsEncoding := by
  have bound := unary_add' (unary_mul' (.const 2) hB) (.const 1)
  exact foldlWith_of_bounded_growth (step:=step) (hB.prod hes) (unary_range' hn)
    (.const []) step_time bound.polyBounded (fun _ _ _ _ ↦ (growth _ _ _).le)

theorem dependencies_time (hB : ComputableInPolyTime B e encUnary)
    (hes : ComputableInPolyTime es e edgesEncoding) (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun x ↦ dependencies (B x) (es x) (b x)) e encBits :=
  listGetDWithInput (build_time hB hes hB) hb []

theorem disjoint_time (hB : ComputableInPolyTime B e encUnary)
    (hu : ComputableInPolyTime u e encBits) (hv : ComputableInPolyTime v e encBits) :
    ComputableInPolyTime (fun x ↦ disjoint (B x) (u x) (v x)) e encBool := by
  have p := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have u := Fields.readBit_time.comp ((hu.comp p).prod i)
  have v := Fields.readBit_time.comp ((hv.comp p).prod i)
  exact Fields.allBelow_time hB (bool_not.comp (bool_and' u v))

end BeeKEMVariants.Dynamic.Embedding.Sensor
