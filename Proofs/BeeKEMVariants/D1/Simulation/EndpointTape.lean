module

public import Proofs.BeeKEMVariants.D1.Simulation.EndpointPort

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Endpoint

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret Oracle.OneKey.Meter ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller

open Boolean (BitLayout)
open Replay.Trials (Tapes)

abbrev Tables := (Word × Word × Word) × (Word × Word) × Word
def tablesEncoding := encProd (encProd encBits (encProd encBits encBits))
  (encProd (encProd encBits encBits) encBits)

def many (C : Local) (z l n B N : ℕ) (w : Word) : Word :=
  Fields.tab N fun i ↦ D1Exec.buildTable C z l n B (Product.part (B * (3*(l+n))) i w)

def layers (C : Local) (z l n B R H : ℕ) (w : Word) : Word :=
  Fields.tab H fun i ↦ many C z l n B R (Product.part (R * (B * (3*(l+n)))) i w)

def catalog (C : Local) (z l n B R H : ℕ) (w : Word) : Tables :=
  let v := B * (3*(l+n))
  let u := (R-1) * v
  let pool := w.take (v+(v+v))
  let fixed := (w.drop (v+(v+v))).take (u+u)
  let path := (w.drop (v+(v+v))).drop (u+u)
  ((D1Exec.buildTable C z l n B (pool.take v),
    D1Exec.buildTable C z l n B ((pool.drop v).take v),
    D1Exec.buildTable C z l n B ((pool.drop v).drop v)),
    (many C z l n B (R-1) (fixed.take u),many C z l n B (R-1) (fixed.drop u)),
    layers C z l n B R H path)

section Timing
variable {X : Type} {e : X ↪ Word} {z l n B N R H : X → ℕ} {w : X → Word}
    {C : Local} (tc : LocalTime C)
    (hz : ComputableInPolyTime z e encUnary) (hl : ComputableInPolyTime l e encUnary)
    (hn : ComputableInPolyTime n e encUnary) (hb : ComputableInPolyTime B e encUnary)
include tc hz hl hn hb

theorem many_time (hN : ComputableInPolyTime N e encUnary)
    (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun a ↦ many C (z a) (l a) (n a) (B a) (N a) (w a)) e encBits := by
  have a := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have size := unary_mul' hb (unary_mul' (.const 3) (unary_add' hl hn))
  exact Fields.tab_time hN (D1Exec.buildTable_time tc (hz.comp a) (hl.comp a)
    (hn.comp a) (hb.comp a) (Product.part_time (size.comp a) i (hw.comp a)))

variable (hr : ComputableInPolyTime R e encUnary) (hh : ComputableInPolyTime H e encUnary)
include hr hh

theorem layers_time (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun a ↦ layers C (z a) (l a) (n a) (B a) (R a) (H a) (w a))
      e encBits := by
  have a := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have size := unary_mul' hr (unary_mul' hb (unary_mul' (.const 3) (unary_add' hl hn)))
  exact Fields.tab_time hh (many_time tc (hz.comp a) (hl.comp a) (hn.comp a) (hb.comp a)
    (hr.comp a) (Product.part_time (size.comp a) i (hw.comp a)))

theorem catalog_time (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun a ↦ catalog C (z a) (l a) (n a) (B a) (R a) (H a) (w a))
      e tablesEncoding := by
  have v := unary_mul' hb (unary_mul' (.const 3) (unary_add' hl hn))
  have u := unary_mul' (unary_sub' hr (.const 1)) v
  have len := unary_add' v (unary_add' v v)
  have pool := take_time hw len
  have xy := bitsDropWithInput pool v
  have other := bitsDropWithInput hw len
  have fixed := take_time other (unary_add' u u)
  have path := bitsDropWithInput other (unary_add' u u)
  have D := D1Exec.buildTable_time tc hz hl hn hb (take_time pool v)
  have X := D1Exec.buildTable_time tc hz hl hn hb (take_time xy v)
  have Y := D1Exec.buildTable_time tc hz hl hn hb (bitsDropWithInput xy v)
  have F := many_time tc hz hl hn hb (unary_sub' hr (.const 1)) (take_time fixed u)
  have T := many_time tc hz hl hn hb (unary_sub' hr (.const 1)) (bitsDropWithInput fixed u)
  exact (D.prod (X.prod Y)).prod ((F.prod T).prod (layers_time tc hz hl hn hb hr hh path))

end Timing

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {C : Local} {z B R H N : ℕ}

def rowCode (S : Setup P bits) (W : Wire P) (z : ℕ) (x : Tapes B (Raw S z) N) :=
  Fields.arr fun i ↦ D1Exec.workCode S W z (draw S z (x i))

def layersCode (S : Setup P bits) (W : Wire P) (z : ℕ)
    (x : Boolean.Layers B (Raw S z) R H) := Fields.arr fun k ↦ rowCode S W z (x k)

def tablesCode (S : Setup P bits) (W : Wire P) (z : ℕ) (x : Boolean.Tape S z B R H) : Tables :=
  ((D1Exec.workCode S W z (draw S z x.1.1),D1Exec.workCode S W z (draw S z x.1.2.1),
    D1Exec.workCode S W z (draw S z x.1.2.2)),
    (rowCode S W z x.2.1.1,rowCode S W z x.2.1.2), layersCode S W z x.2.2)

theorem many_eq (ok : PairCorrect S W C) (x : Tapes B (Raw S z) N) :
    many C z (S.pairs z).length (bits z) B N
      ((((BitLayout.bucket (S.pairs z).length (bits z)).rows B).rows N).render x) =
    rowCode S W z x := by
  unfold many rowCode
  apply Fields.tab_eq
  intro i
  rw [← BitLayout.bucket_size]
  let v := (BitLayout.bucket (S.pairs z).length (bits z)).rows B
  change D1Exec.buildTable C z _ _ B (Product.part v.size i.val ((v.rows N).render x)) = _
  rw [BitLayout.row_part]
  exact D1Exec.buildTable_eq ok _

theorem layers_eq (ok : PairCorrect S W C) (x : Boolean.Layers B (Raw S z) R H) :
    layers C z (S.pairs z).length (bits z) B R H
      (((((BitLayout.bucket (S.pairs z).length (bits z)).rows B).rows R).rows H).render x) =
    layersCode S W z x := by
  unfold layers layersCode
  apply Fields.tab_eq
  intro k
  rw [← BitLayout.bucket_size]
  let v := ((BitLayout.bucket (S.pairs z).length (bits z)).rows B).rows R
  change many C z _ _ B R (Product.part v.size k.val ((v.rows H).render x)) = _
  rw [BitLayout.row_part]
  exact many_eq ok _

theorem catalog_eq (ok : PairCorrect S W C) (t : Bits (Boolean.count S z B R H)) :
    catalog C z (S.pairs z).length (bits z) B R H (List.ofFn t) =
      tablesCode S W z (Boolean.unroll S z B R H t) := by
  let l := (S.pairs z).length
  let n := bits z
  let v := (BitLayout.bucket l n).rows B
  let u := v.rows (R-1)
  let pool := v.pair (v.pair v)
  let rest := (u.pair u).pair ((v.rows R).rows H)
  let x := Boolean.unroll S z B R H t
  have whole : List.ofFn t = (pool.pair rest).render x := ((pool.pair rest).render_parse t).symm
  have vv : B * (3 * (l+n)) = v.size := by rw [← BitLayout.bucket_size]; rfl
  have uu : (R-1)*v.size = u.size := rfl
  have pp : v.size+(v.size+v.size) = pool.size := rfl
  have ff : u.size+u.size = (u.pair u).size := rfl
  change catalog C z l n B R H (List.ofFn t) = tablesCode S W z x
  simp only [catalog,vv,uu,pp,ff,whole,BitLayout.pair_left,BitLayout.pair_right]
  simp only [pool,rest,BitLayout.pair_left,BitLayout.pair_right]
  exact congrArg₂ Prod.mk
    (congrArg₂ Prod.mk (D1Exec.buildTable_eq ok _) (congrArg₂ Prod.mk
      (D1Exec.buildTable_eq ok _) (D1Exec.buildTable_eq ok _)))
    (congrArg₂ Prod.mk (congrArg₂ Prod.mk (many_eq ok _) (many_eq ok _)) (layers_eq ok _))

end BeeKEMVariants.Dynamic.Embedding.Endpoint
