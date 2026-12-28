module

public import Proofs.BeeKEMVariants.D1.Simulation.EndpointRun

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Endpoint

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret Oracle.OneKey.Meter ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller

abbrev Bundle := Header × (ℕ × ℕ) × (D1Index.Path × Bool) × Word × Tables
abbrev EndFields := (ℕ × Bool) × ℕ × ℕ

def bundleEncoding := encProd headerEncoding (encProd (encProd encUnary encUnary)
  (encProd (encProd D1Index.pathEncoding encBool) (encProd encBits tablesEncoding)))
def endEncoding := encProd (encProd encUnary encBool) (encProd encUnary encUnary)

namespace Bundle
def count (x : Bundle) := x.2.1.1
def retries (x : Bundle) := x.2.1.2
def path (x : Bundle) := x.2.2.1.1
def side (x : Bundle) := x.2.2.1.2
def hk (x : Bundle) := x.2.2.2.1
def tables (x : Bundle) := x.2.2.2.2
def init (x : Bundle) (d : Word) : Checkpoint := (x.1,x.count,x.tables.2.2,d)
def supplied (x : Bundle) (q : ℕ) := D1Exec.supplyTable x.count q x.hk x.tables.1.2.1
end Bundle

variable (E : Engine) (x : Bundle)

def pick (d : Word) := Loop.select (sensor E) (x.init d) x.count [] x.path

def selected (descend : Bool) (d : Word) :=
  let b := pick E x d
  if descend then
    if b = 0 then 0 else
      let c := (E.run ((x.1,d),b-1,x.side)).2.1
      if c.1 then c.2 else 0
  else b

def embedded (b : ℕ) (d : Word) :=
  D1Exec.replaceTable x.count b (E.run ((x.1,d),b,x.side)).2.2 x.side x.hk x.tables.1.2.2

def candidate (B b s : ℕ) (d bank : Word) (offset i : ℕ) :=
  D1Exec.start B b s d (Fields.get bank (offset+i))

def seek (descend : Bool) (b s : ℕ) (d bank : Word) (offset n : ℕ) : Option Word :=
  let lane := candidate x.count b s d bank offset
  let j := (List.range n).find? fun i ↦ decide (selected E x descend (lane i) = b+1)
  j.map lane

def lo (r : Bool) : ℕ := if r then 1 else 0
def hi (r : Bool) : ℕ := if r then 2 else 1

def one (b i : ℕ) (d y : Word) : Option Word :=
  let block := x.tables.2.1.2
  if (seek E x false b (lo x.side) d block 0 i).isNone then
    let e := D1Exec.start x.count b (lo x.side) d y
    if selected E x false e = b+1 then some e
    else seek E x false b (hi x.side) d block i (x.retries-1-i)
  else none

def personal (b q i : ℕ) : Option Word :=
  let d := D1Exec.plain x.count (x.supplied q)
  let c := (E.run ((x.1,d),b,x.side)).2.1
  if decide (c = (false,q+1)) && decide (pick E x d = b+1) then
    one E x b i d (embedded E x b d)
  else none

def next (i : ℕ) (e : Word) : Option Word :=
  let p := pick E x e
  if p = 0 then none else one E x (p-1) i e (embedded E x (p-1) e)

def internal (c j i : ℕ) : Option Word :=
  let d := D1Exec.plain x.count x.tables.1.1
  if selected E x true d = c+1 then
    if (seek E x true c 2 d x.tables.2.1.1 0 j).isNone then
      let e := D1Exec.start x.count c 2 d (x.supplied c)
      if selected E x true e = c+1 then next E x i e else none
    else none
  else none

def terminal (u : EndFields) : Option Word :=
  if u.1.2 then internal E x u.1.1 u.2.1 u.2.2 else personal E x u.1.1 u.2.1 u.2.2

def conclude (hit : Option Word) : Bool :=
  if hit.isSome then Loop.evaluate (sensor E) (x.init (hit.getD []),x.count,x.retries,x.path)
  else false

def run (u : EndFields) := conclude E x (terminal E x u)

section Time
variable {X : Type} {e : X ↪ Word} {t : X → Bundle} {a b c i j s offset n : X → ℕ}
    {d y bank : X → Word} {descend : X → Bool} {hit : X → Option Word} {u : X → EndFields}
    (ht : ComputableInPolyTime t e bundleEncoding)

include ht

theorem init_time (hd : ComputableInPolyTime d e encBits) :
    ComputableInPolyTime (fun v ↦ (t v).init (d v)) e checkpointEncoding :=
  ht.fst'.prod (ht.snd'.fst'.fst'.prod (ht.snd'.snd'.snd'.snd'.snd'.snd'.prod hd))

theorem supplied_time (ha : ComputableInPolyTime a e encUnary) :
    ComputableInPolyTime (fun v ↦ (t v).supplied (a v)) e encBits :=
  D1Exec.supplyTable_time ht.snd'.fst'.fst' ha ht.snd'.snd'.snd'.fst'
    ht.snd'.snd'.snd'.snd'.fst'.snd'.fst'

theorem pick_time (hd : ComputableInPolyTime d e encBits) :
    ComputableInPolyTime (fun v ↦ pick E (t v) (d v)) e encUnary :=
  (sensor_time E).select (init_time ht hd) ht.snd'.fst'.fst' (.const []) ht.snd'.snd'.fst'.fst'

theorem selected_time (hdesc : ComputableInPolyTime descend e encBool)
    (hd : ComputableInPolyTime d e encBits) :
    ComputableInPolyTime (fun v ↦ selected E (t v) (descend v) (d v)) e encUnary := by
  have p := pick_time E ht hd
  have child := (E.time.comp ((ht.fst'.prod hd).prod
    ((unary_sub' p (.const 1)).prod ht.snd'.snd'.fst'.snd'))).snd'.fst'
  exact hdesc.ite ((p.decide_eq' (.const 0)).ite_decide (.const 0)
    (child.fst'.ite child.snd' (.const 0))) p

theorem embedded_time (hb : ComputableInPolyTime b e encUnary)
    (hd : ComputableInPolyTime d e encBits) :
    ComputableInPolyTime (fun v ↦ embedded E (t v) (b v) (d v)) e encBits := by
  have side := ht.snd'.snd'.fst'.snd'
  have role := (E.time.comp ((ht.fst'.prod hd).prod (hb.prod side))).snd'.snd'
  exact D1Exec.replaceTable_time ht.snd'.fst'.fst' hb role side ht.snd'.snd'.snd'.fst'
    ht.snd'.snd'.snd'.snd'.fst'.snd'.snd'

theorem seek_time (hdesc : ComputableInPolyTime descend e encBool)
    (hb : ComputableInPolyTime b e encUnary) (hs : ComputableInPolyTime s e encUnary)
    (hd : ComputableInPolyTime d e encBits) (hbank : ComputableInPolyTime bank e encBits)
    (hoff : ComputableInPolyTime offset e encUnary) (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun v ↦ seek E (t v) (descend v) (b v) (s v) (d v) (bank v)
      (offset v) (n v)) e (encOption encBits) := by
  have v := ComputableInPolyTime.fst e encUnary
  have idx := ComputableInPolyTime.snd e encUnary
  have row := Fields.get_time (hbank.comp v) (unary_add' (hoff.comp v) idx)
  have lane := D1Exec.start_time (ht.snd'.fst'.fst'.comp v) (hb.comp v) (hs.comp v)
    (hd.comp v) row
  have sel := selected_time E (ht.comp v) (hdesc.comp v) lane
  have found := findWith (sel.decide_eq' (unary_add' (hb.comp v) (.const 1))) id'
    (unary_range' hn)
  exact optionMapWithInput found lane

theorem one_time (hb : ComputableInPolyTime b e encUnary)
    (hi : ComputableInPolyTime i e encUnary) (hd : ComputableInPolyTime d e encBits)
    (hy : ComputableInPolyTime y e encBits) :
    ComputableInPolyTime (fun v ↦ one E (t v) (b v) (i v) (d v) (y v)) e
      (encOption encBits) := by
  have side := ht.snd'.snd'.fst'.snd'
  have low := side.ite (ComputableInPolyTime.const (encOut:=encUnary) 1) (.const 0)
  have high := side.ite (ComputableInPolyTime.const (encOut:=encUnary) 2) (.const 1)
  have block := ht.snd'.snd'.snd'.snd'.snd'.fst'.snd'
  have before := seek_time E ht (.const false) hb low hd block (.const 0) hi
  have given := D1Exec.start_time ht.snd'.fst'.fst' hb low hd hy
  have matched := (selected_time E ht (.const false) given).decide_eq' (unary_add' hb (.const 1))
  have rest := unary_sub' (unary_sub' ht.snd'.fst'.snd' (.const 1)) hi
  have after := seek_time E ht (.const false) hb high hd block hi rest
  exact (optionIsNone before).ite (matched.ite_decide ((optionSome encBits).comp given) after)
    (.const none)

theorem personal_time (hb : ComputableInPolyTime b e encUnary)
    (hc : ComputableInPolyTime c e encUnary) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun v ↦ personal E (t v) (b v) (c v) (i v)) e
      (encOption encBits) := by
  have d := D1Exec.plain_time ht.snd'.fst'.fst' (supplied_time ht hc)
  have reply := E.time.comp ((ht.fst'.prod d).prod (hb.prod ht.snd'.snd'.fst'.snd'))
  have leaf := reply.snd'.fst'.decide_eq' ((ComputableInPolyTime.const (encOut:=encBool) false).prod (unary_add' hc (.const 1)))
  have atB := (pick_time E ht d).decide_eq' (unary_add' hb (.const 1))
  exact (bool_and' leaf atB).ite (one_time E ht hb hi d (embedded_time E ht hb d)) (.const none)

theorem next_time (hi : ComputableInPolyTime i e encUnary)
    (hd : ComputableInPolyTime d e encBits) :
    ComputableInPolyTime (fun v ↦ next E (t v) (i v) (d v)) e (encOption encBits) := by
  have tag := pick_time E ht hd
  have b := unary_sub' tag (.const 1)
  exact (tag.decide_eq' (.const 0)).ite_decide (.const none)
    (one_time E ht b hi hd (embedded_time E ht b hd))

theorem internal_time (hc : ComputableInPolyTime c e encUnary)
    (hj : ComputableInPolyTime j e encUnary) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun v ↦ internal E (t v) (c v) (j v) (i v)) e
      (encOption encBits) := by
  have d := D1Exec.plain_time ht.snd'.fst'.fst' ht.snd'.snd'.snd'.snd'.fst'.fst'
  have expected := unary_add' hc (.const 1)
  have outer := (selected_time E ht (.const true) d).decide_eq' expected
  have block := ht.snd'.snd'.snd'.snd'.snd'.fst'.fst'
  have before := seek_time E ht (.const true) hc (.const 2) d block (.const 0) hj
  have given := D1Exec.start_time ht.snd'.fst'.fst' hc (.const 2) d (supplied_time ht hc)
  have matched := (selected_time E ht (.const true) given).decide_eq' expected
  exact outer.ite_decide ((optionIsNone before).ite
    (matched.ite_decide (next_time E ht hi given) (.const none)) (.const none)) (.const none)

theorem terminal_time (hu : ComputableInPolyTime u e endEncoding) :
    ComputableInPolyTime (fun v ↦ terminal E (t v) (u v)) e (encOption encBits) :=
  hu.fst'.snd'.ite
    (internal_time E ht hu.fst'.fst' hu.snd'.fst' hu.snd'.snd')
    (personal_time E ht hu.fst'.fst' hu.snd'.fst' hu.snd'.snd')

theorem conclude_time (hh : ComputableInPolyTime hit e (encOption encBits)) :
    ComputableInPolyTime (fun v ↦ conclude E (t v) (hit v)) e encBool :=
  (optionIsSome hh).ite ((sensor_time E).compose
    (init_time ht (optionGetDWithInput hh (.const []))) ht.snd'.fst'.fst' ht.snd'.fst'.snd'
    ht.snd'.snd'.fst'.fst') (.const false)

theorem run_time (hu : ComputableInPolyTime u e endEncoding) :
    ComputableInPolyTime (fun v ↦ run E (t v) (u v)) e encBool :=
  conclude_time E ht (terminal_time E ht hu)

end Time

end BeeKEMVariants.Dynamic.Embedding.Endpoint
