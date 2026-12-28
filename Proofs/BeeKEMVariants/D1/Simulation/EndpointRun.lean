module

public import Proofs.BeeKEMVariants.D1.Simulation.EndpointTape

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Endpoint

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret Oracle.OneKey.Meter ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller

open Loop
open Fields (left right get tab arr left_pair right_pair)

abbrev Checkpoint := Header × ℕ × Word × Word
def checkpointEncoding := encProd headerEncoding (encProd encUnary (encProd encBits encBits))

def cell (d bank : Word) (h : History) (a : ℕ) : Word × Word :=
  let found := origin h a
  if found.isSome then
    let e := found.getD (0,0,0,0)
    (get (get (get bank e.2.1) e.2.2.1) a,
      if a = e.1 then encUnary e.2.2.2 else encUnary 0)
  else (get (left d) a,get (right d) a)

def rebuild (B : ℕ) (d bank : Word) (h : History) : Word :=
  Fields.pair (tab B fun a ↦ (cell d bank h a).1) (tab B fun a ↦ (cell d bank h a).2)

def base (q : Checkpoint × History) : Header × Word :=
  (q.1.1,rebuild q.1.2.1 q.1.2.2.2 q.1.2.2.1 q.2)

def sensor (E : Engine) : Loop.Sensor Checkpoint where
  root q := (E.run (base q,0,false)).1.1
  edge q := (E.run (base q.1,q.2)).2.1
  verdict q := (E.run (base q,0,false)).1.2

section Timing
variable {X : Type} {e : X ↪ Word} {d bank : X → Word} {h : X → History} {a B : X → ℕ}

theorem cell_time (hd : ComputableInPolyTime d e encBits)
    (hb : ComputableInPolyTime bank e encBits) (hh : ComputableInPolyTime h e encHistory)
    (ha : ComputableInPolyTime a e encUnary) :
    ComputableInPolyTime (fun x ↦ cell (d x) (bank x) (h x) (a x)) e
      (encProd encBits encBits) := by
  have found := Loop.origin_time hh ha
  have entry := optionGetDWithInput found (.const (0,0,0,0))
  have row := Fields.get_time (Fields.get_time hb entry.snd'.fst') entry.snd'.snd'.fst'
  have unary : ComputableInPolyTime encUnary encUnary encBits := of_eq fun _ ↦ rfl
  have rule := (ha.decide_eq' entry.fst').ite_decide (unary.comp entry.snd'.snd'.snd')
    (.const (encUnary 0))
  have old := (Fields.get_time (Fields.left_time hd) ha).prod
    (Fields.get_time (Fields.right_time hd) ha)
  exact (optionIsSome found).ite ((Fields.get_time row ha).prod rule) old

theorem rebuild_time (hB : ComputableInPolyTime B e encUnary)
    (hd : ComputableInPolyTime d e encBits) (hb : ComputableInPolyTime bank e encBits)
    (hh : ComputableInPolyTime h e encHistory) :
    ComputableInPolyTime (fun x ↦ rebuild (B x) (d x) (bank x) (h x)) e encBits := by
  have x := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have y := cell_time (hd.comp x) (hb.comp x) (hh.comp x) i
  exact Fields.pair_time (Fields.tab_time hB y.fst') (Fields.tab_time hB y.snd')

theorem base_time :
    ComputableInPolyTime base (encProd checkpointEncoding encHistory)
      (encProd headerEncoding encBits) := by
  have x := ComputableInPolyTime.id' (encIn := encProd checkpointEncoding encHistory)
  exact x.fst'.fst'.prod (rebuild_time x.fst'.snd'.fst' x.fst'.snd'.snd'.snd'
    x.fst'.snd'.snd'.fst' x.snd')

theorem sensor_time (E : Engine) : Timed checkpointEncoding (sensor E) := by
  have x := ComputableInPolyTime.id' (encIn :=
    encProd (encProd checkpointEncoding encHistory) (encProd encUnary encBool))
  have read := E.time.comp (base_time.prod (.const (0,false)))
  exact ⟨read.fst'.fst', (E.time.comp ((base_time.comp x.fst').prod x.snd')).snd'.fst',
    read.fst'.snd'⟩

end Timing

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z B R H : ℕ} {A : Type} {L : Program B (P z).PK (P z).SK (Bits (bits z)) A}
    {G : Goal B A} {a : Address B R H} {w : Boolean.Layers B (Raw S z) R H}
    {d : Env B (MaterialAt P bits z)} {q : Header} {E : Engine}

theorem cell_eq {k : ℕ} {h : History} (legal : Valid a.path B R k h) (i : Fin B) :
    cell (D1Exec.laneCode S W z d) (layersCode S W z w) h i.val =
      let y := (Loop.concrete S z L G a w d).replay h i
      (D1Exec.encode S W z y.1,encUnary y.2.val) := by
  let m := Loop.concrete S z L G a w d
  have pt : m.replay h i = (origin h i.val).elim (d i) (m.fetch i) :=
    m.replay_lookup legal i
  change _ = (D1Exec.encode S W z (m.replay h i).1,encUnary (m.replay h i).2.val)
  rw [pt, cell]
  cases hit : origin h i.val with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,D1Exec.laneCode,
      D1Exec.workCode,left_pair,right_pair,Fields.get_arr,Option.elim_none]
  | some entry =>
    obtain ⟨b,t,j,s⟩ := entry
    obtain ⟨_,_,lt,hj,hs⟩ := legal.bounds (List.mem_of_find?_eq_some hit)
    have ht : t < H := lt.trans a.depth
    simp only [Option.isSome_some,↓reduceIte,Option.getD_some,layersCode,rowCode,
      Fields.get_arr_of_lt _ ht,Fields.get_arr_of_lt _ hj,
      D1Exec.workCode,Fields.get_arr,Option.elim_some,Model.fetch,hj,hs,
      and_self,↓reduceDIte,m,Loop.concrete,ht,draw,Function.comp_apply]
    split <;> rfl

theorem rebuild_eq {k : ℕ} {h : History} (legal : Valid a.path B R k h) :
    rebuild B (D1Exec.laneCode S W z d) (layersCode S W z w) h =
      D1Exec.laneCode S W z ((Loop.concrete S z L G a w d).replay h) := by
  unfold rebuild D1Exec.laneCode D1Exec.workCode
  refine congrArg₂ Fields.pair (Fields.tab_eq ?_) (Fields.tab_eq ?_)
  · exact fun i ↦ congrArg Prod.fst (cell_eq (S:=S) (W:=W) (d:=d) (w:=w)
      (L:=L) (G:=G) (a:=a) legal i)
  · exact fun i ↦ congrArg Prod.snd (cell_eq (S:=S) (W:=W) (d:=d) (w:=w)
      (L:=L) (G:=G) (a:=a) legal i)

theorem Exact.faithful (ok : Exact E q S W z L G)
    (a : Address B R H) (w : Boolean.Layers B (Raw S z) R H) (d : Env B (MaterialAt P bits z)) :
    Faithful (sensor E) (q,B,layersCode S W z w,D1Exec.laneCode S W z d)
      (Loop.concrete S z L G a w d) := by
  let first : Fin B := ⟨0, Nat.zero_lt_of_lt G.slot.isLt⟩
  constructor
  · intro k h legal
    dsimp only [sensor,base]
    rw [rebuild_eq (a:=a) (L:=L) (G:=G) legal]
    exact congrArg (fun v : Reply ↦ v.1.1) (ok _ first false)
  · intro k h legal b r
    dsimp only [sensor,base]
    rw [rebuild_eq (a:=a) (L:=L) (G:=G) legal, ok _ b r]
    rfl
  · intro h legal
    dsimp only [sensor,base]
    rw [rebuild_eq (a:=a) (L:=L) (G:=G) legal]
    exact congrArg (fun v : Reply ↦ v.1.2) (ok _ first false)

end BeeKEMVariants.Dynamic.Embedding.Endpoint
