module

public import Proofs.BeeKEMVariants.D1.Simulation.Boolean
public import Proofs.BeeKEMVariants.D1.Machine.Index

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Loop

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM.Security.PPT (Word)
open Replay

abbrev Edit := ℕ × ℕ × ℕ × ℕ
abbrev History := List Edit
abbrev Status := Bool × History
abbrev Job (X : Type) := X × ℕ × ℕ × D1Index.Path

def encEdit := encProd encUnary (encProd encUnary (encProd encUnary encUnary))
def encHistory := encList encEdit
def encStatus := encProd encBool encHistory

variable {X : Type} (enc : X ↪ Word)

def encJob := encProd enc (encProd encUnary (encProd encUnary D1Index.pathEncoding))

structure Sensor (X : Type) where
  root : X × History → ℕ
  edge : (X × History) × ℕ × Bool → Bool × ℕ
  verdict : X × History → Bool

structure Timed (O : Sensor X) : Prop where
  root : ComputableInPolyTime O.root (encProd enc encHistory) encUnary
  edge : ComputableInPolyTime O.edge
    (encProd (encProd enc encHistory) (encProd encUnary encBool)) (encProd encBool encUnary)
  verdict : ComputableInPolyTime O.verdict (encProd enc encHistory) encBool

variable (O : Sensor X)

def walk (cfg : (X × History) × ℕ) (b : ℕ) (rt : Bool × Bool) : ℕ :=
  if b = 0 then 0 else
    let c := O.edge (cfg.1,b-1,rt.1)
    if c.1 then min cfg.2 c.2 else 0

def select (x : X) (B : ℕ) (h : History) (p : D1Index.Path) : ℕ :=
  p.foldl (walk O ((x,h),B)) (min B (O.root (x,h)))

def rule (rt : Bool × Bool) : ℕ :=
  if rt.1 then (if rt.2 then 2 else 1) else (if rt.2 then 1 else 0)

def stamp (p : D1Index.Path) (b k i : ℕ) : Edit :=
  (b-1,k,i,rule (p.getD k (false,false)))

def atDepth (q : Job X) (h : History) (k : ℕ) : ℕ :=
  select O q.1 q.2.1 h (q.2.2.2.take k)

def passes (q : Job X) (h : History) (k b i : ℕ) : Bool :=
  decide (atDepth O q (stamp q.2.2.2 b k i :: h) k = b)

def first (q : Job X) (h : History) (k b : ℕ) : Option ℕ :=
  (List.range q.2.2.1).find? (passes O q h k b)

def advance (q : Job X) (st : Status) (k : ℕ) : Status :=
  if st.1 then
    let b := atDepth O q st.2 k
    if b = 0 then (false,st.2) else
      let j := first O q st.2 k b
      if j.isSome then (true,stamp q.2.2.2 b k (j.getD 0) :: st.2) else (false,st.2)
  else st

def loop (q : Job X) (n : ℕ) (st : Status) : Status :=
  (List.range n).reverse.foldl (advance O q) st

def finish (x : X) (st : Status) := if st.1 then O.verdict (x,st.2) else false
def evaluate (q : Job X) := finish O q.1 (loop O q q.2.2.2.length (true,[]))

theorem select_le (x : X) (B : ℕ) (h : History) (p : D1Index.Path) :
    select O x B h p ≤ B := by
  induction p using List.reverseRecOn with
  | nil => exact min_le_left ..
  | append_singleton p a _ =>
    simp only [select,List.foldl_append,List.foldl_cons,List.foldl_nil,walk]
    split_ifs <;> first | exact min_le_left .. | exact Nat.zero_le _

theorem first_lt {q : Job X} {h : History} {k b i : ℕ}
    (hit : first O q h k b = some i) : i < q.2.2.1 :=
  List.mem_range.mp (List.mem_of_find?_eq_some hit)

def growth (q : Job X) := 4*(q.2.1 + q.2.2.1 + q.2.2.2.length) + 12

theorem advance_size (q : Job X) (st : Status) (k : ℕ) (hk : k < q.2.2.2.length) :
    (encStatus (advance O q st k)).length ≤ (encStatus st).length + growth q := by
  have hb : atDepth O q st.2 k ≤ q.2.1 := select_le ..
  have hr : rule (q.2.2.2.getD k (false,false)) ≤ 2 := by
    unfold rule
    split_ifs <;> decide
  have hi : (first O q st.2 k (atDepth O q st.2 k)).getD 0 ≤ q.2.2.1 := by
    cases h : first O q st.2 k (atDepth O q st.2 k) with
    | none => exact Nat.zero_le _
    | some i => exact (first_lt O h).le
  unfold advance
  dsimp only
  split_ifs <;> simp only [encStatus, encHistory, encEdit, length_encProd, encBool_apply,
    encList_cons, List.length_append, length_delimit, List.length_cons, List.length_nil,
    stamp, encUnary_apply, List.length_replicate, growth] <;> omega

section Timing
variable {enc O} (timed : Timed enc O)
include timed

theorem Timed.walk :
    ComputableInPolyTime (fun a : (((X × History) × ℕ) × ℕ) × (Bool × Bool) ↦
      Loop.walk O a.1.1 a.1.2 a.2)
    (encProd (encProd (encProd (encProd enc encHistory) encUnary) encUnary)
      D1Index.pairEncoding) encUnary := by
  have par := ComputableInPolyTime.fst
    (encProd (encProd (encProd enc encHistory) encUnary) encUnary) D1Index.pairEncoding
  have flag := ComputableInPolyTime.snd
    (encProd (encProd (encProd enc encHistory) encUnary) encUnary) D1Index.pairEncoding
  have child := timed.edge.comp (par.fst'.fst'.prod
    ((unary_sub' par.snd' (.const 1)).prod flag.fst'))
  exact (par.snd'.decide_eq' (.const 0)).ite_decide (.const 0)
    (child.fst'.ite (unary_min' par.fst'.snd' child.snd') (.const 0))

variable {Y : Type} {e : Y ↪ Word} {x : Y → X} {h : Y → History}
    {B k b i : Y → ℕ} {p : Y → D1Index.Path} {q : Y → Job X}

theorem Timed.select (hx : ComputableInPolyTime x e enc)
    (hB : ComputableInPolyTime B e encUnary) (hh : ComputableInPolyTime h e encHistory)
    (hp : ComputableInPolyTime p e D1Index.pathEncoding) :
    ComputableInPolyTime (fun y ↦ Loop.select O (x y) (B y) (h y) (p y)) e encUnary := by
  have cfg := hx.prod hh
  have base := unary_min' hB (timed.root.comp cfg)
  refine foldlWith_of_bounded_growth (step := Loop.walk O) (encL := encList D1Index.pairEncoding)
    (cfg.prod hB) hp base timed.walk hB.polyBounded ?_
  intro y b a _
  simp only [Loop.walk,encUnary_apply,List.length_replicate]
  split_ifs <;> first | exact (min_le_left _ _).trans (Nat.le_add_left _ _) | exact Nat.zero_le _

theorem Timed.atDepth (hq : ComputableInPolyTime q e (encJob enc))
    (hh : ComputableInPolyTime h e encHistory) (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun y ↦ Loop.atDepth O (q y) (h y) (k y)) e encUnary :=
  timed.select hq.fst' hq.snd'.fst' hh (listTakeWithInput hq.snd'.snd'.snd' hk)

omit timed in
theorem stamp_time (hp : ComputableInPolyTime p e D1Index.pathEncoding)
    (hb : ComputableInPolyTime b e encUnary) (hk : ComputableInPolyTime k e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun y ↦ stamp (p y) (b y) (k y) (i y)) e encEdit := by
  have s := listGetDWithInput hp hk (false,false)
  have mode : ComputableInPolyTime (fun y ↦ rule ((p y).getD (k y) (false,false))) e encUnary :=
    s.fst'.ite (s.snd'.ite (.const (2:ℕ)) (.const 1))
    (s.snd'.ite (.const 1) (.const 0))
  exact (unary_sub' hb (.const 1)).prod (hk.prod (hi.prod mode))

theorem Timed.first (hq : ComputableInPolyTime q e (encJob enc))
    (hh : ComputableInPolyTime h e encHistory) (hk : ComputableInPolyTime k e encUnary)
    (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun y ↦ Loop.first O (q y) (h y) (k y) (b y)) e (encOption encUnary) := by
  have par := ComputableInPolyTime.fst e encUnary
  have id := ComputableInPolyTime.snd e encUnary
  have edit := stamp_time (hq.snd'.snd'.snd'.comp par) (hb.comp par) (hk.comp par) id
  have hist := (ComputableInPolyTime.cons encEdit).comp (edit.prod (hh.comp par))
  have newId := timed.atDepth (hq.comp par) hist (hk.comp par)
  exact findWith (newId.decide_eq' (hb.comp par)) id' (unary_range' hq.snd'.snd'.fst')

theorem Timed.advance :
    ComputableInPolyTime (fun y : (Job X × Status) × ℕ ↦
      Loop.advance O y.1.1 y.1.2 y.2)
      (encProd (encProd (encJob enc) encStatus) encUnary) encStatus := by
  have pair := ComputableInPolyTime.fst (encProd (encJob enc) encStatus) encUnary
  have index := ComputableInPolyTime.snd (encProd (encJob enc) encStatus) encUnary
  have cfg := pair.fst'
  have st := pair.snd'
  have slot := timed.atDepth cfg st.snd' index
  have picked := timed.first cfg st.snd' index slot
  have e := stamp_time cfg.snd'.snd'.snd' slot index (optionGetDWithInput picked (.const 0))
  have log := (ComputableInPolyTime.cons encEdit).comp (e.prod st.snd')
  have success := (ComputableInPolyTime.const (encOut := encBool) true).prod log
  have fail := (ComputableInPolyTime.const (encOut := encBool) false).prod st.snd'
  exact st.fst'.ite ((slot.decide_eq' (.const 0)).ite_decide fail
    ((optionIsSome picked).ite success fail)) st

theorem Timed.loop :
    ComputableInPolyTime (fun q : Job X ↦ Loop.loop O q q.2.2.2.length (true,[]))
      (encJob enc) encStatus := by
  have cfg := ComputableInPolyTime.id' (encIn := encJob enc)
  have size := length_list' cfg.snd'.snd'.snd'
  have order := (listReverse encUnary).comp (unary_range' size)
  have max : ComputableInPolyTime growth (encJob enc) encUnary :=
    unary_add' (unary_mul' (.const 4)
      (unary_add' (unary_add' cfg.snd'.fst' cfg.snd'.snd'.fst') size)) (.const 12)
  refine foldlWith_of_bounded_growth (step := Loop.advance O) cfg order
    (.const (true,[])) timed.advance max.polyBounded ?_
  intro job st k hk
  exact advance_size O job st k (List.mem_range.mp (List.mem_reverse.mp hk))

theorem Timed.evaluate :
    ComputableInPolyTime (Loop.evaluate O) (encJob enc) encBool := by
  have cfg := ComputableInPolyTime.id' (encIn := encJob enc)
  exact timed.loop.fst'.ite
    (timed.verdict.comp (cfg.fst'.prod timed.loop.snd')) (.const false)

end Timing

end BeeKEMVariants.Dynamic.Embedding.Loop
