module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackFrame

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

namespace Serial
open D1Wire

def address (u : Word) := [(left u).length,(right u).length]
def reference (u : Word) :=
  if left u = [true] then 0 :: address (right u) else [1,(right u).length]

def heads (x n : ℕ) (refs : List Word) :=
  x :: n :: refs.length :: refs.flatMap reference

def change (w : Word) :=
  if Flat.op w = 0 then [0,0] else if Flat.op w = 1 then [0,1]
  else if Flat.op w = 2 then [1,0,Flat.slot w] else [1,1,Flat.slot w]

def op (Q : ℕ) (w a : Word) :=
  let u := D1Logic.uid a
  let x := D1Logic.arg a
  let v := D1Logic.box w u
  let removed := Counts.counted w v 3
  if D1Logic.kind a = 1 then [0,0,removed u,Flat.tau Q w v u]
  else if D1Logic.kind a = 2 then [0,1]
  else if D1Logic.kind a = 0 then [1,0,x,Counts.counted w v 1 x,removed x,removed u]
  else [1,1,x]

def history (M Q : ℕ) (w new : Word) :=
  Flat.listAt M Q new (D1Logic.slice Q new (eventId w))

def layout (M Q : ℕ) (db w new a : Word) :=
  let src := Flat.sourceVersion Q db w (D1Logic.uid a)
  if hasEvent src then 0 :: change (Flat.act Q w (right src) a) else
  let ids := history M Q w new
  1 :: ids.length :: ids.flatMap (fun i ↦ address (Counts.address new i))

def details (M Q j : ℕ) (db w new d : Word) (bytes : ℕ) :=
  let a := right d
  let v := D1Logic.box w (D1Logic.uid a)
  let n := Flat.count (Flat.work M Q j db w d)
  op Q w a ++ Counts.size v :: Counts.size (D1Logic.structuralIds w v) :: n ::
    (layout M Q db w new a ++ [bytes])

theorem address_eq (anchor : Fin M) (a : Head.LocalName.Name (Fin M)) :
    address (Counts.name a) = (Meta.address anchor).put a := by
  rw [address,Counts.name,Counts.label,left_pair,right_pair,unaryWord_length,unaryWord_length]
  rfl

theorem reference_eq (anchor : Fin M) (a : Head.LocalName.Ref (Fin M)) :
    reference (Local.ref a) = (Meta.reference anchor).put a := by
  cases a with
  | inl v =>
    rw [reference,Local.ref,Local.real,left_pair,right_pair,ite_eq_left rfl,address_eq anchor]
    rfl
  | inr n =>
    rw [reference,Local.ref,Local.note,left_pair,right_pair,unaryWord_length]
    rfl

theorem heads_eq (anchor : Fin M) (h : Head.LocalName.Header (Fin M)) :
    heads h.name.1.val h.name.2 (h.refs.map Local.ref) = (Meta.heads anchor).put h := by
  rw [heads,List.length_map,List.flatMap_map]
  have same : (fun a : Head.LocalName.Ref (Fin M) ↦ reference (Local.ref a)) = (Meta.reference anchor).put :=
    funext (reference_eq anchor)
  rw [same]
  rfl

theorem change_eq (c : Stage.Change) : change (Flat.change c) = Meta.changes.put c := by
  cases c <;> simp only [change,Flat.op,Flat.slot,Flat.change,left_pair,right_pair,unaryWord_length]
    <;> rfl

theorem op_eq (anchor : Fin M) (s : Ledger.State (Fin M)) (a : Variants.C1.Event (Fin M))
    (bound : s.hist.rank ≤ Q+2) :
    op Q (Core.recorded Q s) (D1Logic.ev a) = (Meta.operations anchor).put (Meta.operation s.hist a) := by
  have fit := D1Logic.Small.box a.author bound
  simp only [op,Core.recorded,D1Logic.uid_ev,D1Logic.box_code,
    Counts.removed _ _ _ fit,Flat.tau_value _ _ _ fit]
  cases a <;> simp only [D1Logic.ev,D1Logic.kind_mark,D1Logic.arg_mark,
    Counts.removed _ _ _ fit,Counts.activated _ _ _ fit] <;> rfl

section Time
variable {X : Type} {e : X ↪ Word} {m q j n : X → ℕ} {w b a d u : X → Word}
    {l : X → List Word}

@[fun_prop] theorem address_time (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x ↦ address (w x)) e (encList encUnary) :=
  cons' (length_bits.comp (left_time hw)) (cons' (length_bits.comp (right_time hw)) (.const []))

@[fun_prop] theorem reference_time (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x ↦ reference (w x)) e (encList encUnary) := by
  unfold reference
  fun_prop

@[fun_prop] theorem heads_time (hj : ComputableInPolyTime j e encUnary)
    (hn : ComputableInPolyTime n e encUnary) (hl : ComputableInPolyTime l e (encList encBits)) :
    ComputableInPolyTime (fun x ↦ heads (j x) (n x) (l x)) e (encList encUnary) :=
  cons' hj (cons' hn (cons' (length_list' hl)
    (flatMapWith (reference_time (ComputableInPolyTime.snd e encBits)) id' hl)))

@[fun_prop] theorem change_time (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x ↦ change (w x)) e (encList encUnary) := by
  unfold change
  fun_prop

@[fun_prop] theorem op_time (hq : ComputableInPolyTime q e encUnary)
    (hw : ComputableInPolyTime w e encBits) (ha : ComputableInPolyTime a e encBits) :
    ComputableInPolyTime (fun x ↦ op (q x) (w x) (a x)) e (encList encUnary) := by
  have hu := D1Logic.uid_time ha
  have hx := D1Logic.arg_time ha
  have hv := D1Logic.box_time hw hu
  have ru := Counts.counted_time hw hv (.const 3) hu
  have rx := Counts.counted_time hw hv (.const 3) hx
  have ax := Counts.counted_time hw hv (.const 1) hx
  have test := D1Logic.kind_time ha
  exact (test.decide_eq' (.const 1)).ite_decide
    (cons' (.const 0) (cons' (.const 0) (cons' ru (cons' (Flat.tau_time hq hw hv hu) (.const [])))))
    ((test.decide_eq' (.const 2)).ite_decide (.const [0,1])
      ((test.decide_eq' (.const 0)).ite_decide
        (cons' (.const 1) (cons' (.const 0) (cons' hx (cons' ax (cons' rx (cons' ru (.const [])))))))
        (cons' (.const 1) (cons' (.const 1) (cons' hx (.const []))))))

@[fun_prop] theorem history_time (hm : ComputableInPolyTime m e encUnary)
    (hq : ComputableInPolyTime q e encUnary)
    (hw : ComputableInPolyTime w e encBits) (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ history (m x) (q x) (w x) (u x)) e (encList encUnary) := by
  unfold history
  fun_prop

@[fun_prop] theorem layout_time (hm : ComputableInPolyTime m e encUnary)
    (hq : ComputableInPolyTime q e encUnary) (hb : ComputableInPolyTime b e encBits)
    (hw : ComputableInPolyTime w e encBits) (hu : ComputableInPolyTime u e encBits)
    (ha : ComputableInPolyTime a e encBits) :
    ComputableInPolyTime (fun x ↦ layout (m x) (q x) (b x) (w x) (u x) (a x)) e
      (encList encUnary) := by
  have p := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have src := Flat.sourceVersion_time hq hb hw (D1Logic.uid_time ha)
  have ids := history_time hm hq hw hu
  have rows := flatMapWith (address_time (Counts.address_time (hu.comp p) i)) id' ids
  exact (hasEvent_time src).ite
    (cons' (.const 0) (change_time (Flat.act_time hq hw (right_time src) ha)))
    (cons' (.const 1) (cons' (length_list' ids) rows))

@[fun_prop] theorem details_time (hm : ComputableInPolyTime m e encUnary)
    (hq : ComputableInPolyTime q e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hb : ComputableInPolyTime b e encBits) (hw : ComputableInPolyTime w e encBits)
    (hu : ComputableInPolyTime u e encBits) (hd : ComputableInPolyTime d e encBits)
    (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x ↦ details (m x) (q x) (j x) (b x) (w x) (u x) (d x) (n x)) e
      (encList encUnary) := by
  have a := right_time hd
  have v := D1Logic.box_time hw (D1Logic.uid_time a)
  have size := Counts.size_time (D1Logic.structuralIds_time hw v)
  have count := Flat.count_time (Flat.work_time hm hq hj hb hw hd)
  exact listAppend' (op_time hq hw a) (cons' (Counts.size_time v) (cons' size
    (cons' count (listAppend' (layout_time hm hq hb hw hu a) (cons' hn (.const []))))))

end Time
end Serial

end BeeKEMVariants.Dynamic.Feedback
