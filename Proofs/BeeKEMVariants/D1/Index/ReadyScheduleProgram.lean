module

public import Proofs.BeeKEMVariants.D1.Index.ReadyScheduleRows

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {d k n w : ℕ}

abbrev User (d k : ℕ) := Fin (1+2*d+2*columns d k)

def rowRequests (d k : ℕ) (i : Fin (columns d k)) : List (Request (User d k)) :=
  let p := population d k
  (digits (2*d) k i.val).1.map fun j ↦ Request.deliver (p.former j) 2 (p.a i)

def preprocess (d k : ℕ) : List (Request (User d k)) :=
  let p := population d k
  let all := List.finRange (columns d k)
  beginWith p ++ all.flatMap (rowRequests d k) ++ announcements p all

def writeStep (d k : ℕ) (i : Fin d) (v : Bool) : Request (User d k) :=
  .deliver ((population d k).former (label i v)) 2 (recipient d k)

def write (d k : ℕ) (y : Probe.Bits d) :=
  (List.finRange d).map fun i ↦ writeStep d k i (y i)

def ask (d k : ℕ) (f : Probe.Row d k) (b : Probe.Bits k) : Request (User d k) :=
  .deliver ((population d k).a (row f b)) 3 (recipient d k)

def requests (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :=
  preprocess d k ++ write d k y ++ [ask d k f b]

def positive (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) :=
  ask d k f (y ∘ f)

def yesScript (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) :=
  preprocess d k ++ write d k y ++ [positive d k y f]

theorem rowRequests_eq (d k : ℕ) (i : Fin (columns d k)) :
    rowRequests d k i =
      choices (address (population d k)) ((population d k).a i) ((population d k).b i)
        (rows d k i) ∅ := by
  simp [choices,chooseOld,fetch,rows_sorted,rowRequests,address]

theorem preprocess_eq (d k : ℕ) :
    preprocess d k = prep (calendar (population d k)) (rows d k) := by
  have eq : rowRequests d k = fun i ↦ choices (address (population d k))
      ((population d k).a i) ((population d k).b i) (rows d k i) ∅ := funext (rowRequests_eq d k)
  rw [preprocess,eq]
  rfl

theorem write_eq (d k : ℕ) (y : Probe.Bits d) :
    write d k y = fetch (calendar (population d k)).addr (recipient d k) (choicesOf y) := by
  rw [fetch,choicesOf,List.map_map]
  rfl

theorem ask_eq (d k : ℕ) (f : Probe.Row d k) (b : Probe.Bits k) :
    ask d k f b = test (calendar (population d k)) (reader d k) (row f b) := by
  rw [test,third]
  rfl

theorem requests_eq (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    requests d k y f b =
      script (calendar (population d k)) (rows d k) (reader d k) (choicesOf y) (row f b) := by
  rw [requests,preprocess_eq,write_eq,ask_eq]
  rfl

end BeeKEMVariants.Dynamic.D1ReadySchedule
