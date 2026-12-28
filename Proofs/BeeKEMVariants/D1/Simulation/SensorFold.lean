module

public import Proofs.BeeKEMVariants.D1.Simulation.Sensor

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Sensor.Fold

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM.Security.PPT (Word)

abbrev Input := Endpoint.Header × Word
def encoding := encProd Endpoint.headerEncoding encBits

variable {σ β : Type} (enc : σ ↪ Word)
    (init : Input → σ) (step : Input → σ → ℕ → σ) (cap Q : Input → ℕ)

def stepEncoding := encProd (encProd encoding enc) encUnary

def guarded (x : Input) (s : σ) (i : ℕ) : σ :=
  let v := step x s i
  if (enc v).length ≤ cap x then v else s

def scan (x : Input) (n : ℕ) :=
  (List.range n).foldl (guarded enc step cap x) (init x)

def run (x : Input) := scan enc init step cap x (Q x)

def read (observe : Input × σ → β) (x : Input) := observe (x,run enc init step cap Q x)

theorem guarded_ok (x : Input) (s : σ) (i : ℕ) (ok : (enc (step x s i)).length ≤ cap x) :
    guarded enc step cap x s i = step x s i :=
  ite_eq_left ok

theorem guarded_fallback (x : Input) (s : σ) (i : ℕ)
    (large : cap x < (enc (step x s i)).length) : guarded enc step cap x s i = s :=
  ite_eq_right (not_le.mpr large)

theorem growth (x : Input) (s : σ) (i : ℕ) :
    (enc (guarded enc step cap x s i)).length ≤ (enc s).length + cap x := by
  dsimp only [guarded]
  split
  · rename_i small
    exact small.trans (Nat.le_add_left _ _)
  exact Nat.le_add_right _ _

theorem scan_succ (x : Input) (n : ℕ) :
    scan enc init step cap x (n+1) =
      guarded enc step cap x (scan enc init step cap x n) n := by
  simp only [scan,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem scan_size (x : Input) (n : ℕ) :
    (enc (scan enc init step cap x n)).length ≤ max (enc (init x)).length (cap x) := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    rw [scan_succ]
    dsimp only [guarded]
    split
    · rename_i small
      exact small.trans (le_max_right _ _)
    exact ih

theorem scan_eq (x : Input) (s : ℕ → σ) (n : ℕ)
    (start : init x = s 0) (next : ∀ i < n, step x (s i) i = s (i+1))
    (bound : ∀ i < n, (enc (s (i+1))).length ≤ cap x) :
    scan enc init step cap x n = s n := by
  induction n with
  | zero => exact start
  | succ n ih =>
    have before := ih (fun i hi ↦ next i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ bound i (Nat.lt_succ_of_lt hi))
    have here := Nat.lt_succ_self n
    rw [scan_succ,before,guarded,next n here,ite_eq_left (bound n here)]

theorem run_eq (x : Input) (s : ℕ → σ)
    (start : init x = s 0) (next : ∀ i < Q x, step x (s i) i = s (i+1))
    (bound : ∀ i < Q x, (enc (s (i+1))).length ≤ cap x) :
    run enc init step cap Q x = s (Q x) :=
  scan_eq enc init step cap x s (Q x) start next bound

theorem run_eq_fin (x : Input) {N : ℕ} (len : Q x = N) (s : ℕ → σ)
    (start : init x = s 0) (next : ∀ i : Fin N, step x (s i.val) i.val = s (i.val+1))
    (bound : ∀ i : Fin N, (enc (s (i.val+1))).length ≤ cap x) :
    run enc init step cap Q x = s N := by
  rw [run,len]
  exact scan_eq enc init step cap x s N start (fun i hi ↦ next ⟨i,hi⟩)
    (fun i hi ↦ bound ⟨i,hi⟩)

theorem read_eq (observe : Input × σ → β) (x : Input) {N : ℕ} (len : Q x = N)
    (s : ℕ → σ) (start : init x = s 0)
    (next : ∀ i : Fin N, step x (s i.val) i.val = s (i.val+1))
    (bound : ∀ i : Fin N, (enc (s (i.val+1))).length ≤ cap x) :
    read enc init step cap Q observe x = observe (x,s N) :=
  congrArg (fun y ↦ observe (x,y)) (run_eq_fin enc init step cap Q x len s start next bound)

section Time
variable {enc init step cap Q}
    (hinit : ComputableInPolyTime init encoding enc)
    (hstep : ComputableInPolyTime
      (fun p : (Input × σ) × ℕ ↦ step p.1.1 p.1.2 p.2) (stepEncoding enc) enc)
    (hcap : ComputableInPolyTime cap encoding encUnary)
    (hQ : ComputableInPolyTime Q encoding encUnary)

include hstep hcap in
theorem guarded_time :
    ComputableInPolyTime (fun p : (Input × σ) × ℕ ↦ guarded enc step cap p.1.1 p.1.2 p.2)
      (stepEncoding enc) enc := by
  have p := ComputableInPolyTime.id' (encIn := stepEncoding enc)
  have size := (encoding_length enc).comp hstep
  exact (unary_le' size (hcap.comp p.fst'.fst')).ite_decide hstep p.fst'.snd'

include hinit hstep hcap hQ

theorem run_time : ComputableInPolyTime (run enc init step cap Q) encoding enc :=
  foldlWith_of_bounded_growth (step := guarded enc step cap) id' (unary_range' hQ)
    hinit (guarded_time hstep hcap) hcap.polyBounded (fun x s i _ ↦ growth enc step cap x s i)

theorem read_time {out : β ↪ Word} {observe : Input × σ → β}
    (hobserve : ComputableInPolyTime observe (encProd encoding enc) out) :
    ComputableInPolyTime (read enc init step cap Q observe) encoding out :=
  hobserve.comp (id'.prod (run_time hinit hstep hcap hQ))

def reader {observe : Input × σ → Observation} {session : Endpoint.Header × ℕ → Bool}
    (hinit : ComputableInPolyTime init encoding enc)
    (hstep : ComputableInPolyTime
      (fun p : (Input × σ) × ℕ ↦ step p.1.1 p.1.2 p.2) (stepEncoding enc) enc)
    (hcap : ComputableInPolyTime cap encoding encUnary)
    (hQ : ComputableInPolyTime Q encoding encUnary)
    (hobserve : ComputableInPolyTime observe (encProd encoding enc) observationEncoding)
    (hsession : ComputableInPolyTime session (encProd Endpoint.headerEncoding encUnary) encBool) :
    Reader where
  collect := read enc init step cap Q observe
  session := session
  collect_time := read_time hinit hstep hcap hQ hobserve
  session_time := hsession

end Time

end BeeKEMVariants.Dynamic.Embedding.Sensor.Fold
