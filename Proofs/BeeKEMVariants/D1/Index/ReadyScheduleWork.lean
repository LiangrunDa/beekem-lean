module

public import Proofs.BeeKEMVariants.D1.Index.ReadyScheduleBudget

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

open Batch

def feed (d k : ℕ) (y : Probe.Bits d) : Batch (User d k) :=
  let p := population d k
  let x := recipient d k
  bill (d+1) (block ((List.finRange d).map fun i ↦ .deliver (p.former (label i (y i))) 2 x))

def rankSteps (w : ℕ) : List (Fin w) → ℕ × ℕ
  | [] => (0,1)
  | j :: js =>
    let recursed := rankSteps w js
    (j.val+w*recursed.1,recursed.2+1)

theorem rankSteps_eq (w : ℕ) (xs : List (Fin w)) :
    rankSteps w xs = (horner w xs,xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons j js ih => rw [rankSteps,ih,horner,List.length_cons]

def askAt (d k : ℕ) (f : Probe.Row d k) (b : Probe.Bits k) : Batch (User d k) :=
  let xs := (List.finRange k).map (symbols f b)
  let packed := rankSteps (2*d) xs
  let i : Fin (columns d k) := ⟨packed.1,by
    dsimp only [packed,xs]
    rw [rankSteps_eq]
    exact (horner_size _).trans_le (le_max_right ..)⟩
  bill (k+1+(k+1)+packed.2) (block [.deliver ((population d k).a i) 3 (recipient d k)])

theorem feed_spec (d k : ℕ) (y : Probe.Bits d) :
    (feed d k y).out = write d k y ∧ (feed d k y).out.length = d ∧
      (feed d k y).frames = 2*d+2 := by
  refine ⟨rfl,?_,?_⟩
  · simp [feed,bill,block]
  simp only [feed,bill,block,List.length_map,List.length_finRange]
  omega

theorem askAt_spec (d k : ℕ) (f : Probe.Row d k) (b : Probe.Bits k) :
    (askAt d k f b).out = [ask d k f b] ∧ (askAt d k f b).frames = 3*k+5 := by
  simp only [askAt,bill,block,List.length_cons,List.length_nil]
  constructor
  · have eq : (⟨(rankSteps (2*d) ((List.finRange k).map (symbols f b))).1,
        by rw [rankSteps_eq]; exact (horner_size _).trans_le (le_max_right ..)⟩ :
        Fin (columns d k)) = row f b := by
      apply Fin.ext
      simp only [rankSteps_eq]
      rfl
    rw [eq]
    rfl
  rw [rankSteps_eq,List.length_map,List.length_finRange]
  dsimp only
  omega

def generate (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) : Batch (User d k) :=
  (warm d k).next ((feed d k y).next (askAt d k f (y ∘ f)))

theorem generate_eq (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) :
    (generate d k y f).out = yesScript d k y f := by
  simp only [generate,next,warm_out,(feed_spec d k y).1,(askAt_spec d k f (y ∘ f)).1,
    yesScript,List.append_assoc,positive]

theorem warm_length (d k : ℕ) : (warm d k).out.length ≤ 2+12*d+(13+k)*columns d k := by
  rw [warm_out,preprocess_eq,prep_length,Nat.add_mul]
  have := rows_mass d k
  omega

def totalBudget (d k : ℕ) := budget d k + 11 + 15*d + 3*k + (13+k)*columns d k

theorem generate_bound (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) :
    (generate d k y f).frames ≤ totalBudget d k := by
  have pre := warm_bound d k
  have len := warm_length d k
  have write := (feed_spec d k y).2
  have ask := (askAt_spec d k f (y ∘ f)).2
  simp only [generate,next,totalBudget]
  omega

end BeeKEMVariants.Dynamic.D1ReadySchedule
