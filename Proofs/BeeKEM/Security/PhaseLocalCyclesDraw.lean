module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesResponses

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles

open Growing Live.Wave Wide Wide.Select Wide.Select.Common.Pack

variable {m n k r e j o c d : Nat} {P : Suite}
    {a b x y u : User m} {xs work : List (User m)}
    {t w : Row (User m)} {rows : List (Row (User m))}
    {g : DAG} {s : View} {qs pre post : List (Query (User m))}

open IdealSecret

variable {users : List (User m)} {h : Public.Group (User m) P} {C : User m → Nat}
  {used : Finset (User m × Nat)} {msg : Observe P n m}

abbrev Picker (users : List (User m)) (n : Nat) := Bits n → {x // x ∈ users}

def choices (pick : Picker users n) (ys : Nat → Bits n) (j d : Nat) : List (User m) :=
  List.ofFn (fun i : Fin d ↦ (pick (ys (j+i.val))).val)

theorem choices_cons (pick : Picker users n) (ys : Nat → Bits n) (j d : Nat) :
    choices pick ys j (d+1) = (pick (ys j)).val :: choices pick ys (j+1) d := by
  simp only [choices,List.ofFn_succ,Fin.val_zero,Fin.val_succ,Nat.add_zero]
  simp only [Nat.add_left_comm 1,Nat.add_assoc,Nat.add_comm _ 1]

theorem choices_sub (pick : Picker users n) (ys : Nat → Bits n) (j d : Nat) :
    choices pick ys j d ⊆ users := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact (pick _).property

variable (I : Public.Inputs (User m) P) (k : Nat) (out : Public.Root (User m) P → Bits n)
    (ys : Nat → Bits n) (r : Nat) (pick : Picker users n) (vote : Bits n → Bool)

theorem ideal_walk (d : Nat) (start : Ready users c C h used)
    (seen : last msg = ys j) :
    Phase.trace I out ys (fun _ ↦ false) k (j+1) (some h,used)
        (walk r (fun h ↦ pick (last h)) (fun h ↦ vote (last h)) d C msg) =
      Phase.trace I out ys (fun _ ↦ false) k (j+1) (some h,used)
        (perform (fun _ ↦ .stop (vote (ys (j+d)))) (tasks r C (choices pick ys j d)) msg) := by
  induction d generalizing h C used j msg with
  | zero => simp [walk,choices,tasks,perform,seen]
  | succ d ih =>
    let x := (pick (ys j)).val
    have hx : x ∈ users := (pick _).property
    have step := runStep I k r start hx
    have answer := block_reply I k out ys (fun _ ↦ false) start hx (j+1) r
    rw [walk,choices_cons,tasks,perform_append]
    dsimp only
    rw [seen,perform_trace,perform_trace]
    rw [step.state,step.log,row_count]
    apply congrArg
    rw [show j+(d+1) = j+1+d by omega]
    exact ih (j := j+1) (start.step hx I r) (last_append answer)

variable (a b : User m) (xs : List (User m)) (r d : Nat)
    (pick : Picker (a :: b :: xs) n) (vote : Bits n → Bool)

def lottery : Wide.Player P n m :=
  adaptive a b xs r d (fun h ↦ pick (last h)) (fun h ↦ vote (last h))

variable {a b xs} (good : (a :: b :: xs).Nodup)

include good

theorem ideal_trace :
    Phase.trace I out ys (fun _ ↦ false) k 0 (none,∅)
        (lottery a b xs r d pick vote (.inl (.ready I.initial))) =
      Phase.trace I out ys (fun _ ↦ false) k 0 (none,∅)
        (player a b xs r (choices pick ys 0 d) (fun _ ↦ vote (ys d)) (.inl (.ready I.initial))) := by
  obtain ⟨h,used,done,ready,_⟩ := beginRun I k good
  obtain ⟨_,returned⟩ := common_reply I k out ys (fun _ ↦ false) good
  unfold lottery adaptive player Growing.play requests
  rw [perform_append,perform_trace,perform_trace,done.log,start_count good,done.state]
  apply congrArg
  have proof := ideal_walk I k out ys r pick vote d (msg := [.inl (.ready I.initial)] ++
    responses I k out ys (fun _ ↦ false) (none,∅) 0 (start a b xs))
    (j := 0) ready (last_append returned)
  rw [Nat.zero_add d] at proof
  exact proof

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n) (z : Ω)

theorem ideal_path :
    let T := (D.derived f).game.run (lottery a b xs r d pick vote) k (fun _ ↦ false) (z,ys)
    Reached a b xs r (choices pick ys 0 d) T ∧ T.guess = vote (ys d) := by
  have same := ideal_trace (D.publicInputs z) k (fun p ↦ f z p.op (D.rootOutput z p)) ys
    r d pick vote good
  rw [show (D.publicInputs z).initial = D.initial z from rfl, trace_eq D f,trace_eq D f] at same
  let guess : Round.Judge (User m) P n := fun _ ↦ vote (ys d)
  change Reached _ _ _ _ _ (Public.visible _) ∧ (Public.visible _).guess = _
  rw [same]
  refine ⟨reached D f _ _ _ guess good (choices_sub pick ys 0 d) _,?_⟩
  obtain ⟨_,_,_,done,_⟩ := run (D.publicInputs z) k r good (choices_sub pick ys 0 d)
  exact congrArg Transcript.guess (done.derived ys (fun _ ↦ false) D f z guess)

end LocalCycles
end Proofs.BeeKEM.Security.Live.Phase
