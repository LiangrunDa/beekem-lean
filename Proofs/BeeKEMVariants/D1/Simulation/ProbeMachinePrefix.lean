module

public import Proofs.BeeKEMVariants.D1.Simulation.ProbeMachineStation

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

variable {d k s q c : ℕ} {A V X : Type}

variable [DecidableEq A]

section Deterministic
variable {p : X → Instruction A V X} {e : Instruction A V X}
    {xs : List X} {m n u : A → V} {o t : Result A V} {a b : List (List A)}

theorem Run.unique (h : Run p e m o) (g : Run p e m t) : o = t := by
  induction h generalizing t with
  | stop => cases g; rfl
  | next _ ih => cases g with | next next => exact ih next
  | @read i r m o tail ih =>
    cases g with | read next => exact congrArg (fun u ↦ Result.fetch u i) (ih next)
  | @write i v x m o tail ih =>
    cases g with | write next => exact congrArg (fun u ↦ Result.put u i) (ih next)

theorem Updates.unique (h : Updates p xs m n a) (g : Updates p xs m u b) :
    n = u ∧ a = b := by
  induction h generalizing u b with
  | nil => cases g; exact ⟨rfl,rfl⟩
  | cons first _ ih =>
    cases g with
    | cons other rest =>
      cases first.unique other
      obtain ⟨eq,tail⟩ := ih rest
      exact ⟨eq,congrArg (_ :: ·) tail⟩

theorem Updates.cut (h : Updates p xs m n a) (i : ℕ) :
    ∃ middle, Updates p (xs.take i) m middle (a.take i) ∧
      Updates p (xs.drop i) middle n (a.drop i) := by
  induction h generalizing i with
  | nil => exact ⟨_,by simp; exact .nil _,by simp; exact .nil _⟩
  | cons first later ih =>
    cases i with
    | zero => exact ⟨_,.nil _,.cons first later⟩
    | succ i =>
      obtain ⟨middle,pre,post⟩ := ih i
      exact ⟨middle,.cons first pre,post⟩

end Deterministic

namespace Station

variable {device : Device d k A V X} {y z : Bits d} {n : ℕ}

omit [DecidableEq A] in
theorem common (device : Device d k A V X) (same : ∀ i : Fin d, i.val < n → y i = z i) :
    ((machine device).load y).take n = ((machine device).load z).take n := by
  apply List.ext_getElem
  · simp [steps]
  intro j hy hz
  have room : j < n ∧ j < d := by simpa only [List.length_take,steps,lt_min_iff] using hy
  simp only [machine,List.getElem_take,List.getElem_ofFn]
  rw [same ⟨j,room.2⟩ room.1]

theorem frozen (same : ∀ i : Fin d, i.val < n → y i = z i)
    {left right : A → V} {a b : List (List A)}
    (hy : Updates device.code ((machine device).load y) device.base left a)
    (hz : Updates device.code ((machine device).load z) device.base right b) :
    a.take n = b.take n ∧ ∃ middle,
      Updates device.code (((machine device).load y).take n) device.base middle (a.take n) ∧
      Updates device.code (((machine device).load y).drop n) middle left (a.drop n) ∧
      Updates device.code (((machine device).load z).drop n) middle right (b.drop n) := by
  obtain ⟨l,pl,tl⟩ := hy.cut n
  obtain ⟨r,pr,tr⟩ := hz.cut n
  rw [← common device same] at pr
  obtain ⟨rfl,head⟩ := pl.unique pr
  exact ⟨head,l,pl,tl,tr⟩

end Station

end BeeKEMVariants.Dynamic.Probe
