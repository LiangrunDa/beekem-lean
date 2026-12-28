module

public import Proofs.BeeKEM.Security.ReadTree

@[expose] public section

namespace Proofs.BeeKEM.Security.ReadTree

variable {K T : Type} {D : ReadTree K T} {free : Nat → Prop} {i q : Nat} {t v : Nat → K}

def cut (i : Nat) (t : Nat → K) : Policy K := fun e _ x ↦ if e < i then t e else x

theorem cut_prefix (eq : ∀ e < i, t e = v e) : cut i t = cut i v := by
  funext e j x
  by_cases h : e < i
  · simp [cut, h, eq _ h]
  · simp [cut, h]

theorem Bounded.last (lim : D.Bounded q) (t : Nat → K) :
    D.eval (cut q t) = D.eval (indexed (fun e _ ↦ e) t) := by
  induction D with
  | stop => rfl
  | reveal _ x _ ih => exact ih x (lim _)
  | ask e j x _ ih =>
    rw [eval, eval, show cut q t e j x = t e from ite_eq_left lim.1]
    exact ih _ (lim.2 _)

theorem Once.away (h : D.Once free) (missing : ¬ free i) {p r : Policy K}
    (same : ∀ e, e ≠ i → ∀ j x, p e j x = r e j x) :
    D.eval p = D.eval r := by
  induction D generalizing free with
  | stop => rfl
  | reveal _ _ _ ih => exact ih _ (h.2 _) (fun z ↦ missing z.1)
  | ask e j x _ ih =>
    have ne : e ≠ i := by rintro rfl; exact missing h.1
    rw [eval, eval, same e ne j x]
    exact ih _ (h.2 _) (fun z ↦ missing z.1)

theorem cut_next (i : Nat) (t : Nat → K) (e : Nat) (ne : e ≠ i) (j : Nat) (x : K) :
    cut i t e j x = cut (i+1) t e j x := by
  simp only [cut, show e < i + 1 ↔ e < i by omega]

def probe (i : Nat) (t : Nat → K) : ReadTree K T → Option (K × (K → T))
  | .stop _ => none
  | .reveal e x go => if e = i then none else probe i t (go x)
  | .ask e j x go =>
    if e = i then some (x, fun z ↦ (go z).eval (cut i t))
    else probe i t (go (cut i t e j x))

theorem probe_prefix (D : ReadTree K T) (eq : ∀ e < i, t e = v e) :
    D.probe i t = D.probe i v := by
  induction D with
  | stop => rfl
  | reveal _ _ _ ih => simp only [probe, ih]
  | ask _ _ _ _ ih => simp only [probe, cut_prefix eq, ih]

theorem Once.probe_spec (h : D.Once free) (i : Nat) (t : Nat → K) :
    match D.probe i t with
    | none => D.eval (cut i t) = D.eval (cut (i+1) t)
    | some (x, next) => D.eval (cut i t) = next x ∧ D.eval (cut (i+1) t) = next (t i) := by
  induction D generalizing free with
  | stop => rfl
  | reveal e x go ih =>
    rw [probe, eval, eval]
    by_cases eq : e = i
    · subst e
      rw [ite_eq_left rfl]
      exact (h.2 x).away (fun z ↦ z.2 rfl) (cut_next i t)
    · rw [ite_eq_right eq]
      exact ih _ (h.2 _)
  | ask e j x go ih =>
    rw [probe, eval, eval]
    by_cases eq : e = i
    · subst e
      rw [ite_eq_left rfl, show cut i t i j x = x from ite_eq_right (lt_irrefl i),
        show cut (i+1) t i j x = t i from ite_eq_left (Nat.lt_succ_self _)]
      exact ⟨rfl, ((h.2 (t i)).away (fun z ↦ z.2 rfl) (cut_next i t)).symm⟩
    · rw [ite_eq_right eq, ← cut_next i t e eq]
      exact ih _ (h.2 _)

def continuation (D : ReadTree K T) (i : Nat) (t : Nat → K) : Option (K → T) :=
  (D.probe i t).map Prod.snd

def value (D : ReadTree K T) (i : Nat) (t : Nat → K) : Option K :=
  (D.probe i t).map Prod.fst

def mask (i : Nat) (dummy : K) : ReadTree K T → ReadTree K T
  | .stop r => .stop r
  | .reveal e x go => .reveal e (if e = i then dummy else x) (fun z ↦ mask i dummy (go z))
  | .ask e j x go => .ask e j (if e = i then dummy else x) (fun z ↦ mask i dummy (go z))

theorem Once.mask_away (h : D.Once free) (missing : ¬ free i) (dummy : K) (p : Policy K) :
    (D.mask i dummy).eval p = D.eval p := by
  induction D generalizing free with
  | stop => rfl
  | reveal e x _ ih | ask e _ x _ ih =>
    have ne : e ≠ i := by rintro rfl; exact missing h.1
    rw [mask, ite_eq_right ne, eval, eval]
    exact ih _ (h.2 _) (fun z ↦ missing z.1)

theorem Once.mask_continuation (h : D.Once free) (i : Nat) (dummy : K) (t : Nat → K) :
    (D.mask i dummy).continuation i t = D.continuation i t := by
  induction D generalizing free with
  | stop => rfl
  | reveal e x go ih =>
    by_cases eq : e = i
    · simp [mask, continuation, probe, eq]
    · simp only [mask, continuation, probe, ite_eq_right eq]
      exact ih x (h.2 _)
  | ask e j x go ih =>
    by_cases eq : e = i
    · subst e
      simp only [mask, continuation, probe]
      exact congrArg some (funext fun z ↦
        (h.2 z).mask_away (fun w ↦ w.2 rfl) dummy (cut i t))
    · simp only [mask, continuation, probe, ite_eq_right eq]
      exact ih _ (h.2 _)

end Proofs.BeeKEM.Security.ReadTree
