module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Causal

@[expose] public section

namespace BeeKEM.Causal

variable {n : ℕ} {A : Type*}

def Earlier (H : (A → Row n) → A → Row n) : Prop :=
  ∀ u v a i, (∀ b j, j < i → u b j = v b j) → H u a i = H v a i

def sweep (H : (A → Row n) → A → Row n) : ℕ → A → Row n
  | 0 => fun _ _ ↦ false
  | k+1 => H (sweep H k)

theorem settled {H : (A → Row n) → A → Row n} (p : Earlier H) (k : ℕ)
    (a : A) (i : Fin n) (hi : i.val < k) : sweep H k a i = H (sweep H k) a i := by
  induction k generalizing a i with
  | zero => omega
  | succ k ih =>
    rw [sweep]
    exact p _ _ _ _ fun b j hj ↦ ih b j (by omega)

theorem fixed_point {H : (A → Row n) → A → Row n} (p : Earlier H) :
    ∃ t, t = H t := ⟨sweep H n,funext fun a ↦ funext fun i ↦ settled p n a i i.isLt⟩

theorem fixed_unique {H : (A → Row n) → A → Row n} (p : Earlier H)
    {u v : A → Row n} (hu : u = H u) (hv : v = H v) : u = v := by
  have h (k : ℕ) : ∀ a i, (i : Fin n).val < k → u a i = v a i := by
    induction k with
    | zero => intro a i hi; omega
    | succ k ih =>
      intro a i hi
      exact (congrFun (congrFun hu a) i).trans ((p _ _ _ _ fun b j hj ↦
        ih b j (by omega)).trans (congrFun (congrFun hv a) i).symm)
  exact funext fun a ↦ funext fun i ↦ h n a i i.isLt

def respond (m : Row n) (F : Row n → Row n)
    (H : (A → Row n) → A → Row n) (u : A → Row n) (a : A) (i : Fin n) : Bool :=
  if m i then H u a i else F (u a) i

theorem respond_earlier {S : Row n → Prop} {m : Row n} {F : Row n → Row n}
    {H : (A → Row n) → A → Row n} (f : Fits S m F) (p : Earlier H) :
    Earlier (respond m F H) := by
  intro u v a i hu
  unfold respond
  split
  · exact p _ _ _ _ hu
  · next h => exact f.past _ _ _ (Bool.eq_false_of_not_eq_true h) fun j hj _ ↦ hu a j hj

def Coupled (S : Row n → Prop) (m : Row n) (H : (A → Row n) → A → Row n)
    (t : A → Row n) : Prop :=
  (∀ a, S (t a)) ∧ (∀ a i, m i = true → t a i = H t a i) ∧
    (∀ a b i, m i = false → (∀ j, j < i → m j = true → t a j = t b j) → t a i = t b i)

theorem strategy {S : Row n → Prop} {m : Row n} {F : Row n → Row n}
    (f : Fits S m F) (H : (A → Row n) → A → Row n) (p : Earlier H) :
    ∃ t, Coupled S m H t ∧ ∀ a, t a = F (t a) := by
  obtain ⟨t,ht⟩ := fixed_point (respond_earlier f p)
  have d (a : A) (i : Fin n) : t a i = if m i then H t a i else F (t a) i :=
    congrFun (congrFun ht a) i
  have e (a : A) : t a = F (t a) := by
    funext i
    cases h : m i with
    | true => exact (f.free _ _ h).symm
    | false => simpa [h] using d a i
  refine ⟨t,⟨fun a ↦ ?_,fun a i hi ↦ ?_,fun a b i hi same ↦ ?_⟩,e⟩
  · exact (congrArg S (e a)).mpr (f.valid _)
  · simpa [hi] using d a i
  · exact (congrFun (e a) i).trans ((f.past _ _ _ hi same).trans (congrFun (e b) i).symm)

theorem all_strategies {S : Row n → Prop} {m : Row n} (h : possible S m) :
    ∃ F, Fits S m F ∧ ∀ H : (A → Row n) → A → Row n, Earlier H →
      ∃ t, Coupled S m H t ∧ ∀ a, t a = F (t a) := by
  obtain ⟨F,f⟩ := exists_fits S m h
  exact ⟨F,f,strategy f⟩

def reverseMask (m : Row n) : Row n := fun i ↦ !m i

theorem dual (S : Row n → Prop) (m : Row n) :
    possible (fun u ↦ ¬ S u) (reverseMask m) ↔ ¬ possible S m := by
  induction n with
  | zero => simp [possible]
  | succ n ih =>
    have t : Fin.tail (reverseMask m) = reverseMask (Fin.tail m) := rfl
    have e (b : Bool) :
        possible (part (fun u ↦ ¬ S u) b) (Fin.tail (reverseMask m)) ↔
          ¬ possible (part S b) (Fin.tail m) := by
      rw [t]
      exact ih (part S b) (Fin.tail m)
    have q : reverseMask m 0 = !m 0 := rfl
    cases h : m 0 <;> simp [possible,q,h,e]
    by_cases a : possible (part S false) (Fin.tail m) <;> simp [a]

theorem single_iff (S : Row n → Prop) (m : Row n) :
    possible S m ↔
      ∀ H : (Unit → Row n) → Unit → Row n, Earlier H → ∃ t, Coupled S m H t := by
  constructor
  · intro h H e
    obtain ⟨F,f⟩ := exists_fits S m h
    obtain ⟨t,ht,_⟩ := strategy f H e
    exact ⟨t,ht⟩
  · intro h
    by_contra hp
    obtain ⟨G,g⟩ := exists_fits _ _ ((dual S m).mpr hp)
    let H : (Unit → Row n) → Unit → Row n :=
      fun u a i ↦ if m i then G (u a) i else false
    have e : Earlier H := by
      intro u v a i same
      unfold H
      split
      · next hi =>
          exact g.past (u a) (v a) i (by simp [reverseMask,hi])
            (fun j hj _ ↦ same a _ hj)
      · rfl
    obtain ⟨t,ht,full,_⟩ := h H e
    have f : G (t ()) = t () := by
      funext i
      cases hi : m i with
      | false => exact g.free _ _ (by simp [reverseMask,hi])
      | true => simpa [H,hi] using (full () i hi).symm
    exact g.valid _ ((congrArg S f).mpr (ht ()))

theorem tabulated_iff (S : Row n → Prop) (m : Row n) :
    possible S m ↔ ∃ t, Coupled S m (fun (_ : Row n → Row n) ↦ id) t := by
  constructor
  · intro h
    obtain ⟨F,f⟩ := exists_fits S m h
    refine ⟨F,f.valid,f.free,?_⟩
    intro u v i h same
    exact f.past u v i h fun j hj hm ↦
      (f.free _ _ hm).symm.trans ((same j hj hm).trans (f.free _ _ hm))
  · rintro ⟨t,a,b,c⟩
    refine (possible_iff S m).mpr ⟨t,a,b,?_⟩
    intro u v i h same
    exact c u v i h fun j hj hm ↦ (b _ _ hm).trans ((same j hj hm).trans (b _ _ hm).symm)

end BeeKEM.Causal
