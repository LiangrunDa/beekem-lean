import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max

namespace BeeKEM.Trie

open Finset

variable {M : Type} [DecidableEq M]

abbrev Summary (M : Type) := Option (M × M) × ℕ

def join : Summary M → Summary M → Summary M
  | (none, p), (e, q) => (e, p + q)
  | (e, p), (none, q) => (e, p + q)
  | (some (a, b), p), (some (c, d), q) => (some (a, d), p + q + if b = c then 0 else 1)

theorem join_assoc (a b c : Summary M) :
    join (join a b) c = join a (join b c) := by
  rcases a with ⟨_ | ⟨a₁, b₁⟩, p⟩ <;>
    rcases b with ⟨_ | ⟨c₁, d₁⟩, q⟩ <;>
    rcases c with ⟨_ | ⟨e, f⟩, r⟩ <;> simp [join, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def one (j : M) : Summary M := (some (j,j), 0)

def summary : List M → Summary M
  | [] => (none, 0)
  | j :: u => join (one j) (summary u)

theorem summary_append (u v : List M) :
    summary (u ++ v) = join (summary u) (summary v) := by
  induction u with
  | nil => simp [summary, join]
  | cons j u ih => simp only [List.cons_append, summary, ih, join_assoc]

abbrev Part (M : Type) := List M → ℤ → Prop
abbrev Entry (M : Type) := Summary M × ℤ
abbrev Table (M : Type) := Finset (Entry M)

structure Exact (p : Part M) (a : Table M) : Prop where
  sound : ∀ x ∈ a, ∃ u, p u x.2 ∧ summary u = x.1
  complete : ∀ u t, p u t → (summary u, t) ∈ a

def terminal (g : ℤ) : Part M := fun u t ↦ u = [] ∧ t = g

theorem terminal_exact (g : ℤ) :
    Exact (terminal g : Part M) {((none,0),g)} := by
  constructor
  · intro x hx
    rw [mem_singleton] at hx
    subst x
    exact ⟨[], ⟨rfl, rfl⟩, rfl⟩
  · rintro u t ⟨rfl, rfl⟩
    exact mem_singleton.mpr rfl

def concat (p q : Part M) (f : ℤ → ℤ → ℤ) : Part M :=
  fun w t ↦ ∃ u v a b, p u a ∧ q v b ∧ u ++ v = w ∧ f a b = t

def paired (a b : Table M) (f : ℤ → ℤ → ℤ) : Table M :=
  (a ×ˢ b).image fun v ↦ (join v.1.1 v.2.1, f v.1.2 v.2.2)

theorem Exact.concat {p q : Part M} {a b : Table M}
    (hp : Exact p a) (hq : Exact q b) (f : ℤ → ℤ → ℤ) :
    Exact (Trie.concat p q f) (paired a b f) := by
  constructor
  · intro z hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨u, hu, eu⟩ := hp.sound x hx
    obtain ⟨v, hv, ev⟩ := hq.sound y hy
    exact ⟨u ++ v, ⟨u,v,x.2,y.2,hu,hv,rfl,rfl⟩, by rw [summary_append,eu,ev]⟩
  · rintro w t ⟨u,v,x,y,hu,hv,rfl,rfl⟩
    refine mem_image.mpr ⟨((summary u,x),(summary v,y)), mem_product.mpr
      ⟨hp.complete _ _ hu,hq.complete _ _ hv⟩, ?_⟩
    rw [summary_append]

variable [Fintype M]

def select (p : M → Part M) : Part M :=
  fun xs r ↦ ∃ j ys, p j ys r ∧ j :: ys = xs

def branch (a : M → Table M) : Table M :=
  univ.biUnion fun j ↦ (a j).image fun x ↦ (join (one j) x.1, x.2)

theorem branch_exact {p : M → Part M} {a : M → Table M}
    (h : ∀ j, Exact (p j) (a j)) : Exact (select p) (branch a) := by
  constructor
  · intro z hz
    obtain ⟨j,_, hj⟩ := mem_biUnion.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    obtain ⟨u,hu,eu⟩ := (h j).sound _ hx
    exact ⟨j :: u, ⟨j,u,hu,rfl⟩, by rw [summary,eu]⟩
  · rintro w t ⟨j,u,hu,rfl⟩
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨_,(h j).complete _ _ hu,rfl⟩⟩

def cut (B : ℕ) (a : Table M) : Table M := a.filter fun x ↦ x.1.2 ≤ B

omit [Fintype M] [DecidableEq M] in
theorem count (B W : ℕ) (a : Table M) [Fintype M]
    (size : ∀ x ∈ a, -(W : ℤ) ≤ x.2 ∧ x.2 ≤ W) :
    (cut B a).card ≤ (Fintype.card M * Fintype.card M + 1) * (B + 1) * (2 * W + 1) := by
  let v : Finset (Option (M × M)) := univ
  let k := (v ×ˢ range (B+1)) ×ˢ Icc (-(W : ℤ)) W
  have sub : cut B a ⊆ k := by
    intro x hx
    obtain ⟨mem, bd⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le bd)⟩,
      mem_Icc.mpr (size x mem)⟩
  refine (card_le_card sub).trans ?_
  have eq : ((W : ℤ) + 1 + (W : ℤ)).toNat = 2 * W + 1 := by omega
  simp [k, v, Fintype.card_prod, Fintype.card_option, Int.card_Icc, eq]

omit [Fintype M] in
theorem exact_opt {p : Part M} {a : Table M} (h : Exact p a)
    (B : ℕ) (g : ℤ → ℤ) (r : ℤ) :
    (∀ x ∈ cut B a, g x.2 ≤ r) ↔ ∀ u t, p u t → (summary u).2 ≤ B → g t ≤ r := by
  constructor
  · intro hb u t hu he
    exact hb _ (mem_filter.mpr ⟨h.complete u t hu, he⟩)
  intro hb x hx
  obtain ⟨mem, bd⟩ := mem_filter.mp hx
  obtain ⟨u,hu,eu⟩ := h.sound x mem
  exact hb u x.2 hu (eu.symm ▸ bd)

omit [Fintype M] in
theorem changes (u : List M) : (summary u).2 ≤ u.length := by
  induction u with
  | nil => exact Nat.le_refl 0
  | cons j xs ih =>
    rw [summary, List.length_cons]
    generalize summary xs = s at ih ⊢
    rcases s with ⟨_ | ⟨a,b⟩, n⟩ <;> simp only [one, join] at ih ⊢
    · omega
    split <;> omega

omit [DecidableEq M] in
theorem fullBound [DecidableEq M] {p : Part M} {a : Table M} (h : Exact p a)
    (D W : ℕ) (bound : ∀ u t, p u t → u.length ≤ D ∧ -(W : ℤ) ≤ t ∧ t ≤ W) :
    a.card ≤ (Fintype.card M * Fintype.card M + 1) * (D + 1) * (2 * W + 1) := by
  have c : cut D a = a := by
    apply filter_true_of_mem
    intro x hx
    obtain ⟨u,hu,eu⟩ := h.sound x hx
    exact eu ▸ (changes u).trans (bound _ _ hu).1
  have g := count D W a fun x hx ↦ by
    obtain ⟨u,hu,_⟩ := h.sound x hx
    exact (bound _ _ hu).2
  rwa [c] at g

section Encoding

omit [Fintype M]

def edits (n : ℕ) (last : M) : List M → List (Fin n × M)
  | [] => []
  | j :: u =>
    let tail := edits n j u
    if h : u.length < n then if last = j then tail else (⟨u.length, h⟩,j) :: tail
    else tail

theorem locations (n : ℕ) (last : M) (u : List M) :
    ∀ a ∈ edits n last u, (a.1 : ℕ) < u.length := by
  induction u generalizing last with
  | nil => simp [edits]
  | cons j u ih =>
    intro a ha
    rw [edits] at ha
    dsimp only at ha
    rw [List.length_cons]
    split at ha
    · split at ha
      · exact Nat.lt_succ_of_lt (ih j a ha)
      rcases List.mem_cons.mp ha with h|h
      · subst a
        exact Nat.lt_succ_self _
      exact Nat.lt_succ_of_lt (ih j a h)
    exact Nat.lt_succ_of_lt (ih j a ha)

theorem length_edits (n : ℕ) (last : M) (u : List M) (size : u.length ≤ n) :
    (edits n last u).length = (summary (last :: u)).2 := by
  induction u generalizing last with
  | nil => rfl
  | cons j u ih =>
    have h : u.length < n := size
    rw [edits, dite_eq_left h]
    simp only [summary, ← join_assoc] at ih ⊢
    have same := ih j h.le
    generalize summary u = s at same ⊢
    rcases s with ⟨_ | ⟨a,b⟩, k⟩ <;> simp only [one, join] at same ⊢
    all_goals split <;> simp_all [Nat.add_comm, Nat.add_left_comm]

theorem recover (n : ℕ) (last : M) (u v : List M) (len : u.length = v.length)
    (size : u.length ≤ n) (eq : edits n last u = edits n last v) : u = v := by
  induction u generalizing last v with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons i u ih =>
    match v with
    | [] => simp at len
    | j :: v =>
      have h : u.length < n := size
      have hv : v.length < n := (Nat.succ.inj len : u.length = v.length) ▸ h
      have hl := Nat.succ.inj len
      rw [edits, edits, dite_eq_left h, dite_eq_left hv] at eq
      split at eq <;> rename_i hi <;> split at eq <;> rename_i hj
      · subst i
        subst j
        rw [ih last v hl h.le eq]
      · have hm : (⟨v.length,hv⟩,j) ∈ edits n i u := by rw [eq]; exact List.mem_cons_self
        exact (Nat.lt_irrefl _ (hl ▸ locations n i u _ hm)).elim
      · have hm : (⟨u.length,h⟩,i) ∈ edits n j v := by rw [← eq]; exact List.mem_cons_self
        exact (Nat.lt_irrefl _ (hl.symm ▸ locations n j v _ hm)).elim
      obtain ⟨a,b⟩ := List.cons.inj eq
      have same : i = j := congrArg Prod.snd a
      subst j
      rw [ih i v hl h.le b]

def pack (n B : ℕ) (defaultMode : M) : List M → M × (Fin B → Option (Fin n × M))
  | [] => (defaultMode,fun _ ↦ none)
  | i :: u => (i,fun j ↦ (edits n i u)[j.val]?)

theorem pack_inj (n B : ℕ) (d : M) (u v : List M) (hu : u.length = n)
    (hv : v.length = n) (bu : (summary u).2 ≤ B) (bv : (summary v).2 ≤ B)
    (eq : pack n B d u = pack n B d v) : u = v := by
  match u, v with
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => simp_all; omega
  | i :: u, j :: v =>
    have same : i = j := congrArg Prod.fst eq
    subst j
    have h : u.length ≤ n := (Nat.le_succ _).trans hu.le
    have h' : v.length ≤ n := (Nat.le_succ _).trans hv.le
    rw [← length_edits n _ _ h] at bu
    rw [← length_edits n _ _ h'] at bv
    have he : edits n i u = edits n i v := by
      apply List.ext_getElem?
      intro k
      rcases lt_or_ge k B with lo|hi
      · exact congrFun (congrArg Prod.snd eq) ⟨k,lo⟩
      rw [List.getElem?_eq_none (bu.trans hi), List.getElem?_eq_none (bv.trans hi)]
    rw [recover n i u v (Nat.succ.inj (hu.trans hv.symm)) h he]

end Encoding

theorem rule_count (s : Finset (List M)) (n B : ℕ) (d : M)
    (h : ∀ u ∈ s, u.length = n ∧ (summary u).2 ≤ B) :
    s.card ≤ Fintype.card M * (1 + n * Fintype.card M)^B := by
  have hinj : Set.InjOn (pack n B d) (s : Set (List M)) :=
    fun u hu v hv ↦ pack_inj n B d u v (h u hu).1 (h v hv).1 (h u hu).2 (h v hv).2
  have c := card_le_univ (s.image (pack n B d))
  rw [card_image_iff.mpr hinj, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at c
  simpa only [Nat.add_comm] using c

end BeeKEM.Trie
