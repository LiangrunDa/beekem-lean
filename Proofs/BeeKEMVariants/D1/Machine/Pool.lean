module

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Range
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Pool

variable {U V : Type}

structure Header where
  epoch : ℕ
  top : ℕ
  free : Option ℕ
  cap : ℕ

structure Ref where
  epoch : ℕ
  slot : Option ℕ

inductive Cell (U V : Type) where
  | hole (next : Option ℕ)
  | live (owner : U) (value : V)

def Cell.next : Cell U V → Option ℕ
  | .hole i => i
  | .live .. => none

def Cell.value : Cell U V → Option V
  | .hole _ => none
  | .live _ v => some v

structure State (U V : Type) where
  h : Header
  refs : U → Ref
  node : ℕ → Cell U V

def empty : State U V :=
  ⟨⟨0,0,none,0⟩,fun _ ↦ ⟨0,none⟩,fun _ ↦ .hole none⟩

def Ref.atEpoch (r : Ref) (e : ℕ) : Option ℕ := if r.epoch = e then r.slot else none

def locate (s : State U V) (x : U) := (s.refs x).atEpoch s.h.epoch

def read (s : State U V) (x : U) : Option V :=
  (locate s x).bind (fun i ↦ (s.node i).value)

def reset (s : State U V) : State U V :=
  {s with h := ⟨s.h.epoch+1,0,none,s.h.cap⟩}

def chain (node : ℕ → Cell U V) : List ℕ → Prop
  | [] => True
  | i :: is => node i = .hole is.head? ∧ chain node is

variable {s : State U V} {n i j : ℕ} {x y : U} {u v : V}

structure Valid (s : State U V) (n : ℕ) : Prop where
  capacity : s.h.top ≤ s.h.cap
  stamp : ∀ x, (s.refs x).epoch ≤ s.h.epoch
  live : ∀ x i, locate s x = some i → i < s.h.top ∧ ∃ v, s.node i = .live x v
  holes : ∃ l : List ℕ, s.h.free = l.head? ∧ chain s.node l ∧ l.Nodup ∧
    (∀ i ∈ l, i < s.h.top) ∧
    (∀ i < s.h.top, i ∈ l ∨ ∃ x, locate s x = some i) ∧ n + l.length = s.h.top

theorem valid_empty : Valid (empty : State U V) 0 := by
  refine ⟨le_rfl,fun _ ↦ le_rfl,?_,⟨[],rfl,trivial,.nil,?_,?_,rfl⟩⟩
  · intro x i hit
    contradiction
  · simp
  · exact fun i h ↦ False.elim (Nat.not_lt_zero i h)

theorem Valid.le (ok : Valid s n) : n ≤ s.h.cap := by
  obtain ⟨l,_,_,_,_,_,sz⟩ := ok.holes
  exact (Nat.le_add_right n l.length).trans (sz.le.trans ok.capacity)

theorem Valid.unique (ok : Valid s n) (hx : locate s x = some i)
    (hy : locate s y = some i) : x = y := by
  obtain ⟨_,a,ha⟩ := ok.live _ _ hx
  obtain ⟨_,b,hb⟩ := ok.live _ _ hy
  exact (Cell.live.inj (ha.symm.trans hb)).1

theorem Valid.reset_locate (ok : Valid s n) (x : U) : locate (reset s) x = none := by
  exact ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le (ok.stamp x)))

theorem Valid.reset_read (ok : Valid s n) (x : U) : read (reset s) x = none := by
  rw [read,ok.reset_locate]
  rfl

theorem Valid.reset_ok (ok : Valid s n) : Valid (reset s) 0 := by
  refine ⟨Nat.zero_le _,fun x ↦ Nat.le_succ_of_le (ok.stamp x),?_,
    ⟨[],rfl,trivial,.nil,?_,?_,rfl⟩⟩
  · intro x i hit
    rw [ok.reset_locate] at hit
    contradiction
  · simp
  · exact fun i h ↦ False.elim (Nat.not_lt_zero i h)

theorem chain.hole {a : ℕ → Cell U V} {l : List ℕ} (h : chain a l) (mem : i ∈ l) :
    ∃ t, a i = .hole t := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [chain] at h
    rcases List.mem_cons.mp mem with e | rest
    · subst i
      exact ⟨_,h.1⟩
    · exact ih h.2 rest

theorem chain.update {a : ℕ → Cell U V} {l : List ℕ} (h : chain a l) (hi : i ∉ l)
    (w : Cell U V) : chain (Function.update a i w) l := by
  induction l with
  | nil => trivial
  | cons j l ih =>
    rw [chain] at h ⊢
    have ne : j ≠ i := fun e ↦ hi (by simp [e])
    exact ⟨(Function.update_of_ne ne ..).trans h.1,ih h.2 (fun m ↦ hi (List.mem_cons_of_mem _ m))⟩

theorem Valid.not_hole (ok : Valid s n) (hit : locate s x = some i)
    {l : List ℕ} (h : chain s.node l) : i ∉ l := by
  intro mem
  obtain ⟨_,v,live⟩ := ok.live _ _ hit
  obtain ⟨t,free⟩ := h.hole mem
  rw [live] at free
  contradiction

structure Slot where
  index : ℕ
  top : ℕ
  free : Option ℕ

def pick (s : State U V) : Slot :=
  match s.h.free with
  | none => ⟨s.h.top,s.h.top+1,none⟩
  | some i => ⟨i,s.h.top,(s.node i).next⟩

structure Ready (s : State U V) (n : ℕ) (p : Slot) : Prop where
  index : p.index < p.top
  grows : s.h.top ≤ p.top
  distinct : ∀ x, locate s x ≠ some p.index
  cap : max s.h.cap p.top = max s.h.cap (n+1)
  rest : ∃ l : List ℕ, p.free = l.head? ∧ chain s.node l ∧ l.Nodup ∧ p.index ∉ l ∧
    (∀ i ∈ l, i < p.top) ∧
    (∀ i < p.top, i = p.index ∨ i ∈ l ∨ ∃ x, locate s x = some i) ∧
    n+1 + l.length = p.top

theorem Valid.ready (ok : Valid s n) : Ready s n (pick s) := by
  obtain ⟨l,head,links,nd,low,total,sz⟩ := ok.holes
  rw [pick,head]
  cases l with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at sz
    refine ⟨Nat.lt_succ_self _,Nat.le_succ _,?_,by simp [sz],
      ⟨[],rfl,trivial,.nil,by simp,by simp,?_,by simp [sz]⟩⟩
    · intro x h
      exact Nat.lt_irrefl _ (ok.live _ _ h).1
    · intro i hi
      exact (Nat.le_of_lt_succ hi).eq_or_lt.imp_right (total i)
  | cons i tail =>
    rw [chain] at links
    have hi := low i (by simp)
    obtain ⟨hi',nd'⟩ := List.nodup_cons.mp nd
    have htop := ok.capacity
    simp only [List.length_cons] at sz
    simp only [List.head?_cons,links.1,Cell.next]
    refine ⟨hi,le_rfl,?_,?_,⟨tail,rfl,links.2,nd',hi',?_,?_,?_⟩⟩
    · intro x hit
      obtain ⟨_,v,h⟩ := ok.live _ _ hit
      rw [links.1] at h
      contradiction
    · change max s.h.cap s.h.top = max s.h.cap (n+1)
      omega
    · exact fun j hj ↦ low j (List.mem_cons_of_mem i hj)
    · intro j hj
      rcases total j hj with mem | hit
      · exact (List.mem_cons.mp mem).imp_right Or.inl
      · exact Or.inr (Or.inr hit)
    · change n+1 + tail.length = s.h.top
      omega

theorem Valid.free_bounded (ok : Valid s n) (hf : s.h.free = some i) : i < s.h.top := by
  obtain ⟨l,head,_,_,low,_⟩ := ok.holes
  cases l with
  | nil => simp [head] at hf
  | cons j l =>
    simp [head] at hf
    exact low i (by simp [hf])

variable [DecidableEq U]

def putAt (s : State U V) (p : Slot) (x : U) (v : V) : State U V :=
  ⟨⟨s.h.epoch,p.top,p.free,max s.h.cap p.top⟩,
    Function.update s.refs x ⟨s.h.epoch,some p.index⟩,
    Function.update s.node p.index (.live x v)⟩

def add (s : State U V) (x : U) (v : V) := putAt s (pick s) x v

theorem putAt_hit (s : State U V) (p : Slot) (x : U) (v : V) :
    locate (putAt s p x v) x = some p.index := by
  simp [locate,putAt,Ref.atEpoch]

theorem putAt_away (s : State U V) (p : Slot) (v : V) (ne : y ≠ x) :
    locate (putAt s p x v) y = locate s y := by
  simp [locate,putAt,ne]

theorem Ready.valid {p : Slot} (a : Ready s n p) (ok : Valid s n)
    (new : locate s x = none) (v : V) : Valid (putAt s p x v) (n+1) := by
  obtain ⟨l,head,links,nd,apart,low,total,sz⟩ := a.rest
  refine ⟨le_max_right _ _,?_,?_,
    ⟨l,head,links.update apart _,nd,low,?_,sz⟩⟩
  · intro y
    by_cases same : y = x
    · subst y
      simp [putAt]
    · simpa [putAt,same] using ok.stamp y
  · intro y i hit
    by_cases same : y = x
    · subst y
      rw [putAt_hit] at hit
      cases hit
      exact ⟨a.index,v,by simp [putAt]⟩
    rw [putAt_away _ _ _ same] at hit
    obtain ⟨lt,w,eq⟩ := ok.live _ _ hit
    have ne : i ≠ p.index := fun h ↦ a.distinct y (h ▸ hit)
    exact ⟨lt.trans_le a.grows,w,by simp [putAt,ne,eq]⟩
  · intro i hi
    rcases total i hi with same | hole | ⟨y,hit⟩
    · exact Or.inr ⟨x,same ▸ putAt_hit s p x v⟩
    · exact Or.inl hole
    have ne : y ≠ x := by
      rintro rfl
      rw [new] at hit
      contradiction
    exact Or.inr ⟨y,(putAt_away s p v ne).trans hit⟩

theorem Valid.add_ok (ok : Valid s n) (new : locate s x = none) (v : V) :
    Valid (add s x v) (n+1) := ok.ready.valid ok new v

theorem Valid.add_cap (ok : Valid s n) (x : U) (v : V) :
    (add s x v).h.cap = max s.h.cap (n+1) := ok.ready.cap

theorem read_add (ok : Valid s n) (x y : U) (v : V) :
    read (add s x v) y = if y = x then some v else read s y := by
  by_cases same : y = x
  · subst y
    rw [add,read,putAt_hit]
    simp [putAt,Cell.value]
  rw [ite_eq_right same,add,read,putAt_away _ _ _ same,read]
  cases h : locate s y with
  | none => rfl
  | some i =>
    have ne : i ≠ (pick s).index := fun e ↦ ok.ready.distinct y (e ▸ h)
    simp [putAt,ne]

end BeeKEMVariants.Dynamic.D1Pool
