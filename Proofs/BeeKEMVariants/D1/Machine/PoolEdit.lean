module

public import Proofs.BeeKEMVariants.D1.Machine.Pool

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Pool

variable {U V : Type} {s : State U V} {n i j : ℕ} {x y : U} {u v : V}

theorem Valid.locate_none (ok : Valid s n) (x : U) :
    locate s x = none ↔ read s x = none := by
  rw [read]
  cases h : locate s x with
  | none => simp
  | some i =>
    obtain ⟨_,v,live⟩ := ok.live _ _ h
    simp [live,Cell.value]

theorem Valid.positive (ok : Valid s n) (hit : locate s x = some i) : 0 < n := by
  obtain ⟨l,_,links,nd,low,_,sz⟩ := ok.holes
  have nl := List.nodup_cons.mpr ⟨ok.not_hole hit links,nd⟩
  have sub : i :: l ⊆ List.range s.h.top := by
    intro j hj
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hj with rfl | mem
    · exact (ok.live _ _ hit).1
    · exact low j mem
  have le := nl.length_le_of_subset sub
  rw [List.length_cons,List.length_range] at le
  omega

def writeAt (s : State U V) (x : U) (i : ℕ) (v : V) : State U V :=
  {s with node := Function.update s.node i (.live x v)}

def replace (s : State U V) (x : U) (v : V) : State U V :=
  match locate s x with
  | none => s
  | some i => writeAt s x i v

theorem Valid.writeAt_ok (ok : Valid s n) (hit : locate s x = some i) (v : V) :
    Valid (writeAt s x i v) n := by
  obtain ⟨l,head,links,nd,low,total,sz⟩ := ok.holes
  refine ⟨ok.capacity,ok.stamp,?_,⟨l,head,links.update (ok.not_hole hit links) _,nd,low,total,sz⟩⟩
  intro y j hj
  obtain ⟨lt,w,eq⟩ := ok.live _ _ hj
  refine ⟨lt,?_⟩
  by_cases e : j = i
  · subst j
    have same := ok.unique hj hit
    subst y
    exact ⟨v,by simp [writeAt]⟩
  exact ⟨w,by simp [writeAt,e,eq]⟩

theorem Valid.replace_ok (ok : Valid s n) (x : U) (v : V) : Valid (replace s x v) n := by
  rw [replace]
  split
  · exact ok
  · exact ok.writeAt_ok (by assumption) v

theorem replace_header (s : State U V) (x : U) (v : V) : (replace s x v).h = s.h := by
  unfold replace
  split <;> rfl

theorem replace_locate (s : State U V) (x y : U) (v : V) :
    locate (replace s x v) y = locate s y := by
  unfold replace
  split <;> rfl

theorem read_replace [DecidableEq U] (ok : Valid s n) (x y : U) (v : V) :
    read (replace s x v) y =
      if y = x then (read s y).map (fun _ ↦ v) else read s y := by
  rw [read,replace_locate,read,replace]
  cases hx : locate s x with
  | none =>
    by_cases same : y = x
    · subst y
      simp [hx]
    · simp [same]
  | some i =>
    by_cases same : y = x
    · subst y
      obtain ⟨_,w,eq⟩ := ok.live _ _ hx
      simp [hx,writeAt,eq,Cell.value]
    rw [ite_eq_right same]
    cases hy : locate s y with
    | none => rfl
    | some j =>
      have ne : j ≠ i := by
        rintro rfl
        exact same (ok.unique hy hx)
      simp [writeAt,ne]

variable [DecidableEq U]

def release (s : State U V) (x : U) (i : ℕ) : State U V :=
  ⟨{s.h with free := some i},Function.update s.refs x ⟨s.h.epoch,none⟩,
    Function.update s.node i (.hole s.h.free)⟩

def erase (s : State U V) (x : U) : State U V :=
  match locate s x with
  | none => s
  | some i => release s x i

theorem release_away (s : State U V) (i : ℕ) (ne : y ≠ x) :
    locate (release s x i) y = locate s y := by simp [locate,release,ne]

theorem release_none (s : State U V) (x : U) (i : ℕ) :
    locate (release s x i) x = none := by simp [locate,release,Ref.atEpoch]

theorem Valid.release_ok (ok : Valid s n) (hit : locate s x = some i) :
    Valid (release s x i) (n-1) := by
  obtain ⟨l,head,links,nd,low,total,sz⟩ := ok.holes
  have away := ok.not_hole hit links
  have pos := ok.positive hit
  refine ⟨ok.capacity,?_,?_,⟨i :: l,rfl,?_,List.nodup_cons.mpr ⟨away,nd⟩,?_,?_,?_⟩⟩
  · intro y
    by_cases e : y = x
    · subst y
      simp [release]
    · simpa [release,e] using ok.stamp y
  · intro y j hj
    have ne : y ≠ x := by
      rintro rfl
      rw [release_none] at hj
      contradiction
    rw [release_away _ _ ne] at hj
    obtain ⟨lt,w,eq⟩ := ok.live _ _ hj
    have nj : j ≠ i := by
      rintro rfl
      exact ne (ok.unique hj hit)
    exact ⟨lt,w,by simp [release,nj,eq]⟩
  · rw [chain]
    exact ⟨by simp [release,head],links.update away _⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact (ok.live _ _ hit).1
    · exact low j h
  · intro j hj
    rcases total j hj with h | ⟨y,hy⟩
    · exact Or.inl (List.mem_cons_of_mem i h)
    by_cases same : y = x
    · subst y
      exact Or.inl (List.mem_cons.mpr (Or.inl (Option.some.inj (hy.symm.trans hit))))
    exact Or.inr ⟨y,(release_away s i same).trans hy⟩
  · change n-1 + (i :: l).length = s.h.top
    rw [List.length_cons]
    omega

theorem Valid.erase_ok (ok : Valid s n) (x : U) :
    Valid (erase s x) (if (locate s x).isSome then n-1 else n) := by
  unfold erase
  cases h : locate s x with
  | none => exact ok
  | some i => exact ok.release_ok h

theorem erase_cap (s : State U V) (x : U) : (erase s x).h.cap = s.h.cap := by
  unfold erase
  split <;> rfl

theorem read_erase (ok : Valid s n) (x y : U) :
    read (erase s x) y = if y = x then none else read s y := by
  rw [erase]
  cases hx : locate s x with
  | none =>
    by_cases e : y = x
    · subst y
      simp [(ok.locate_none x).mp hx]
    · simp [e]
  | some i =>
    by_cases e : y = x
    · subst y
      simp [read,release_none]
    rw [ite_eq_right e,read,release_away _ _ e,read]
    cases hy : locate s y with
    | none => rfl
    | some j =>
      have ne : j ≠ i := by
        rintro rfl
        exact e (ok.unique hy hx)
      simp [release,ne]

theorem reuse (hit : locate s x = some i) : (pick (erase s x)).index = i := by
  rw [erase,hit]
  rfl

end BeeKEMVariants.Dynamic.D1Pool
