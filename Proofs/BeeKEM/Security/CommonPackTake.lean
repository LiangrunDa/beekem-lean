module

public import Proofs.BeeKEM.Security.CommonPackSerial

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Serial

variable {U : Type} {m q d : Nat}

theorem lower {xs : List (Query U)} {r : Query U} (log : Serial d xs)
    (mem : r ∈ xs) (pos : 0 < issued r) : d ≤ issued r := by
  induction xs generalizing d with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl | seen
    · rcases log with ⟨no,_⟩ | ⟨yes,_⟩ <;> omega
    rcases log with ⟨_,tail⟩ | ⟨_,tail⟩
    · exact ih tail seen
    · exact (Nat.le_succ _).trans (ih tail seen)

theorem lt_tail {xs : List (Query U)} {a r : Query U} (log : Serial d (a :: xs))
    (mem : r ∈ xs) (pos : 0 < issued r) : issued a < issued r := by
  rcases log with ⟨no,_⟩ | ⟨yes,tail⟩
  · exact no.trans_lt pos
  · rw [yes]
    exact lower tail mem pos

theorem unique {xs : List (Query U)} {a r : Query U} (log : Serial d xs)
    (left : a ∈ xs) (right : r ∈ xs) (pos : 0 < issued a) (same : issued a = issued r) : a = r := by
  induction xs generalizing d with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp left with rfl | l
    · rcases List.mem_cons.mp right with rfl | r'
      · rfl
      exact ((log.lt_tail r' (pos.trans_eq same)).ne same).elim
    rcases List.mem_cons.mp right with rfl | r'
    · exact ((log.lt_tail l pos).ne same.symm).elim
    rcases log with ⟨_,tail⟩ | ⟨_,tail⟩ <;> exact ih tail l r'

variable {s i : Slot q} {xs : List (Query (User m))} {a r : Query (User m)}

theorem skip (log : Serial d (a :: xs)) (le : d ≤ s.val+1) (no : endsAt s a = false) :
    issued a ≤ s.val ∧ ∃ e ≤ s.val+1, Serial e xs := by
  have ne : issued a ≠ s.val+1 := mt (endsAt_iff s a).mpr (by simp [no])
  rcases log with ⟨off,tail⟩ | ⟨on,tail⟩
  · exact ⟨by omega,d,le,tail⟩
  · exact ⟨by omega,d+1,by omega,tail⟩

theorem before_iff_of_le (log : Serial d xs) (le : d ≤ s.val+1) (pos : 0 < issued r) :
    r ∈ beforeRow s xs ↔ r ∈ xs ∧ issued r ≤ s.val := by
  induction xs generalizing d with
  | nil => simp [beforeRow]
  | cons a xs ih =>
    cases yes : endsAt s a with
    | false =>
      obtain ⟨small,e,lt,tail⟩ := log.skip le yes
      rw [beforeRow,yes]
      simp only [Bool.false_eq_true,↓reduceIte,List.mem_cons,ih tail lt]
      exact ⟨fun h ↦ h.elim (fun eq ↦ ⟨.inl eq,eq.symm ▸ small⟩)
        (fun z ↦ ⟨.inr z.1,z.2⟩),fun z ↦ z.1.imp_right fun h ↦ ⟨h,z.2⟩⟩
    | true =>
      rw [beforeRow,yes,ite_eq_left rfl]
      have endId := (endsAt_iff s a).mp yes
      refine iff_of_false (List.not_mem_nil) ?_
      rintro ⟨mem,lt⟩
      rcases List.mem_cons.mp mem with rfl | after
      · omega
      · have := log.lt_tail after pos
        omega

theorem through_iff_of_le (log : Serial d xs) (le : d ≤ s.val+1) (pos : 0 < issued r) :
    r ∈ throughRow s xs ↔ r ∈ xs ∧ issued r ≤ s.val+1 := by
  induction xs generalizing d with
  | nil => simp [throughRow]
  | cons a xs ih =>
    cases yes : endsAt s a with
    | false =>
      obtain ⟨small,e,lt,tail⟩ := log.skip le yes
      rw [throughRow,yes]
      simp only [Bool.false_eq_true,↓reduceIte,List.mem_cons,ih tail lt]
      exact ⟨fun h ↦ h.elim (fun eq ↦ ⟨.inl eq,eq.symm ▸ small.trans (Nat.le_succ _)⟩)
        (fun z ↦ ⟨.inr z.1,z.2⟩),fun z ↦ z.1.imp_right fun h ↦ ⟨h,z.2⟩⟩
    | true =>
      rw [throughRow,yes,ite_eq_left rfl,List.mem_singleton]
      have endId := (endsAt_iff s a).mp yes
      refine ⟨fun eq ↦ ⟨List.mem_cons.mpr (.inl eq),eq.symm ▸ endId.le⟩,?_⟩
      rintro ⟨mem,lt⟩
      exact (List.mem_cons.mp mem).resolve_right fun after ↦
        (log.lt_tail after pos).not_ge (lt.trans_eq endId.symm)

theorem before_iff (log : Serial 1 xs) (pos : 0 < issued r) :
    r ∈ beforeRow s xs ↔ r ∈ xs ∧ issued r ≤ s.val :=
  log.before_iff_of_le (Nat.succ_pos _) pos

theorem through_iff (log : Serial 1 xs) (pos : 0 < issued r) :
    r ∈ throughRow s xs ↔ r ∈ xs ∧ issued r ≤ s.val+1 :=
  log.through_iff_of_le (Nat.succ_pos _) pos

theorem through_eq (log : Serial d xs) (mem : r ∈ xs) (eq : issued r = s.val+1) :
    throughRow s xs = beforeRow s xs ++ [r] := by
  induction xs generalizing d with
  | nil => contradiction
  | cons a xs ih =>
    cases yes : endsAt s a with
    | true =>
      have same := log.unique List.mem_cons_self mem
        ((Nat.succ_pos _).trans_eq ((endsAt_iff s a).mp yes).symm)
        (((endsAt_iff s a).mp yes).trans eq.symm)
      subst r
      simp [throughRow,beforeRow,yes]
    | false =>
      have ne : r ≠ a := fun h ↦ Bool.false_ne_true
        (yes.symm.trans ((endsAt_iff s a).mpr (h ▸ eq)))
      have rest := (List.mem_cons.mp mem).resolve_left ne
      have next : throughRow s xs = beforeRow s xs ++ [r] := by
        rcases log with ⟨_,tail⟩ | ⟨_,tail⟩ <;> exact ih tail rest
      simp [throughRow,beforeRow,yes,next]

theorem before_update (log : Serial 1 xs) (u : User m) :
    Query.update u (i.val+1) ∈ beforeRow s xs ↔ Query.update u (i.val+1) ∈ xs ∧ i < s :=
  log.before_iff (Nat.succ_pos _)

theorem through_update (log : Serial 1 xs) (u : User m) :
    Query.update u (i.val+1) ∈ throughRow s xs ↔ Query.update u (i.val+1) ∈ xs ∧ i ≤ s :=
  (log.through_iff (s := s) (r := .update u (i.val+1)) (Nat.succ_pos _)).trans
    (and_congr_right fun _ ↦ Nat.succ_le_succ_iff)

theorem through_add (log : Serial 1 xs) (u x : User m) :
    Query.add u x (i.val+1) ∈ throughRow s xs ↔ Query.add u x (i.val+1) ∈ xs ∧ i ≤ s :=
  (log.through_iff (s := s) (r := .add u x (i.val+1)) (Nat.succ_pos _)).trans
    (and_congr_right fun _ ↦ Nat.succ_le_succ_iff)

theorem through_remove (log : Serial 1 xs) (u x : User m) :
    Query.remove u x (i.val+1) ∈ throughRow s xs ↔ Query.remove u x (i.val+1) ∈ xs ∧ i ≤ s :=
  (log.through_iff (s := s) (r := .remove u x (i.val+1)) (Nat.succ_pos _)).trans
    (and_congr_right fun _ ↦ Nat.succ_le_succ_iff)

theorem last_iff (log : Serial d xs) (eq : issued r = s.val+1) :
    (throughRow s xs).getLast? = some r ↔ r ∈ xs := by
  constructor
  · exact fun h ↦ (through_prefix s xs).subset (List.mem_of_getLast? h)
  intro mem
  rw [log.through_eq mem eq]
  simp

theorem last_update (log : Serial d xs) (u : User m) :
    (throughRow s xs).getLast? = some (.update u (s.val+1)) ↔ Query.update u (s.val+1) ∈ xs :=
  log.last_iff rfl

theorem isUpdate (log : Serial 1 xs) :
    IsUpdate (throughRow s xs) (i.val+1) ↔ IsUpdate xs (i.val+1) ∧ i ≤ s := by
  simp only [IsUpdate,log.through_update,exists_and_right]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Serial
