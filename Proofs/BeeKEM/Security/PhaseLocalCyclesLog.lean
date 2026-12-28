module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesRun
public import Proofs.BeeKEM.Security.LiveGrowingRecoverLog
public import Proofs.BeeKEM.Security.PhasePassingCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles

open Growing Live.Wave

variable {U : Type} {P : Suite} {a b u x y : U} {xs us work : List U}
    {d r c k e j : Nat} {g : DAG} {s v : View} {qs : List (Query U)}

open Wide.Select.Common.Pack

variable {rows : List (Row U)} {t w : Row U} {p : Query U}

theorem in_records : p ∈ records r rows ↔ ∃ t ∈ rows, p ∈ t.entries r := List.mem_flatMap

theorem in_history (h : t ∈ rows) (hit : p ∈ t.entries r) :
    p ∈ history a b xs r rows :=
  List.mem_append_right _ (in_records.mpr ⟨t,h,hit⟩)

theorem turned (h : t ∈ rows) (lt : j ≤ r) :
    Query.update t.who (t.op + j) ∈ history a b xs r rows :=
  in_history h ((t.rotations r _ _).mpr ⟨rfl,Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _,by omega⟩⟩)

theorem disclosed (h : t ∈ rows) :
    Query.compromise t.who (t.snapshot r) ∈ history a b xs r rows :=
  in_history h (by simp [Row.entries])

theorem tested (h : t ∈ rows) :
    Query.challenge t.who t.ctr (t.op + r) ∈ history a b xs r rows :=
  in_history h (by simp [Row.entries])

theorem checkpoint_update :
    Query.update a (base xs) ∈ history a b xs r rows := by simp [history,startLog,receipt]

theorem checkpoint_ask :
    Query.challenge a (base xs+1) (base xs) ∈ history a b xs r rows := by
  simp [history,startLog,receipt]

theorem setup_or_new (mem : p ∈ startLog a b xs) :
    p ∈ setupLog a b xs ∨ p = .update a (base xs) ∨ p = .challenge a (base xs+1) (base xs) ∨
      ∃ y, p = .deliver a (base xs+1) y := by
  simp only [startLog,List.mem_append,receipt,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (earlier | row) | sent
  · exact .inl earlier
  · exact .inr (row.imp_right Or.inl)
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp sent
  exact .inr (.inr (.inr ⟨_,rfl⟩))

theorem after (late : base xs < e) (up : Query.update x e ∈ history a b xs r rows) :
    Query.update x e ∈ records r rows := by
  apply (List.mem_append.mp up).resolve_left
  intro old
  rcases setup_or_new old with prev | same | no | ⟨_,no⟩
  · have ids := (Recovery.initial_update prev).2
    unfold base at late
    omega
  · exact late.ne (Query.update.inj same).2.symm
  · contradiction
  contradiction

theorem classify (mem : p ∈ records r rows) :
    (∃ u d, p = .update u d) ∨ ∃ t ∈ rows,
      p = .compromise t.who (t.snapshot r) ∨ p = .challenge t.who t.ctr (t.op + r) := by
  obtain ⟨t,h,incl⟩ := in_records.mp mem
  simp only [Row.entries,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at incl
  rcases incl with turn | leak | rot | test
  · obtain ⟨_,_,rfl⟩ := turns_only _ _ _ turn
    exact .inl ⟨_,_,rfl⟩
  · exact .inr ⟨_,h,.inl leak⟩
  · exact .inl ⟨_,_,rot⟩
  exact .inr ⟨_,h,.inr test⟩

theorem leaks (good : (a :: b :: xs).Nodup)
    (leak : Query.compromise x s ∈ history a b xs r rows) :
    ∃ t ∈ rows, x = t.who ∧ s = t.snapshot r := by
  rcases List.mem_append.mp leak with start | suffix
  · rcases setup_or_new start with prior | bad | bad | ⟨_,bad⟩ <;> try contradiction
    exact (early good _ prior).elim
  rcases classify suffix with ⟨_,_,bad⟩ | ⟨t,h,yes | bad⟩ <;> try contradiction
  exact ⟨_,h,Query.compromise.inj yes⟩

theorem asks (good : (a :: b :: xs).Nodup)
    (ask : Query.challenge x j e ∈ history a b xs r rows) :
    e = base xs ∨ ∃ t ∈ rows, x = t.who ∧ j = t.ctr ∧ e = t.op + r := by
  rcases List.mem_append.mp ask with start | suffix
  · rcases setup_or_new start with prior | bad | yes | ⟨_,bad⟩ <;> try contradiction
    · exact (early good _ prior).elim
    exact .inl (Query.challenge.inj yes).2.2
  rcases classify suffix with ⟨_,_,bad⟩ | ⟨t,h,bad | yes⟩ <;> try contradiction
  exact .inr ⟨_,h,Query.challenge.inj yes⟩

theorem invited (good : (a :: b :: xs).Nodup)
    (add : Query.add x y e ∈ history a b xs r rows) : e < base xs := by
  rcases List.mem_append.mp add with start | suffix
  · rcases setup_or_new start with prior | bad | bad | ⟨_,bad⟩ <;> try contradiction
    exact (early good _ prior).2
  rcases classify suffix with ⟨_,_,bad⟩ | ⟨_,_,bad | bad⟩ <;> contradiction

theorem intervals {pre : List (Query U)} (serial : Serial d (pre ++ records r rows))
    (valid : ∀ t ∈ rows, t.Valid g c r) :
    rows.Pairwise (fun t z ↦ t.op + r < z.op) := by
  induction rows generalizing pre with
  | nil => simp
  | cons t tail ih =>
    have all : Serial d ((pre ++ t.entries r) ++ records r tail) := by
      rw [List.append_assoc]
      exact serial
    rw [List.pairwise_cons]
    refine ⟨?_,ih all (fun z hz ↦ valid z (List.mem_cons_of_mem _ hz))⟩
    obtain ⟨p,_,low,high⟩ := Passing.separate all
    intro z hz
    have late := (valid z (List.mem_cons_of_mem _ hz)).late
    have lo : t.op + r ≤ p := low (.update t.who (t.op+r))
      (List.mem_append_right _ (by simp [Row.entries]))
    have hi : p < z.op := high (.update z.who z.op)
      (in_records.mpr ⟨z,hz,(z.rotations _ _ _).mpr ⟨rfl,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩⟩⟩)
      (Nat.zero_lt_of_lt late)
    exact Nat.lt_of_le_of_lt lo hi

theorem prior_or_restored (serial : Serial d (history a b xs r rows))
    (valid : ∀ t ∈ rows, t.Valid g c r) (ht : t ∈ rows) (hw : w ∈ rows) :
    t.op + r < w.op ∨ w.op + r ≤ t.op + r := by
  have pair := intervals serial valid
  clear serial valid
  induction rows with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp pair
    rcases List.mem_cons.mp ht with rfl | tailT
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact .inr le_rfl
      exact .inl (first w hw)
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr ((first t tailT).le.trans (Nat.le_add_right _ _))
    exact ih tailT hw rest

end LocalCycles
end Proofs.BeeKEM.Security.Live.Phase
