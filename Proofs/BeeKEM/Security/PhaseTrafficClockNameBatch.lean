module

public import Proofs.BeeKEM.Security.PhaseTrafficClockNameFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Batch

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2}

open Polar.Stagger (author)
open Pack (endsAt)

def done (F : Feature m q 2) (xs : List (Query (User m))) (x : User m) (i : Wide.Slot q) :=
  Finset.univ.filter fun j ↦ j < i ∧ (x,j.val+1) ∈ Scan.updates xs ∧
    F.get j (throughRow j xs) = 1

def prior (F : Feature m q 2) (xs : List (Query (User m))) (x : User m)
    (i : Wide.Slot q) : Fin (q+2) :=
  ⟨(done F xs x i).card,Nat.lt_succ_of_le (by
    simpa using Finset.card_le_univ (done F xs x i))⟩

theorem done_iff : j ∈ done F qs x i ↔
    j < i ∧ Query.update x (j.val+1) ∈ qs ∧ F.get j (throughRow j qs) = 1 := by
  simp only [done,Finset.mem_filter,Finset.mem_univ,true_and,Scan.mem_updates]

theorem nested {a : Query (User m)} (mem : a ∈ throughRow i qs) (eq : endsAt j a = true) :
    throughRow j (throughRow i qs) = throughRow j qs := by
  induction qs with
  | nil => contradiction
  | cons b xs ih =>
    cases h : endsAt i b with
    | true =>
      have same : a = b := by simpa [throughRow,h] using mem
      subst b
      simp [throughRow,eq,h]
    | false =>
      simp only [throughRow,h,Bool.false_eq_true,↓reduceIte] at mem ⊢
      rcases List.mem_cons.mp mem with rfl | hit
      · simp [eq]
      rw [ih hit]

theorem prior_at (log : Serial 1 qs) :
    prior F (throughRow i qs) x i = prior F qs x i := by
  have same : done F (throughRow i qs) x i = done F qs x i := by
    ext j
    rw [done_iff,done_iff]
    constructor
    · rintro ⟨lt,up,mark⟩
      rw [nested up ((Pack.endsAt_iff j _).mpr rfl)] at mark
      exact ⟨lt,((log.through_update x).mp up).1,mark⟩
    rintro ⟨lt,up,mark⟩
    have mem := (log.through_update (s := i) x).mpr ⟨up,lt.le⟩
    exact ⟨lt,mem,by rwa [nested mem ((Pack.endsAt_iff j _).mpr rfl)]⟩
  exact Fin.ext (congrArg Finset.card same)

theorem prior_lt (up : Query.update x (i.val+1) ∈ qs) (mark : F.get i (throughRow i qs) = 1)
    (lt : i < j) : prior F qs x i < prior F qs x j := by
  change (done F qs x i).card < (done F qs x j).card
  apply Finset.card_lt_card
  constructor
  · intro a mem
    obtain ⟨early,ok⟩ := done_iff.mp mem
    exact done_iff.mpr ⟨early.trans lt,ok⟩
  intro sub
  exact (lt_irrefl i) (done_iff.mp (sub (done_iff.mpr ⟨lt,up,mark⟩))).1

theorem prior_same (stable : Stable F) (log : List.Forall₂ Weakens qs ys) :
    prior F qs x i = prior F ys x i := by
  have same : done F qs x i = done F ys x i := by
    ext j
    rw [done_iff,done_iff,update_same log,stable j _ _ (Polar.Stagger.through log)]
  exact Fin.ext (congrArg Finset.card same)

abbrev size (m q : Nat) := (m+1) * ((q+2)*(q+2)) + 1

def name (x : User m) (n c : Fin (q+2)) : Fin (size m q) :=
  (finProdFinEquiv (x,finProdFinEquiv (n,c))).succ

def suffix (i : Wide.Slot q) (flag : Fin 2) : Fin (q+2) :=
  if flag = 1 then 0 else i.succ

def field (F : Feature m q 2) : Feature m q (size m q) where
  get i xs := match author xs.getLast? with
    | none => 0
    | some u => name u (prior F xs u i) (suffix i (F.get i xs))

theorem stable (ok : Stable F) : Stable (field F) := by
  intro i xs ys weak
  simp only [field,Polar.Stagger.last weak,prior_same ok weak,ok i xs ys weak]

theorem name_injective {n a v b : Fin (q+2)}
    (eq : name x n a = name y v b) : x = y ∧ n = v ∧ a = b := by
  obtain ⟨same,tail⟩ := Prod.mk.inj (finProdFinEquiv.injective (Fin.succ_injective _ eq))
  exact ⟨same,Prod.mk.inj (finProdFinEquiv.injective tail)⟩

theorem label_at (log : Serial 1 t.log) (up : Query.update x (i.val+1) ∈ t.log) :
    label (field F) t i = name x (prior F t.log x i) (suffix i (label F t i)) := by
  simp only [label,field,(log.last_update x).mpr up,Polar.Stagger.author,prior_at log]

theorem distinct (log : Serial 1 t.log) : Distinct (field F) t := by
  rintro i j ⟨x,up⟩ ⟨y,rot⟩ eq
  rw [label_at log up,label_at log rot] at eq
  obtain ⟨rfl,same,tail⟩ := name_injective eq
  by_cases old : label F t i = 1
  · have new : label F t j = 1 := by
      by_contra no
      rw [suffix,ite_eq_left old,suffix,ite_eq_right no] at tail
      exact Fin.succ_ne_zero _ tail.symm
    rcases lt_trichotomy i j with before | together | after
    · exact ((prior_lt up old before).ne same).elim
    · exact together
    exact ((prior_lt rot new after).ne same.symm).elim
  rw [suffix,ite_eq_right old,suffix] at tail
  split at tail
  · exact (Fin.succ_ne_zero _ tail).elim
  exact Fin.succ_injective _ tail

end Batch

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names
