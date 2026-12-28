module

public import Proofs.BeeKEM.Security.CostChain
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost

variable {U : Type} {qs : List (Query U)} {g : DAG} {s : View} {x : U}
  {κ q v c o p : Nat}

def everyUpdate (qs : List (Query U)) (f : Nat → Tick Bool) :=
  every qs fun
    | .update _ i => (f i).map id
    | _ => ⟨true, 1⟩

@[simp] theorem everyUpdate_true (f : Nat → Tick Bool) :
    (everyUpdate qs f).value = true ↔ ∀ i, IsUpdate qs i → (f i).value = true := by
  rw [everyUpdate, every_true]
  constructor
  · rintro h i ⟨u, hu⟩
    exact h (.update u i) hu
  · intro h a ha
    cases a <;> try rfl
    exact h _ ⟨_, ha⟩

theorem everyUpdate_steps {f : Nat → Tick Bool} (len : qs.length ≤ q)
    (each : ∀ i, IsUpdate qs i → (f i).steps ≤ p) :
    (everyUpdate qs f).steps ≤ scanBound q (p + 1) := by
  apply every_steps len
  intro a ha
  cases a <;> try exact Nat.succ_le_succ (Nat.zero_le _)
  exact Nat.succ_le_succ (each _ ⟨_, ha⟩)

def latest (g : DAG) (qs : List (Query U)) (s : View) (h o : Nat) :=
  (Tick.both ⟨decide (o ∈ s), 1⟩ (beforeOrAt g o h)).both
    (everyUpdate qs fun j ↦
      (Tick.both ⟨decide (j ∈ s), 1⟩ (beforeOrAt g j h)).implies
        ⟨decide (o ∉ g.past j), 2⟩)

theorem latest_true (hu : IsUpdate qs o) (h : Nat) :
    (latest g qs s h o).value = true ↔ LatestAt g qs s h o := by
  simp only [latest, Tick.both_true, decide_eq_true_eq, beforeOrAt_true, everyUpdate_true,
    Tick.implies_true, LatestAt]
  constructor
  · rintro ⟨⟨mem, atH⟩, maximal⟩
    exact ⟨mem, atH, hu, fun j hj atJ uj ↦ maximal j uj ⟨hj, atJ⟩⟩
  · rintro ⟨mem, atH, _, maximal⟩
    exact ⟨⟨mem, atH⟩, fun j uj hj ↦ maximal j hj.1 hj.2 uj⟩

def latestBound (q : Nat) := 5 + scanBound q (9 + 1) + 1

theorem latest_steps (h : Nat) (len : qs.length ≤ q) :
    (latest g qs s h o).steps ≤ latestBound q := by
  exact Nat.add_le_add_right (Nat.add_le_add (le_refl 5)
    (everyUpdate_steps len (fun _ _ ↦ le_refl 9))) 1

def relevant (g : DAG) (qs : List (Query U)) (s : View) (o : Nat) : Tick Bool :=
  let nodes := s.sort (· ≤ ·)
  let hit := someOf nodes fun h ↦
    (every nodes fun j ↦ ⟨decide (h ∉ g.past j), 2⟩).both (latest g qs s h o)
  ⟨hit.value, hit.steps + 1⟩

theorem relevant_true (hu : IsUpdate qs o) :
    (relevant g qs s o).value = true ↔ o ∈ ctou g qs s := by
  simp only [relevant, someOf_true, Finset.mem_sort, Tick.both_true, every_true,
    decide_eq_true_eq, latest_true hu, ctou, Set.mem_ofPred_eq, Head, and_assoc]

def relevantBound (q v : Nat) := scanBound v (scanBound v 2 + latestBound q + 1) + 1

theorem relevant_steps (len : qs.length ≤ q) (size : s.card ≤ v) :
    (relevant g qs s o).steps ≤ relevantBound q v := by
  have vs : (s.sort (· ≤ ·)).length ≤ v := by simpa using size
  apply Nat.add_le_add_right _ 1
  apply someOf_steps vs
  intro h _
  exact Nat.add_le_add_right (Nat.add_le_add (every_steps vs (fun _ _ ↦ le_refl 2))
    (latest_steps h len)) 1

theorem relevant_poly {q v : Nat → Nat} (hq : PolyBound q) (hv : PolyBound v) :
    PolyBound (fun z ↦ relevantBound (q z) (v z)) :=
  let l := ((PolyBound.const 5).add (scan_poly hq (PolyBound.const (9 + 1)))).add
    (PolyBound.const 1)
  (scan_poly hv (((scan_poly hv (PolyBound.const 2)).add l).add (PolyBound.const 1))).add
    (PolyBound.const 1)

def concurrent (g : DAG) (i j : Nat) : Tick Bool :=
  ⟨decide (i ≠ j ∧ i ∉ g.past j ∧ j ∉ g.past i), 5⟩

@[simp] theorem concurrent_true (i j : Nat) :
    (concurrent g i j).value = true ↔ Concurrent g i j := by
  simp [concurrent, Concurrent]

variable [DecidableEq U]

def pcs (g : DAG) (qs : List (Query U)) (c : Nat) (x : U) (o : Nat) :=
  someOf qs fun
    | .update y i =>
      (Tick.both ⟨decide (x = y), 1⟩ (before g o i)).both (beforeOrAt g i c)
    | _ => ⟨false, 1⟩

theorem pcs_true : (pcs g qs c x o).value = true ↔ PCS g qs c x o := by
  rw [pcs, someOf_true]
  constructor
  · rintro ⟨a, ha, ok⟩
    cases a <;> simp at ok
    obtain ⟨⟨rfl, pre⟩, last⟩ := ok
    exact ⟨_, ha, pre, last⟩
  · rintro ⟨i, hi, pre, last⟩
    exact ⟨.update x i, hi, by simp [pre, last]⟩

theorem pcs_steps (len : qs.length ≤ q) :
    (pcs g qs c x o).steps ≤ scanBound q 7 := by
  apply someOf_steps len
  intro a _
  cases a <;> first | exact le_refl 7 | exact (show 1 ≤ 7 from by decide)

def pair (g : DAG) (κ : Nat) (qs : List (Query U)) (c : Nat) (x : U) (o : Nat) :=
  (chain g qs x o (before g c) κ).either ((pcs g qs c x o).either
    ((chain g qs x o (concurrent g c) κ).both (concurrent g c o)))

theorem pair_true :
    (pair g κ qs c x o).value = true ↔
      FSU g κ qs c x o ∨ PCS g qs c x o ∨ CFS g κ qs c x o := by
  simp only [pair, Tick.either_true, Tick.both_true, chain_true, before_true, concurrent_true,
    pcs_true, FSU, CFS]
  apply or_congr Iff.rfl (or_congr Iff.rfl _)
  constructor
  · rintro ⟨⟨pos, f, ch, first, last⟩, ho⟩
    exact ⟨pos, f, ch, last, first, ho⟩
  · rintro ⟨pos, f, ch, last, first, ho⟩
    exact ⟨⟨pos, f, ch, first, last⟩, ho⟩

def pairBound (q : Nat) :=
  chainBound q + (scanBound q 7 + (chainBound q + 5 + 1) + 1) + 1

theorem pair_steps (len : qs.length ≤ q) :
    (pair g κ qs c x o).steps ≤ pairBound q := by
  exact Nat.add_le_add_right (Nat.add_le_add
    (chain_steps o len (fun _ ↦ show 1 ≤ 5 from by decide))
    (Nat.add_le_add_right (Nat.add_le_add (pcs_steps len)
      (Nat.add_le_add_right (Nat.add_le_add
        (chain_steps o len (fun _ ↦ le_refl 5)) (le_refl 5)) 1)) 1)) 1

theorem pair_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ pairBound (q z)) :=
  let h := chain_poly hq
  let one := PolyBound.const 1
  (h.add (((scan_poly hq (PolyBound.const 7)).add ((h.add (PolyBound.const 5)).add one)).add
    one)).add one

def check (g : DAG) (κ : Nat) (qs : List (Query U)) : Tick Bool :=
  every qs fun
    | .challenge _ _ c => (every qs fun
      | .compromise x s => (everyUpdate qs fun o ↦
        (relevant g qs s o).implies (pair g κ qs c x o)).map id
      | _ => ⟨true, 1⟩).map id
    | _ => ⟨true, 1⟩

theorem check_iff (g : DAG) (κ : Nat) (qs : List (Query U)) :
    (check g κ qs).value = true ↔ BeePred g κ qs := by
  rw [check, every_true]
  constructor
  · intro ok a n c hc x s hs o ho
    have hu := (ctou_seen ho).2
    have h := ok (.challenge a n c) hc
    simp only [Tick.map, id, every_true] at h
    have h' := h (.compromise x s) hs
    simp only [everyUpdate_true] at h'
    exact pair_true.mp ((Tick.implies_true _ _).mp (h' o hu) ((relevant_true hu).mpr ho))
  · intro ok a ha
    cases a <;> try rfl
    rename_i u n c
    simp only [Tick.map, id, every_true]
    intro z hz
    cases z <;> try rfl
    rename_i x s
    rw [everyUpdate_true]
    intro o hu
    exact (Tick.implies_true _ _).mpr fun ho ↦
      pair_true.mpr (ok u n c ha x s hz o ((relevant_true hu).mp ho))

def ViewBound (qs : List (Query U)) (v : Nat) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → s.card ≤ v

def checkBound (q v : Nat) :=
  scanBound q (scanBound q (scanBound q (relevantBound q v + pairBound q + 2 + 1) + 1) + 1)

theorem check_steps (len : qs.length ≤ q) (views : ViewBound qs v) :
    (check g κ qs).steps ≤ checkBound q v := by
  apply every_steps len
  intro a _
  cases a <;> try exact Nat.succ_le_succ (Nat.zero_le _)
  apply Nat.succ_le_succ
  apply every_steps len
  intro z hz
  cases z <;> try exact Nat.succ_le_succ (Nat.zero_le _)
  apply Nat.succ_le_succ
  apply everyUpdate_steps len
  intro o _
  exact Nat.add_le_add_right
    (Nat.add_le_add (relevant_steps len (views _ _ hz)) (pair_steps len)) 2

theorem check_poly {q v : Nat → Nat} (hq : PolyBound q) (hv : PolyBound v) :
    PolyBound (fun z ↦ checkBound (q z) (v z)) :=
  let one := PolyBound.const 1
  let test := ((relevant_poly hq hv).add (pair_poly hq)).add (PolyBound.const 2)
  scan_poly hq ((scan_poly hq ((scan_poly hq (test.add one)).add one)).add one)

end Proofs.BeeKEM.Security.Cost
