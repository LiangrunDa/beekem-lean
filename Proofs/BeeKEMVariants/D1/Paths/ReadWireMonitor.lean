module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireCut

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire
variable {α β γ : Type} {Q M : ℕ} {fn : Word → Read M} {xs ys : List Word}

theorem measured_batch (fn : Word → Read M) (xs : List Word) :
    Measured fn xs (takeBatch fn xs) := by
  induction xs with
  | nil => exact pure_measured fn []
  | cons w tail ih =>
    rw [takeBatch]
    exact Measured.next (ys := tail) (first_measured fn w) (fun msg ↦ ih.change (msg :: ·))

theorem monitored (x : Fin M) (pos : 0 < Q) (k : ℕ) (fn : Word → Read M)
    (bs : List (Batch M β)) :
    Measured fn (bs.flatMap Batch.frames) (monitor x pos k fn bs) := by
  induction bs using List.reverseRecOn with
  | nil => exact pure_measured fn _
  | append_singleton bs b ih =>
    dsimp only [monitor] at *
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,addBatch,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact ih.next fun a ↦ (measured_batch fn b.frames).change
      fun ms ↦ advance a x pos k ms b.key

theorem Measured.success {r : Counted α} (h : Measured fn xs r) :
    r.value.isSome = true ↔ Passed fn xs := by
  obtain ⟨used,stop,_⟩ := h
  unfold Stop at stop
  split at stop
  · rename_i yes
    exact iff_of_true yes stop.1
  · rename_i no
    refine iff_of_false no ?_
    obtain ⟨before,w,after,eq,_,fail,_⟩ := stop
    intro ok
    have got := ok w (by rw [eq]; simp)
    simp [fail] at got

theorem Stop.initial {used : List Word} {good : Bool} (s : Stop fn xs used good) :
    ∃ tail, xs = used ++ tail := by
  unfold Stop at s
  split at s
  · exact ⟨[],by rw [s.2,List.append_nil]⟩
  obtain ⟨before,w,after,eq,_,_,visit⟩ := s
  exact ⟨after,by rw [eq,visit,List.append_assoc]; rfl⟩

theorem per_frame (fn : Word → Read M) (xs : List Word)
    (each : ∀ w ∈ xs, (fn w).ticks ≤ 8000*w.length+24 ∧ (fn w).checks = 1) :
    spending (fun w ↦ (fn w).ticks) xs ≤ limit xs ∧
      spending (fun w ↦ (fn w).checks) xs = xs.length := by
  induction xs with
  | nil => exact ⟨le_rfl,rfl⟩
  | cons w tail ih =>
    obtain ⟨step,one⟩ := each w List.mem_cons_self
    obtain ⟨budget,count⟩ := ih fun _ mem ↦ each _ (List.mem_cons_of_mem _ mem)
    simp only [spending,limit,List.length_cons,List.map_cons,List.sum_cons] at *
    constructor <;> omega

structure Reading (fn : Word → Read M) (xs : List Word) (r : Counted α) : Prop where
  measured : Measured fn xs r
  possible : r.value.isSome = true ↔ Passed fn xs
  used : ∃ prefixUsed, Stop fn xs prefixUsed r.value.isSome ∧
    r.steps ≤ limit prefixUsed ∧ r.calls = prefixUsed.length
  cost : r.steps ≤ limit xs
  count : r.calls ≤ xs.length
  complete : r.value.isSome = true → r.calls = xs.length

theorem Measured.reading {r : Counted α} (h : Measured fn xs r)
    (each : ∀ w ∈ xs, (fn w).ticks ≤ 8000*w.length+24 ∧ (fn w).checks = 1) :
    Reading fn xs r := by
  have saved := h
  obtain ⟨used,stop,steps,calls⟩ := h
  obtain ⟨tail,eq⟩ := stop.initial
  have mem {w} (hi : w ∈ used) : w ∈ xs :=
    eq.symm ▸ (List.mem_append.mpr (.inl hi) : w ∈ used ++ tail)
  obtain ⟨budget,count⟩ := per_frame fn used fun _ hi ↦ each _ (mem hi)
  rw [← steps] at budget
  rw [← calls] at count
  refine ⟨saved,saved.success,⟨used,stop,budget,count⟩,?_,?_,?_⟩
  · rw [eq]
    apply budget.trans
    simp only [limit,List.map_append,List.sum_append,List.length_append]
    omega
  · rw [count,eq,List.length_append]
    omega
  intro yes
  rw [Stop,ite_eq_left yes] at stop
  rw [count,stop.2]

end BeeKEMVariants.Dynamic.D1ReadWire
