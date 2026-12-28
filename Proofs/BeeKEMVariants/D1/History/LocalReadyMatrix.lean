module

public import Proofs.BeeKEMVariants.D1.History.LocalReadyTest

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalReady

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open BeeKEMVariants.Dynamic.TransportReview

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Fin r → Finset (Fin w)} {order : List (Fin r)} {num : Fin r → ℕ}

def team (p : Population U w r) (i : Fin r) : Finset U :=
  {p.b i,p.a i,p.root}

structure Waiting (g : History U) (p : Population U w r) (u : Fin w ↪ ℕ)
    (K : Fin r → View) (i : Fin r) : Prop where
  couple : Couple g p.root (p.a i) (p.b i) (K i)
  stock : Stock g (K i) u
  first : Cold g u (p.a i)
  second : Cold g u (p.b i)

structure Chosen (g : History U) (p : Population U w r) (u : Fin w ↪ ℕ)
    (K : Fin r → View) (X Y : Fin r → Finset (Fin w)) (i : Fin r) : Prop where
  pair : Poised g (K i) (team p i) u (p.a i) (p.b i) (X i) (Y i)
  scene : Scene g (K i) (team p i)
  first : Cold g u (p.a i)
  second : Cold g u (p.b i)

variable {i j : Fin r}

theorem Waiting.later (wait : Waiting g p u K' i) (ext : g.Extends h)
    (left : h.inbox (p.a i) = g.inbox (p.a i))
    (right : h.inbox (p.b i) = g.inbox (p.b i)) : Waiting h p u K' i :=
  ⟨wait.couple.later ext left right,wait.stock.later ext,
    wait.first.later wait.stock ext,wait.second.later wait.stock ext⟩

theorem Chosen.later (picked : Chosen g p u K' X Y i) (ext : g.Extends h)
    (left : h.inbox (p.a i) = g.inbox (p.a i))
    (right : h.inbox (p.b i) = g.inbox (p.b i)) : Chosen h p u K' X Y i :=
  ⟨picked.pair.later ext left right,picked.scene.later ext,
    picked.first.later picked.pair.old ext,picked.second.later picked.pair.old ext⟩

def selectRows (p : Population U w r) (addr : Fin w → U × ℕ)
    (X Y : Fin r → Finset (Fin w)) (order : List (Fin r)) :=
  order.flatMap fun i ↦ choices addr (p.a i) (p.b i) (X i) (Y i)

omit [DecidableEq U] in
theorem selectRows_length (p : Population U w r) (addr : Fin w → U × ℕ)
    (X Y : Fin r → Finset (Fin w)) (order : List (Fin r)) :
    (selectRows p addr X Y order).length = (order.map fun i ↦ (X i).card + (Y i).card).sum := by
  induction order with
  | nil => rfl
  | cons i order ih =>
    simp only [selectRows,List.flatMap_cons,List.length_append,choices_length,List.map_cons,
      List.sum_cons]
    exact congrArg (_ + ·) ih

omit [DecidableEq U] in
theorem Population.aa_ne (p : Population U w r) (ne : i ≠ j) : p.a i ≠ p.a j :=
  fun eq ↦ ne (p.sep.left eq)

omit [DecidableEq U] in
theorem Population.bb_ne (p : Population U w r) (ne : i ≠ j) : p.b i ≠ p.b j :=
  fun eq ↦ ne (p.sep.right eq)

theorem first_phase (idx : Indexed s u addr) (once : order.Nodup)
    (pre : ∀ i ∈ order, Waiting s.hist p u K' i)
    (X Y : Fin r → Finset (Fin w)) :
    let qs := selectRows p addr X Y order
    let g := (Ledger.run s qs).hist
    ReadOnly s qs ∧ (∀ i ∈ order, Chosen g p u K' X Y i) ∧
    ∀ z, (∀ i ∈ order, z ≠ p.a i) → (∀ i ∈ order, z ≠ p.b i) → g.inbox z = s.hist.inbox z := by
  induction order generalizing s with
  | nil => exact ⟨⟨.nil _,rfl⟩,fun _ bad ↦ by contradiction,fun _ _ _ ↦ rfl⟩
  | cons i order ih =>
    obtain ⟨miss,unique⟩ := List.nodup_cons.mp once
    let qs := choices addr (p.a i) (p.b i) (X i) (Y i)
    let t := Ledger.run s qs
    let tail := selectRows p addr X Y order
    have step : Ledger.Progress s t := Ledger.run_progress s qs
    have endStep := Ledger.run_progress t tail
    have ready := pre i (List.mem_cons_self ..)
    have c := ready.couple
    obtain ⟨one,now,other⟩ := choices_run idx c.roster.toLiveSet ready.stock
      (show p.a i ∈ team p i by simp [team])
      (show p.b i ∈ team p i by simp [team]) c.apart c.first c.second (X i) (Y i)
    have atI : Chosen t.hist p u K' X Y i := ⟨now,c.roster.later step.hist,
      ready.first.later ready.stock step.hist,ready.second.later ready.stock step.hist⟩
    have rest (j) (mem : j ∈ order) : Waiting t.hist p u K' j := by
      have ne : j ≠ i := fun eq ↦ miss (eq ▸ mem)
      exact (pre _ (List.mem_cons_of_mem _ mem)).later step.hist
        (other _ (p.aa_ne ne) (p.sep.disjoint _ _))
        (other _ (Ne.symm (p.sep.disjoint _ _)) (p.bb_ne ne))
    obtain ⟨two,next,out⟩ := ih (idx.later step) unique rest
    change ReadOnly s (qs ++ tail) ∧ _
    refine ⟨one.append two,?_,?_⟩
    · intro j mem
      change Chosen (Ledger.run s (qs ++ tail)).hist _ _ _ _ _ _
      rw [Ledger.run_append]
      rcases List.mem_cons.mp mem with rfl | later
      · apply atI.later endStep.hist
        · exact out _ (fun k hk ↦ p.aa_ne (fun eq ↦ miss (eq.symm ▸ hk)))
            (fun _ _ ↦ p.sep.disjoint _ _)
        exact out _ (fun _ _ ↦ Ne.symm (p.sep.disjoint _ _))
          (fun k hk ↦ p.bb_ne (fun eq ↦ miss (eq.symm ▸ hk)))
      exact next _ later
    intro z za zb
    change (Ledger.run s (qs ++ tail)).hist.inbox z = _
    rw [Ledger.run_append]
    exact (out _ (fun _ h ↦ za _ (List.mem_cons_of_mem _ h))
      (fun _ h ↦ zb _ (List.mem_cons_of_mem _ h))).trans
        (other _ (za _ (List.mem_cons_self ..)) (zb _ (List.mem_cons_self ..)))

end BeeKEMVariants.Dynamic.D1LocalReady
