module

public import Proofs.BeeKEMVariants.D1.History.LocalReadyRounds

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalReady

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open BeeKEMVariants.Dynamic.TransportReview

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

theorem old_rows (main : Main g o) (xs : Fin w → U) (unique : Function.Injective xs)
    (fresh : ∀ j, Fresh g (xs j)) :
    ∃ h, ∃ u : Fin w ↪ ℕ, Route o g h (4*w) (6*w) ∧ Main h o ∧
      Pure g (g.inbox o) h (h.inbox o) ∧ (∀ j, Old h (h.inbox o) o (xs j) (u j)) ∧
      ∀ z, z ≠ o → (∀ i, z ≠ xs i) → Still g h z := by
  induction w generalizing g with
  | zero =>
    exact ⟨g,⟨Fin.elim0,fun i ↦ Fin.elim0 i⟩,.nil _,main,.same (.refl _) _,
      fun i ↦ Fin.elim0 i,fun z _ _ ↦ .refl _ z⟩
  | succ w ih =>
    obtain ⟨t,i,one,first,ext,old,rest⟩ := prior_round main (fresh 0)
    let ys : Fin w → U := fun j ↦ xs j.succ
    have inj : Function.Injective ys := fun _ _ eq ↦ Fin.succ_injective _ (unique eq)
    have ready (j : Fin w) : Fresh t (ys j) := by
      have ne : ys j ≠ o := fun eq ↦ (fresh j.succ).absent main.sub
        (main.inside _ (Finset.mem_singleton.mpr eq))
      have other : ys j ≠ xs 0 := fun eq ↦ Fin.succ_ne_zero j (unique eq)
      exact (rest _ ne other).fresh (fresh j.succ)
    obtain ⟨h,u,tail,last,more,others,untouched⟩ := ih first ys inj ready
    let ids : Fin (w+1) → ℕ := Fin.cons i u
    have seen (j : Fin (w+1)) : Old h (h.inbox o) o (xs j) (ids j) := by
      cases j using Fin.cases with
      | zero => exact old.pure more
      | succ j => exact others j
    have different : Function.Injective ids := by
      intro j k eq
      apply unique
      exact Event.update.inj ((seen j).event.symm.trans
        ((congrArg h.event eq).trans (seen k).event))
    refine ⟨h,⟨ids,different⟩,?_,last,ext.trans more,seen,?_⟩
    · rw [Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ 4,Nat.add_comm _ 6]
      exact one.trans tail
    intro z zo zx
    exact (rest z zo (zx 0)).trans (untouched z zo (fun j ↦ zx j.succ))

structure Separate (a b : Fin r → U) : Prop where
  left : Function.Injective a
  right : Function.Injective b
  disjoint : ∀ i j, a i ≠ b j

omit [DecidableEq U] in
theorem Separate.tail {a b : Fin (r+1) → U} (sep : Separate a b) :
    Separate (fun i : Fin r ↦ a i.succ) (fun i : Fin r ↦ b i.succ) :=
  ⟨fun _ _ eq ↦ Fin.succ_injective _ (sep.left eq),
   fun _ _ eq ↦ Fin.succ_injective _ (sep.right eq),
   fun i j ↦ sep.disjoint i.succ j.succ⟩

theorem pairs (main : Main g o) (stock : Stock g (g.inbox o) u)
    (a b : Fin r → U) (sep : Separate a b)
    (newA : ∀ i, Fresh g (a i)) (newB : ∀ i, Fresh g (b i)) :
    ∃ h, Route o g h (6*r) (12*r) ∧ Main h o ∧ Pure g (g.inbox o) h (h.inbox o) ∧
      (∀ i, ∃ K, Couple h o (a i) (b i) K ∧ Stock h K u) ∧
      ∀ z, z ≠ o → (∀ i, z ≠ a i) → (∀ i, z ≠ b i) → Still g h z := by
  induction r generalizing g with
  | zero =>
    exact ⟨g,.nil _,main,.same (.refl _) _,fun i ↦ Fin.elim0 i,
      fun z _ _ _ ↦ .refl _ z⟩
  | succ r ih =>
    have miss {x : U} (fresh : Fresh g x) : x ≠ o :=
      fun eq ↦ fresh.absent main.sub (main.inside _ (Finset.mem_singleton.mpr eq))
    obtain ⟨t,K,one,first,next,freeze,old,rest⟩ :=
      pair_round main (newA 0) (newB 0) (sep.disjoint 0 0)
    have readyA (j : Fin r) : Fresh t (a j.succ) := by
      apply (rest _ (miss (newA j.succ))
        (fun eq ↦ Fin.succ_ne_zero j (sep.left eq)) (sep.disjoint _ _)).fresh
      exact newA _
    have readyB (j : Fin r) : Fresh t (b j.succ) := by
      apply (rest _ (miss (newB j.succ)) (Ne.symm (sep.disjoint _ _))
        (fun eq ↦ Fin.succ_ne_zero j (sep.right eq))).fresh
      exact newB _
    obtain ⟨h,tail,last,more,others,untouched⟩ :=
      ih first (stock.pure next) _ _ sep.tail readyA readyB
    refine ⟨h,?_,last,next.trans more,?_,?_⟩
    · rw [Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ 6,Nat.add_comm _ 12]
      exact one.trans tail
    · intro i
      cases i using Fin.cases with
      | zero =>
        refine ⟨K,old.later more.le ?_ ?_,(stock.pure freeze).later more.le⟩
        · exact (untouched _ (miss (newA 0))
            (fun j eq ↦ Fin.succ_ne_zero j (sep.left eq.symm)) (fun _ ↦ sep.disjoint _ _)).box
        exact (untouched _ (miss (newB 0)) (fun _ ↦ Ne.symm (sep.disjoint _ _))
          (fun j eq ↦ Fin.succ_ne_zero j (sep.right eq.symm))).box
      | succ i => exact others i
    intro z zo za zb
    exact (rest z zo (za 0) (zb 0)).trans
      (untouched z zo (fun j ↦ za j.succ) (fun j ↦ zb j.succ))

structure Population (U : Type) (w r : ℕ) where
  root : U
  former : Fin w → U
  a : Fin r → U
  b : Fin r → U
  unique : Function.Injective former
  sep : Separate a b
  xa : ∀ j, former j ≠ root
  aa : ∀ j, a j ≠ root
  ba : ∀ j, b j ≠ root
  ax : ∀ i j, a i ≠ former j
  bx : ∀ i j, b i ≠ former j

def people (w r : ℕ) : Population (Fin (1+w+2*r)) w r where
  root := ⟨0,by omega⟩
  former j := ⟨1+j.val,by omega⟩
  a i := ⟨1+w+i.val,by omega⟩
  b i := ⟨1+w+r+i.val,by omega⟩
  unique := by intro i j h; simp [Fin.ext_iff] at *; omega
  sep := by constructor <;> intro i j <;> simp [Fin.ext_iff]; omega
  xa := by intro j; simp [Fin.ext_iff]
  aa := by intro j; simp [Fin.ext_iff]
  ba := by intro j; simp [Fin.ext_iff]
  ax := by intro i j; simp [Fin.ext_iff]; omega
  bx := by intro i j; simp [Fin.ext_iff]; omega

structure Prepared (p : Population U w r) (g : History U) (u : Fin w ↪ ℕ) : Prop where
  main : Main g p.root
  old : ∀ j, Old g (g.inbox p.root) p.root (p.former j) (u j)
  groups : ∀ i, ∃ K, Couple g p.root (p.a i) (p.b i) K ∧ Stock g K u

theorem setup (p : Population U w r) :
    ∃ g u, Route p.root (History.empty p.root) g (1+4*w+6*r) (1+6*w+12*r) ∧ Prepared p g u := by
  obtain ⟨c,start,main,fresh⟩ := boot p.root
  obtain ⟨g,u,rows,line,_,archive,stay⟩ :=
    old_rows main p.former p.unique (fun j ↦ fresh _ (p.xa j))
  have stock : Stock g (g.inbox p.root) u := ⟨fun j ↦ (archive j).known,
    fun j ↦ ⟨_,(archive j).event⟩,fun j ↦ (archive j).skip,fun j ↦ (archive j).past⟩
  obtain ⟨h,groups,last,ext,stations,_⟩ :=
    pairs line stock p.a p.b p.sep
      (fun i ↦ (stay _ (p.aa i) (p.ax i)).fresh (fresh _ (p.aa i)))
      (fun i ↦ (stay _ (p.ba i) (p.bx i)).fresh (fresh _ (p.ba i)))
  exact ⟨h,u,(start.trans rows).trans groups,last,fun j ↦ (archive j).pure ext,stations⟩

end BeeKEMVariants.Dynamic.D1LocalReady
