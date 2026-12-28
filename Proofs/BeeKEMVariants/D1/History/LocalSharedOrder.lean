module

public import Proofs.BeeKEMVariants.D1.History.LocalReadyExchange

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalShared

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

theorem pair_bound (main : Main g o) (fa : Fresh g a) (fb : Fresh g b) (ab : a ≠ b) :
    ∃ h K, Route o g h 6 12 ∧ Main h o ∧ Pure g (g.inbox o) h (h.inbox o) ∧
      Pure g (g.inbox o) h K ∧ K ⊆ h.inbox o ∧ Couple h o a b K ∧
      ∀ z, z ≠ o → z ≠ a → z ≠ b → Still g h z := by
  have oa : o ≠ a := fun eq ↦ fa.absent main.sub (main.inside _ (by simp [eq]))
  have ob : o ≠ b := fun eq ↦ fb.absent main.sub (main.inside _ (by simp [eq]))
  obtain ⟨t,H,left⟩ := enroll o main rfl (Finset.mem_singleton_self o) fa (by simp)
  have unused := (left.still b (Ne.symm ob) (Ne.symm ab)).fresh fb
  have size : ({a,o} : Finset U).card ≤ 2 :=
    (Finset.card_insert_le ..).trans (by simp)
  obtain ⟨f,K,right⟩ := enroll o left.front left.newcomer
    (Finset.mem_insert_self ..) unused size
  have same : f.inbox o = H := (right.still o oa ob).box.trans left.sponsor
  obtain ⟨l,get,box,front,rest⟩ := right.follow o (by simp) same
  have atO : Front l (l.inbox o) {b,a,o} := by rw [box]; exact front
  obtain ⟨p,cut1,ext1,next,still1,more1⟩ := drop atO (by simp) (by simp) ob
  have small : Front p (p.inbox o) {a,o} := by
    simpa [Ne.symm ob,ob,Ne.symm ab,ab] using next
  obtain ⟨h,cut2,ext2,final,still2,more2⟩ := drop small (by simp) (by simp) oa
  have reach := left.mono.trans right.mono
  have extra := (get.trans cut1).trans cut2
  have finalView := reach.trans (Pure.same extra.later K)
  have move : Pure f K l (l.inbox o) := by rw [box]; exact .same get.later K
  have old : Couple f o a b K := ⟨right.sponsor,right.newcomer,right.front.toScene,ab⟩
  refine ⟨h,K,(left.run.trans right.run).trans extra,?_,
    reach.trans ((move.trans ext1).trans ext2),finalView, (move.trans (ext1.trans ext2)).sub,?_,?_⟩
  · simpa [Main,Ne.symm oa,oa] using final
  · apply old.later extra.later
    · rw [still2 _ (Ne.symm oa),still1 _ (Ne.symm oa),(rest _ (Ne.symm oa)).box]
    rw [still2 _ (Ne.symm ob),still1 _ (Ne.symm ob),(rest _ (Ne.symm ob)).box]
  intro z zo za zb
  exact ((((left.still z zo za).trans (right.still z za zb)).trans
    (rest z zo)).trans (more1 z zo zb)).trans (more2 z zo za)

theorem chain (main : Main g o) (stock : Stock g (g.inbox o) u)
    (a b : Fin r → U) (sep : Separate a b)
    (newA : ∀ i, Fresh g (a i)) (newB : ∀ i, Fresh g (b i)) :
    ∃ h, Route o g h (6*r) (12*r) ∧ Main h o ∧ Pure g (g.inbox o) h (h.inbox o) ∧
      (∃ Ks : Fin r → View,
        (∀ i, Couple h o (a i) (b i) (Ks i) ∧ Stock h (Ks i) u ∧
          g.inbox o ⊆ Ks i ∧ Ks i ⊆ h.inbox o) ∧ Monotone Ks) ∧
      ∀ z, z ≠ o → (∀ i, z ≠ a i) → (∀ i, z ≠ b i) → Still g h z := by
  induction r generalizing g with
  | zero =>
    exact ⟨g,.nil _,main,.same (.refl _) _,⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun {i} ↦ Fin.elim0 i⟩,
      fun z _ _ _ ↦ .refl _ z⟩
  | succ r ih =>
    have miss {x : U} (fresh : Fresh g x) : x ≠ o :=
      fun eq ↦ fresh.absent main.sub (main.inside _ (Finset.mem_singleton.mpr eq))
    obtain ⟨t,K,one,first,next,freeze,sub,old,rest⟩ :=
      pair_bound main (newA 0) (newB 0) (sep.disjoint 0 0)
    have readyA (j : Fin r) : Fresh t (a j.succ) := by
      apply (rest _ (miss (newA j.succ))
        (fun eq ↦ Fin.succ_ne_zero j (sep.left eq)) (sep.disjoint _ _)).fresh
      exact newA _
    have readyB (j : Fin r) : Fresh t (b j.succ) := by
      apply (rest _ (miss (newB j.succ)) (Ne.symm (sep.disjoint _ _))
        (fun eq ↦ Fin.succ_ne_zero j (sep.right eq))).fresh
      exact newB _
    obtain ⟨h,tail,last,more,⟨Ks,others,mono⟩,untouched⟩ :=
      ih first (stock.pure next) _ _ sep.tail readyA readyB
    refine ⟨h,?_,last,next.trans more,?_,?_⟩
    · rw [Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ 6,Nat.add_comm _ 12]
      exact one.trans tail
    · refine ⟨Fin.cons K Ks,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero =>
          refine ⟨old.later more.le ?_ ?_,(stock.pure freeze).later more.le,
            freeze.sub,sub.trans more.sub⟩
          · exact (untouched _ (miss (newA 0))
              (fun j eq ↦ Fin.succ_ne_zero j (sep.left eq.symm)) (fun _ ↦ sep.disjoint _ _)).box
          exact (untouched _ (miss (newB 0)) (fun _ ↦ Ne.symm (sep.disjoint _ _))
            (fun j eq ↦ Fin.succ_ne_zero j (sep.right eq.symm))).box
        | succ i =>
          obtain ⟨paired,prepared,lo,hi⟩ := others i
          exact ⟨paired,prepared,next.sub.trans lo,hi⟩
      intro i j ij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact le_rfl
        | succ j => exact sub.trans (others j).2.2.1
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (not_le_of_gt (Fin.succ_pos i) ij).elim
        | succ j => exact mono (Fin.succ_le_succ_iff.mp ij)
    intro z zo za zb
    exact (rest z zo (za 0) (zb 0)).trans
      (untouched z zo (fun j ↦ za j.succ) (fun j ↦ zb j.succ))

theorem staged (p : Population U w r) :
    ∃ g u, Route p.root (History.empty p.root) g (1+4*w+6*r) (1+6*w+12*r) ∧ Prepared p g u ∧
      ∃ Ks : Fin r → View, Monotone Ks ∧
        ∀ i, Couple g p.root (p.a i) (p.b i) (Ks i) ∧ Stock g (Ks i) u := by
  obtain ⟨c,start,main,fresh⟩ := boot p.root
  obtain ⟨g,u,rows,line,_,archive,stay⟩ :=
    old_rows main p.former p.unique (fun j ↦ fresh _ (p.xa j))
  have stock : Stock g (g.inbox p.root) u := ⟨fun j ↦ (archive j).known,
    fun j ↦ ⟨_,(archive j).event⟩,fun j ↦ (archive j).skip,fun j ↦ (archive j).past⟩
  obtain ⟨h,groups,last,ext,⟨Ks,stations,mono⟩,_⟩ :=
    chain line stock p.a p.b p.sep
      (fun i ↦ (stay _ (p.aa i) (p.ax i)).fresh (fresh _ (p.aa i)))
      (fun i ↦ (stay _ (p.ba i) (p.bx i)).fresh (fresh _ (p.ba i)))
  exact ⟨h,u,(start.trans rows).trans groups,
    ⟨last,fun j ↦ (archive j).pure ext,fun i ↦ ⟨Ks i,(stations i).1,(stations i).2.1⟩⟩,
    Ks,mono,fun i ↦ ⟨(stations i).1,(stations i).2.1⟩⟩

theorem ordered (p : Population U w r) : ∃ d : Schedule p, Monotone d.common := by
  let first := Ledger.init p.root
  let create := Request.create p.root []
  let start := Ledger.step first create
  have yes : Ledger.plan first create = .create p.root := by
    simp [first,create,Ledger.init,Ledger.plan,Policy.create]
  have owner : start.owner = some p.root := by
    change Ledger.nextOwner first (Ledger.plan first create) = _
    rw [yes]; rfl
  have hist : start.hist = History.empty p.root := by
    change Ledger.nextHist first (Ledger.plan first create) = _
    rw [yes]; rfl
  obtain ⟨g,u,setupPath,prepared,K,mono,rooms⟩ := staged p
  obtain ⟨qs,allowed,size,stay,eq⟩ := setupPath.real start owner hist
  let rest := create :: qs
  have reached : (execute p rest).hist = g := eq
  have fixed : (execute p rest).owner = some p.root := stay
  have built : Prepared p (execute p rest).hist u := reached.symm ▸ prepared
  obtain ⟨book,named⟩ := names fixed (u := u) (fun j ↦ (built.old j).known)
  have actual : ∀ i, Couple (execute p rest).hist p.root (p.a i) (p.b i) (K i) ∧
      Stock (execute p rest).hist (K i) u := reached.symm ▸ rooms
  refine ⟨⟨rest,u,book,K,.cons (by rw [yes]; nofun) allowed,fixed,built,named,
    fun i ↦ ⟨(actual i).1,(actual i).2,(built.cold i).1,(built.cold i).2⟩,?_,?_⟩,mono⟩
  · change (create :: qs).length = _
    rw [List.length_cons,size]
    omega
  rw [reached,setupPath.rank,History.empty_rank]
  omega

end BeeKEMVariants.Dynamic.D1LocalShared
