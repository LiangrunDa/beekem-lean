module

public import Proofs.BeeKEMVariants.D1.History.ResidentChains

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Resident

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

structure Rooted (g : History U) (p : Population U w r) (u : Fin w ↪ ℕ) (K : Fin r → View) :
    Prop where
  resident : Resident g p.root
  chain : Monotone K
  all : ∀ i, K i ⊆ g.inbox p.root
  exact : ∀ j ∈ g.seen, j ∈ g.inbox p.root ∨ ∃ k, u k = j

theorem build_root (p : Population U w r) :
    ∃ g u, Route p.root (History.empty p.root) g (1+4*w+6*r) (1+6*w+12*r) ∧ Prepared p g u ∧
      ∃ Ks : Fin r → View, Rooted g p u Ks ∧
        ∀ i, Couple g p.root (p.a i) (p.b i) (Ks i) ∧ Stock g (Ks i) u := by
  obtain ⟨c,start,main,fresh⟩ := boot p.root
  have first := started main (by rw [start.rank,History.empty_rank])
  obtain ⟨g,u,kept,all,rows,line,_,archive,stay⟩ :=
    retained_old first main p.former p.unique (fun j ↦ fresh _ (p.xa j))
  have stock : Stock g (g.inbox p.root) u := ⟨fun j ↦ (archive j).known,
    fun j ↦ ⟨_,(archive j).event⟩,fun j ↦ (archive j).skip,fun j ↦ (archive j).past⟩
  obtain ⟨h,resident,cover,groups,last,ext,⟨Ks,stations,mono⟩,_⟩ :=
    retained_pairs kept line stock p.a p.b p.sep
      (fun i ↦ (stay _ (p.aa i) (p.ax i)).fresh (fresh _ (p.aa i)))
      (fun i ↦ (stay _ (p.ba i) (p.bx i)).fresh (fresh _ (p.ba i)))
  refine ⟨h,u,(start.trans rows).trans groups,
    ⟨last,fun j ↦ (archive j).pure ext,fun i ↦ ⟨Ks i,(stations i).1,(stations i).2.1⟩⟩,
    Ks,⟨resident,mono,fun i ↦ (stations i).2.2.2,?_⟩,
    fun i ↦ ⟨(stations i).1,(stations i).2.1⟩⟩
  intro j hj
  rcases Finset.mem_union.mp (cover hj) with hit | hit
  · exact .inl hit
  rcases all j hit with sent | early | old
  · exact .inl (ext.sub sent)
  · have r : c.rank = 2 := by rw [start.rank,History.empty_rank]
    have one : j = 1 := by
      have := c.before early
      have := c.positive _ early
      omega
    rw [one]
    have mine := h.mine _ resident.start
    rw [resident.joined,Event.author] at mine
    exact .inl mine
  exact .inr old

abbrev Certified (d : Schedule p) := Rooted (execute p d.initial).hist p d.old d.common

def common (d : Schedule p) := (execute p d.initial).hist.inbox p.root

theorem exists_schedule (p : Population U w r) : ∃ d : Schedule p, Certified d := by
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
  obtain ⟨g,u,setupPath,prepared,K,base,rooms⟩ := build_root p
  obtain ⟨qs,allowed,size,stay,eq⟩ := setupPath.real start owner hist
  let rest := create :: qs
  have reached : (execute p rest).hist = g := eq
  have fixed : (execute p rest).owner = some p.root := stay
  have built : Prepared p (execute p rest).hist u := reached.symm ▸ prepared
  obtain ⟨book,named⟩ := names fixed (u := u) (fun j ↦ (built.old j).known)
  have actual : ∀ i, Couple (execute p rest).hist p.root (p.a i) (p.b i) (K i) ∧
      Stock (execute p rest).hist (K i) u := reached.symm ▸ rooms
  have cert : Rooted (execute p rest).hist p u K := reached.symm ▸ base
  refine ⟨⟨rest,u,book,K,.cons (by rw [yes]; nofun) allowed,fixed,built,named,
    fun i ↦ ⟨(actual i).1,(actual i).2,(built.cold i).1,(built.cold i).2⟩,?_,?_⟩,cert⟩
  · change (create :: qs).length = _
    rw [List.length_cons,size]
    omega
  rw [reached,setupPath.rank,History.empty_rank]
  omega

end BeeKEMVariants.Dynamic.D1Resident
