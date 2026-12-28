module

public import Proofs.BeeKEMVariants.D1.History.LocalReadyPrefix

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalReady

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open BeeKEMVariants.Dynamic.TransportReview

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {X Y : Finset (Fin w)} {qs : List (Request U)}

def Indexed (s : Ledger.State U) (u : Fin w ↪ ℕ) (addr : Fin w → U × ℕ) : Prop :=
  ∀ j, s.index (addr j).1 (addr j).2 = some (u j)

theorem names (own : s.owner = some o) (known : ∀ j, u j ∈ s.hist.seen) :
    ∃ addr, Indexed s u addr := by
  choose k found using fun j ↦ lookup own (known j)
  exact ⟨fun j ↦ ((s.hist.event (u j)).author,k j),found⟩

theorem Indexed.later (valid : Indexed s u addr) (le : Ledger.Progress s t) :
    Indexed t u addr := fun j ↦ le.index (valid j)

structure ReadOnly (s : Ledger.State U) (qs : List (Request U)) : Prop where
  accepted : Accepted s qs
  same : (Ledger.run s qs).hist.seen = s.hist.seen

theorem ReadOnly.append {more : List (Request U)} (one : ReadOnly s qs)
    (two : ReadOnly (Ledger.run s qs) more) : ReadOnly s (qs ++ more) := by
  refine ⟨one.accepted.append two.accepted,?_⟩
  rw [Ledger.run_append,two.same,one.same]

theorem ReadOnly.rank (only : ReadOnly s qs) : (Ledger.run s qs).hist.rank = s.hist.rank := by
  rw [History.rank,only.same]; rfl

theorem ReadOnly.small (only : ReadOnly s qs) (old : Small s.hist) :
    Small (Ledger.run s qs).hist := by
  have ext := Ledger.run_extends s qs
  intro L sub cl
  rw [only.same] at sub
  have prev : s.hist.dag.Closed L := by
    intro i hi
    rw [← ext.past _ (sub hi)]
    exact cl _ hi
  have eq : Roster.members (Ledger.run s qs).hist L = Roster.members s.hist L := by
    ext x
    rw [Roster.mem_members,Roster.mem_members,ext.active sub]
  rw [eq]
  exact old L sub prev

def fetch (addr : Fin w → U × ℕ) (x : U) (order : List (Fin w)) :=
  order.map fun j ↦ Request.deliver (addr j).1 (addr j).2 x

def chooseOld (addr : Fin w → U × ℕ) (x : U) (X : Finset (Fin w)) :=
  fetch addr x (X.sort (· ≤ ·))

omit [DecidableEq U] in
theorem chooseOld_length (addr : Fin w → U × ℕ) (x : U) (X : Finset (Fin w)) :
    (chooseOld addr x X).length = X.card := by simp [chooseOld,fetch]

structure Got (s : Ledger.State U) (qs : List (Request U)) (x : U) (K : View)
    (u : Fin w ↪ ℕ) (X : Finset (Fin w)) : Prop extends ReadOnly s qs where
  box : (Ledger.run s qs).hist.inbox x = K ∪ X.map u
  other : ∀ y, y ≠ x → (Ledger.run s qs).hist.inbox y = s.hist.inbox y

theorem next_choice (valid : Indexed s u addr) (base : LiveSet s.hist K R)
    (stock : Stock s.hist K u) (inside : x ∈ R)
    (box : s.hist.inbox x = K ∪ X.map u)
    {j : Fin w} (miss : j ∉ X) :
    let q := Request.deliver (addr j).1 (addr j).2 x
    Ledger.plan s q = .receive x (u j) ∧
    s.hist.dag.past (u j) ⊆ s.hist.inbox x ∧
    (Ledger.step s q).hist.inbox x = K ∪ (insert j X).map u := by
  have full : s.hist.dag.past (u j) ⊆ s.hist.inbox x := by
    rw [box]
    exact (stock.full j).trans Finset.subset_union_left
  have fresh : u j ∉ s.hist.inbox x := box.symm ▸ stock.not_chosen miss
  have eq : K ∪ (insert j X).map u = insert (u j) (s.hist.inbox x) := by
    rw [box,Finset.map_insert,Finset.union_insert]
  have after : In s.hist (insert (u j) (s.hist.inbox x)) x :=
    eq ▸ (base.select stock _).inside x inside
  have hit := accept (valid j) (ready_of_full (stock.known j) fresh full after)
  refine ⟨hit,full,?_⟩
  rw [(Ledger.receive_origin hit).2.2.2.2.1,receive_full (stock.known j) full,eq]

theorem ordered_choices (valid : Indexed s u addr) (base : LiveSet s.hist K R)
    (stock : Stock s.hist K u) (inside : x ∈ R) (box : s.hist.inbox x = K)
    {order : List (Fin w)} (once : order.Nodup) :
    Got s (fetch addr x order) x K u order.toFinset := by
  induction order using List.reverseRecOn with
  | nil =>
    refine ⟨⟨.nil _,rfl⟩,?_,fun _ _ ↦ rfl⟩
    simp [fetch,Ledger.run,box]
  | append_singleton ys j ih =>
    have split := List.nodup_append.mp once
    have earlier := ih split.1
    have miss : j ∉ ys.toFinset :=
      fun h ↦ split.2.2 _ (List.mem_toFinset.mp h) _ (List.mem_singleton_self _) rfl
    let t := Ledger.run s (fetch addr x ys)
    let q := Request.deliver (addr j).1 (addr j).2 x
    have le : Ledger.Progress s t := Ledger.run_progress _ _
    obtain ⟨hit,_,now⟩ := next_choice (valid.later le) (base.later le.hist)
      (stock.later le.hist) inside earlier.box miss
    have eq : (Ledger.step t q).hist = t.hist.receive x (u j) :=
      (Ledger.receive_origin hit).2.2.2.2.1
    have add : ReadOnly t [q] :=
      ⟨.cons (by rw [show Ledger.plan t q = _ from hit]; nofun) (.nil _),
        (congrArg History.seen eq).trans (History.receive_seen ..)⟩
    rw [show fetch addr x (ys ++ [j]) = fetch addr x ys ++ [q] from List.map_append]
    refine ⟨earlier.toReadOnly.append add,?_,?_⟩
    · rw [Ledger.run_append,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,
        Finset.union_insert,Finset.union_empty]
      exact now
    intro y ne
    rw [Ledger.run_append]
    change (Ledger.step t q).hist.inbox y = _
    rw [eq,History.receive_other _ _ _ ne]
    exact earlier.other _ ne

theorem chosen (valid : Indexed s u addr) (base : LiveSet s.hist K R)
    (stock : Stock s.hist K u) (inside : x ∈ R) (box : s.hist.inbox x = K)
    (X : Finset (Fin w)) : Got s (chooseOld addr x X) x K u X := by
  have result := ordered_choices valid base stock inside box (Finset.sort_nodup X (· ≤ ·))
  rw [Finset.sort_toFinset] at result
  exact result

end BeeKEMVariants.Dynamic.D1LocalReady
