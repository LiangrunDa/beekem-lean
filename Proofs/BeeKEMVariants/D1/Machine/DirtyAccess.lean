module

public import Proofs.BeeKEMVariants.D1.Machine.DirtyActual

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Dirty

open D1Pool (Changes Delta row layout)
open HotRoster (Key)
open Std.DTreeMap.Internal

variable {M n a b c : ℕ}

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1Pool (Table Linked Memory Holds)

variable {p : Table M} {f : RosterTree.Generation (Key M)}
    {g : Variants.C1.History (Fin M)} {s : View} {peak : ℕ} {m : Memory M}
    {t : T M} {d : Changes M}

abbrev Frame (M : ℕ) := Key M × D1Pool.Links M

def observe : T M → Option (Frame M)
  | .leaf => none
  | .inner n k _ l r => some (k,(row n k l r).2)

def load (p : Table M) (m : Memory M) : Option (Fin M) → Option (Frame M)
  | none => none
  | some x =>
    match D1Pool.locate p x with
    | none => none
    | some i =>
      match p.node i with
      | .hole _ => none
      | .live _ tau => some (HotRoster.key tau x,m i)

inductive Loads (p : Table M) (m : Memory M) :
    Option (Fin M) → Option (Frame M) → ℕ → Prop where
  | empty : Loads p m none none 0
  | found {x i tau}
      (addr : D1Pool.Runs (D1Pool.locateCode x) p p (some i) 2 0)
      (valid : i < p.h.cap) (node : p.node i = .live x tau) :
      Loads p m (some x) (some (HotRoster.key tau x,m i)) 4

theorem Loads.eq {r : Option (Fin M)} {o : Option (Frame M)} {cost : ℕ}
    (read : Loads p m r o cost) : load p m r = o ∧ cost ≤ 4 := by
  cases read with
  | empty => exact ⟨rfl,Nat.zero_le _⟩
  | @found x i tau addr _ node =>
    have h := (D1Pool.locate_cost p x).correct.2.1.symm.trans addr.correct.2.1
    simp [load,h,node]

theorem old_keys {src : T M} (borrow : RosterTree.Old src t) :
    RosterTree.keys t ⊆ RosterTree.keys src := by
  induction borrow with
  | root => exact List.Subset.refl _
  | left _ prev =>
    intro x hx
    exact prev (by rw [RosterTree.keys_node]; exact List.mem_append_left _ hx)
  | right _ prev =>
    intro x hx
    apply prev
    rw [RosterTree.keys_node]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)

theorem clean_load (before : Linked p f g s peak) (data : Holds p m f.root)
    (clean : Mark f.root t .skip n) :
    ∃ visits, Loads p m (D1Pool.root t) (observe t) visits := by
  cases t with
  | leaf => exact ⟨0,.empty⟩
  | inner n k v l r =>
    cases clean with
    | reuse borrowed =>
      have present : row n k l r ∈ layout f.root := by
        apply D1Pool.old_subset borrowed
        rw [layout]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      have key : k ∈ HotRoster.rows g s := by
        rw [← before.tree.listed]
        apply old_keys borrowed
        rw [RosterTree.keys_node]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      obtain ⟨i,tau,addr,bound,node,binding,links⟩ := before.slot data present
      have same : HotRoster.key tau (HotRoster.user k) = k := by
        have ht : HotRoster.binding g s (HotRoster.user k) = some (HotRoster.stamp k) := by
          rw [HotRoster.binding_at,HotRoster.key_user]
          exact key
        rw [Option.some.inj (binding.symm.trans ht),HotRoster.key_user]
      have q := Loads.found (m := m) addr bound node
      rw [links] at q
      change Loads p m (some (HotRoster.user k))
        (some (HotRoster.key tau (HotRoster.user k),(row n k l r).2)) 4 at q
      rw [same] at q
      exact ⟨4,q⟩

def inspect (p : Table M) (m : Memory M) (t : T M) (d : Changes M) :
    Option (Frame M) × ℕ :=
  match d with
  | .skip => (load p m (D1Pool.root t),5)
  | .node _ e _ =>
    match t with
    | .leaf => (none,2)
    | .inner _ k _ _ _ => (some (k,e.2),2)

theorem inspect_eq (before : Linked p f g s peak) (data : Holds p m f.root)
    (valid : Mark f.root t d n) :
    (inspect p m t d).1 = observe t ∧ (inspect p m t d).2 ≤ 5 := by
  cases d with
  | skip =>
    obtain ⟨_,loaded⟩ := clean_load before data valid
    exact ⟨loaded.eq.1,le_rfl⟩
  | node =>
    cases valid with
    | node => exact ⟨rfl,show 2 ≤ 5 by decide⟩

theorem children (before : Linked p f g s peak) (data : Holds p m f.root)
    {k : Key M} {l r : T M} (valid : Mark f.root (.inner a k () l r) d n) :
    (inspect p m l (left d)).1 = observe l ∧ (inspect p m r (right d)).1 = observe r := by
  obtain ⟨_,_,hl,hr,_⟩ := valid.split
  exact ⟨(inspect_eq before data hl).1,(inspect_eq before data hr).1⟩

end BeeKEMVariants.Dynamic.D1Dirty
