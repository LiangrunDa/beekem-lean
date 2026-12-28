module

public import Proofs.BeeKEMVariants.D1.Machine.PoolRoster
public import Proofs.BeeKEMVariants.D1.Index.TreeBatch

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Pool

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster
open RosterTree (keys)

variable {M n peak i j : ℕ} {g : Variants.C1.History (Fin M)} {s : View}
    {f : RosterTree.Generation (Key M)} {p : Table M} {x y : Fin M}

structure Links (M : ℕ) where
  size : ℕ
  left : Option (Fin M)
  right : Option (Fin M)

abbrev Memory (M : ℕ) := ℕ → Links M
abbrev Row (M : ℕ) := Fin M × Links M

def root : RosterTree.Tree (Key M) → Option (Fin M)
  | .leaf => none
  | .inner _ k _ _ _ => some (user k)

def row (n : ℕ) (k : Key M) (l r : RosterTree.Tree (Key M)) : Row M :=
  (user k,⟨n,root l,root r⟩)

def layout : RosterTree.Tree (Key M) → List (Row M)
  | .leaf => []
  | .inner n k _ l r => layout l ++ row n k l r :: layout r

theorem layout_keys (t : RosterTree.Tree (Key M)) :
    (layout t).map Prod.fst = (keys t).map user := by
  induction t with
  | leaf => rfl
  | inner n k u l r hl hr =>
    simp only [layout,RosterTree.keys_node,List.map_append,List.map_cons,hl,hr]
    rfl

theorem Linked.unique (link : Linked p f g s peak) :
    ((layout f.root).map Prod.fst).Nodup := by
  rw [layout_keys,link.tree.listed]
  have nd := entries_unique g s
  rw [entries,List.map_map] at nd
  exact nd

theorem Linked.present (link : Linked p f g s peak) {e : Row M} (mem : e ∈ layout f.root) :
    ∃ i, locate p e.1 = some i := by
  have m : e.1 ∈ (layout f.root).map Prod.fst := List.mem_map.mpr ⟨_,mem,rfl⟩
  rw [layout_keys,link.tree.listed] at m
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp m
  have b : binding g s e.1 = some (stamp k) := by
    rw [binding_at,← eq,key_user]
    exact hk
  cases h : locate p e.1 with
  | none =>
    have nil := (link.past.exact.1.locate_none e.1).mp h
    rw [link.same,b] at nil
    contradiction
  | some i => exact ⟨_,rfl⟩

def peek (p : Table M) (m : Memory M) (x : Fin M) : Option (Links M) :=
  (locate p x).map m

def set (p : Table M) (m : Memory M) (e : Row M) : Memory M :=
  match locate p e.1 with
  | none => m
  | some i => Function.update m i e.2

def patch (p : Table M) (m : Memory M) : List (Row M) → Memory M
  | [] => m
  | e :: xs => patch p (set p m e) xs

def Holds (p : Table M) (m : Memory M) (t : RosterTree.Tree (Key M)) :=
  ∀ e ∈ layout t, peek p m e.1 = some e.2

variable {m : Memory M} {xs : List (Row M)} {e : Row M}

theorem set_eq (hit : locate p e.1 = some i) (m : Memory M) :
    peek p (set p m e) e.1 = some e.2 := by
  simp [peek,set,hit]

theorem set_ne (ok : Valid p n) (ne : y ≠ e.1) (m : Memory M) :
    peek p (set p m e) y = peek p m y := by
  unfold peek set
  cases hx : locate p e.1 with
  | none => rfl
  | some i =>
    cases hy : locate p y with
    | none => rfl
    | some j =>
      have nj : j ≠ i := by
        rintro rfl
        exact ne (ok.unique hy hx)
      simp [nj]

inductive Writes (p : Table M) :
    List (Row M) → Memory M → Memory M → ℕ → ℕ → Prop where
  | nil {m : Memory M} : Writes p [] m m 0 0
  | cons {e : Row M} {xs : List (Row M)} {m m' : Memory M} {i r w : ℕ}
      (addr : Runs (locateCode e.1) p p (some i) 2 0)
      (inside : i < p.h.cap)
      (rest : Writes p xs (Function.update m i e.2) m' r w) :
      Writes p (e::xs) m m' (2+r) (w+1)

theorem Linked.patch_cost (link : Linked p f g s peak)
    (rows : xs ⊆ layout f.root) (m : Memory M) :
    Writes p xs m (patch p m xs) (2*xs.length) xs.length := by
  induction xs generalizing m with
  | nil => exact .nil
  | cons e xs ih =>
    obtain ⟨i,hit⟩ := link.present (rows (List.mem_cons_self ..))
    have addr := locate_cost p e.1
    rw [hit] at addr
    rw [patch,set,hit,List.length_cons,show 2*(xs.length+1) = 2+2*xs.length by omega]
    have ok := link.past.exact.1
    exact .cons addr ((ok.live _ _ hit).1.trans_le ok.capacity)
      (ih (fun _ h ↦ rows (List.mem_cons_of_mem _ h)) _)

theorem Linked.patch_correct (link : Linked p f g s peak)
    (sub : xs ⊆ layout f.root)
    (covered : ∀ e ∈ layout f.root, e ∈ xs ∨ peek p m e.1 = some e.2) :
    Holds p (patch p m xs) f.root := by
  induction xs generalizing m with
  | nil => exact fun e mem ↦ (covered e mem).resolve_left (by simp)
  | cons z xs ih =>
    have mz := sub (List.mem_cons_self ..)
    obtain ⟨i,hit⟩ := link.present mz
    rw [patch]
    apply ih (fun _ h ↦ sub (List.mem_cons_of_mem z h))
    intro e mem
    by_cases same : e.1 = z.1
    · have ident := List.inj_on_of_nodup_map link.unique mem mz same
      subst e
      exact Or.inr (set_eq hit m)
    rw [set_ne link.past.exact.1 same]
    exact (covered e mem).imp_left fun h ↦
      (List.mem_cons.mp h).resolve_left (fun he ↦ same (congrArg Prod.fst he))

theorem Linked.slot (link : Linked p f g s peak)
    (data : Holds p m f.root) (mem : e ∈ layout f.root) :
    ∃ i t, Runs (locateCode e.1) p p (some i) 2 0 ∧ i < p.h.cap ∧
      p.node i = .live e.1 t ∧ binding g s e.1 = some t ∧ m i = e.2 := by
  obtain ⟨i,hit⟩ := link.present mem
  have ok := link.past.exact.1
  obtain ⟨lt,t,node⟩ := ok.live _ _ hit
  refine ⟨i,t,?_,lt.trans_le ok.capacity,node,?_,?_⟩
  · rw [← hit]
    exact locate_cost p e.1
  · rw [← link.same,read,hit]
    simp [node,Cell.value]
  · have valid := data e mem
    simpa [peek,hit] using valid

theorem revise_keeps {e : Edit M} (ok : Valid p n) (safe : Edit.Compatible (read p) e)
    (old : locate p x = some i) (now : locate (revise p e) x = some j) : i = j := by
  cases e with
  | keep => exact Option.some.inj (old.symm.trans now)
  | drop k =>
    rw [revise,erase] at now
    cases hit : locate p (user k) with
    | none =>
      rw [hit] at now
      exact Option.some.inj (old.symm.trans now)
    | some u =>
      rw [hit] at now
      by_cases same : x = user k
      · subst x
        simp [release_none] at now
      rw [release_away _ _ same] at now
      exact Option.some.inj (old.symm.trans now)
  | add k =>
    have ne : x ≠ user k := by
      intro same
      subst x
      rw [(ok.locate_none _).mpr safe] at old
      contradiction
    rw [revise,add,putAt_away _ _ _ ne] at now
    exact Option.some.inj (old.symm.trans now)

end BeeKEMVariants.Dynamic.D1Pool
