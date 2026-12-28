module

public import Proofs.BeeKEMVariants.D1.History.LocalReadySelect

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalReady

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open BeeKEMVariants.Dynamic.TransportReview

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {X Y : Finset (Fin w)} {qs : List (Request U)}

theorem ReadOnly.count (only : ReadOnly s qs) (own : s.owner = some o) (z : U) :
    (Ledger.run s qs).count z = s.count z := by
  have le := Ledger.run_progress s qs
  have written : (Ledger.run s qs).hist.authored z = s.hist.authored z := by
    rw [History.authored,History.authored,History.authoredOf,History.authoredOf,only.same]
    exact Finset.filter_congr fun i mem ↦ by rw [le.hist.event _ mem]
  rw [Ledger.State.count,Ledger.State.count,le.owner own,own]
  simp only [Option.elim,History.count_eq,History.length_sent,written]

structure Poised (g : History U) (K : View) (R : Finset U) (u : Fin w ↪ ℕ)
    (a b : U) (X Y : Finset (Fin w)) : Prop where
  base : LiveSet g K R
  old : Stock g K u
  sender : a ∈ R
  receiver : b ∈ R
  diff : a ≠ b
  left : g.inbox a = K ∪ X.map u
  right : g.inbox b = K ∪ Y.map u

omit [DecidableEq U] in
theorem Poised.later (pre : Poised g K R u a b X Y) (le : g.Extends h)
    (ta : h.inbox a = g.inbox a) (tb : h.inbox b = g.inbox b) :
    Poised h K R u a b X Y :=
  ⟨pre.base.later le,pre.old.later le,pre.sender,pre.receiver,pre.diff,
    ta.trans pre.left,tb.trans pre.right⟩

def choices (addr : Fin w → U × ℕ) (a b : U) (X Y : Finset (Fin w)) :=
  chooseOld addr a X ++ chooseOld addr b Y

omit [DecidableEq U] in
theorem choices_length (addr : Fin w → U × ℕ) (a b : U) (X Y : Finset (Fin w)) :
    (choices addr a b X Y).length = X.card + Y.card := by
  simp only [choices,List.length_append,chooseOld_length]

theorem choices_run (idx : Indexed s u addr) (base : LiveSet s.hist K R)
    (stock : Stock s.hist K u) (ha : a ∈ R) (hb : b ∈ R) (ne : a ≠ b)
    (left : s.hist.inbox a = K) (right : s.hist.inbox b = K) (X Y : Finset (Fin w)) :
    let qs := choices addr a b X Y
    let g := (Ledger.run s qs).hist
    ReadOnly s qs ∧ Poised g K R u a b X Y ∧
      ∀ z, z ≠ a → z ≠ b → g.inbox z = s.hist.inbox z := by
  have one := chosen idx base stock ha left X
  have le := Ledger.run_progress s (chooseOld addr a X)
  have two := chosen (idx.later le) (base.later le.hist) (stock.later le.hist) hb
    ((one.other b (Ne.symm ne)).trans right) Y
  refine ⟨one.toReadOnly.append two.toReadOnly,?_,?_⟩
  · dsimp only [choices]
    rw [Ledger.run_append]
    have ext := le.hist.trans (Ledger.run_extends _ (chooseOld addr b Y))
    exact ⟨base.later ext,stock.later ext,ha,hb,ne,(two.other a ne).trans one.box,two.box⟩
  intro z za zb
  dsimp only [choices]
  rw [Ledger.run_append,two.other z zb,one.other z za]

variable {p : Population U w r}

def Cold (g : History U) (u : Fin w ↪ ℕ) (z : U) : Prop :=
  ∀ j, ¬In g (g.dag.atEvent (u j)) z

omit [DecidableEq U] in
theorem Cold.later (no : Cold g u z) (stock : Stock g K u) (le : g.Extends h) :
    Cold h u z := fun j old ↦ no j ((le.active_event (stock.known j)).mp old)

theorem Prepared.cold (prep : Prepared p g u) (i : Fin r) :
    Cold g u (p.a i) ∧ Cold g u (p.b i) := by
  constructor
  · intro j old
    have name := (prep.old j).pair.only _ old
    simp [p.ax i j,p.aa i] at name
  intro j old
  have name := (prep.old j).pair.only _ old
  simp [p.bx i j,p.ba i] at name

theorem cold_paid (no : Cold g u b) (box : g.inbox b = K ∪ Y.map u)
    (past : g.dag.past i = K ∪ X.map u) :
    Policy.paid g.dag g.event (g.inbox b) b i = true := by
  rw [Policy.paid,decide_eq_true_eq,past,box]
  intro j mem live
  rcases Finset.mem_union.mp mem with shared | own
  · exact Finset.mem_union_left _ shared
  obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp own
  exact (no k (Policy.active_iff.mp live)).elim

end BeeKEMVariants.Dynamic.D1LocalReady
