module

public import Proofs.BeeKEMVariants.D1.Transport.NameSchedule

@[expose] public section

namespace BeeKEMVariants.Dynamic.HistoryPull
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {V : Type}

structure Graph (V : Type) where
  refs : V → List V
  wf : WellFounded (fun x y ↦ x ∈ refs y)

def Edge (G : Graph V) (x y : V) := x ∈ G.refs y

abbrev Under (G : Graph V) := Relation.ReflTransGen (Edge G)

structure Vertex (G : Graph V) where
  key : V

instance (G : Graph V) : WellFoundedRelation (Vertex G) where
  rel a b := a.key ∈ G.refs b.key
  wf := InvImage.wf Vertex.key G.wf

structure Cursor (V : Type) where
  done : V → Bool
  visits : Nat
  entered : List V
  closed : List V

variable [DecidableEq V]

def marked (done : V → Bool) (v : V) := Function.update done v true

def skip (z : Cursor V) : Cursor V := {z with visits := z.visits+1}
def enter (z : Cursor V) (v : V) : Cursor V :=
  {z with visits := z.visits+1, entered := v::z.entered}
def close (z : Cursor V) (v : V) : Cursor V :=
  {z with done := marked z.done v, closed := v::z.closed}

def visit (G : Graph V) (v : Vertex G) (z : Cursor V) : Cursor V :=
  if z.done v.key then skip z
  else
    let ready := (G.refs v.key).attach.foldl
      (fun st y ↦ visit G ⟨y.val⟩ st) (enter z v.key)
    close ready v.key
termination_by v
decreasing_by exact y.property

def children (G : Graph V) (xs : List V) (z : Cursor V) :=
  xs.foldl (fun st y ↦ visit G ⟨y⟩ st) z

theorem visit_eq (G : Graph V) (v : Vertex G) (z : Cursor V) :
    visit G v z = if z.done v.key then skip z
      else close (children G (G.refs v.key) (enter z v.key)) v.key := by
  rw [visit]
  simp [children]

variable {G : Graph V} {xs ys : List V} {u v : V} {s t w : V → Bool}

inductive Adds (G : Graph V) : (V → Bool) → List V → (V → Bool) → Prop where
  | nil (s : V → Bool) : Adds G s [] s
  | cons {s t : V → Bool} {v : V} {xs : List V}
      (fresh : s v = false) (ready : ∀ u ∈ G.refs v, s u = true)
      (rest : Adds G (marked s v) xs t) : Adds G s (v::xs) t

theorem Adds.append (a : Adds G s xs t) (b : Adds G t ys w) :
    Adds G s (xs ++ ys) w := by
  induction a with
  | nil => exact b
  | cons h r _ ih => exact .cons h r (ih b)

theorem marked_iff (s : V → Bool) (v u : V) : marked s v u = true ↔ s u = true ∨ u = v := by
  by_cases eq : u = v
  · simp [marked,eq]
  simp [marked,eq]

theorem Adds.done (a : Adds G s xs t) (u : V) : t u = true ↔ s u = true ∨ u ∈ xs := by
  induction a with
  | nil => simp
  | cons _ _ _ ih => rw [ih,marked_iff,List.mem_cons,or_assoc]

theorem Adds.old (a : Adds G s xs t) (h : s u = true) : t u = true :=
  (a.done _).mpr (.inl h)

theorem Adds.fresh (a : Adds G s xs t) (h : u ∈ xs) : s u = false := by
  induction a with
  | nil => contradiction
  | @cons s t v xs hit ready rest ih =>
    rcases List.mem_cons.mp h with rfl | later
    · exact hit
    by_contra! ne
    have eq : s u = true := Bool.eq_true_of_not_eq_false ne
    exact Bool.noConfusion ((ih later).symm.trans ((marked_iff ..).mpr (.inl eq)))

theorem Adds.nodup (a : Adds G s xs t) : xs.Nodup := by
  induction a with
  | nil => exact .nil
  | @cons s t v xs hit ready rest ih =>
    refine List.nodup_cons.mpr ⟨fun late ↦ ?_,ih⟩
    have ne := rest.fresh late
    simp [marked] at ne

def edges (G : Graph V) (xs : List V) := (xs.map fun v ↦ (G.refs v).length).sum

omit [DecidableEq V] in
theorem edges_append (G : Graph V) (xs ys : List V) :
    edges G (xs ++ ys) = edges G xs + edges G ys := by
  simp [edges]

end BeeKEMVariants.Dynamic.HistoryPull
