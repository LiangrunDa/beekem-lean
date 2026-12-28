module

public import Proofs.BeeKEMVariants.D1.Protocol.Ledger
public import Proofs.BeeKEMVariants.D1.Protocol.Threshold

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Permit

open Security

variable {U : Type} [DecidableEq U] {g h : History U} {s t : View}
    {i j : Nat} {a x y creator : U} {e : Event U} {st : Ledger.State U}
    {r : Request U}

structure Count where
  joins : Nat
  drops : Nat
  deriving DecidableEq

abbrev Stamp := Nat × Nat × Nat

def stamp (author target : Count) : Stamp := (target.joins, target.drops, author.drops)

def count (v : Nat → Event U) (s : View) (x : U) : Count :=
  ⟨(s.filter fun j ↦ Policy.joined x (v j)).card,
   (s.filter fun j ↦ Policy.removed x (v j)).card⟩

def saved (v : Nat → Event U) (s : View) (a x : U) :=
  stamp (count v s a) (count v s x)

theorem count_stable (ext : g.Extends h) (sub : s ⊆ g.seen) (x : U) :
    count h.event s x = count g.event s x := by
  unfold count
  congr 2 <;> exact Finset.filter_congr fun i hi ↦ by rw [ext.event i (sub hi)]

theorem saved_stable (ext : g.Extends h) (sub : s ⊆ g.seen) (a x : U) :
    saved h.event s a x = saved g.event s a x := by
  rw [saved, count_stable ext sub, count_stable ext sub]
  rfl

private theorem exact_filter {p : Nat → Bool} (sub : s ⊆ t) :
    (t.filter fun j ↦ p j).card = (s.filter fun j ↦ p j).card ↔
      ∀ j ∈ t, p j = true → j ∈ s := by
  have small : (s.filter fun j ↦ p j) ⊆ (t.filter fun j ↦ p j) :=
    Finset.filter_subset_filter _ sub
  constructor
  · intro eq j hj hit
    have same := Finset.eq_of_subset_of_card_le small eq.le
    exact (Finset.mem_filter.mp (same.symm ▸ (Finset.mem_filter.mpr ⟨hj,hit⟩ :
      j ∈ t.filter fun k ↦ p k))).1
  intro all
  exact congrArg Finset.card (Finset.Subset.antisymm (fun j hj ↦ by
    obtain ⟨mem,yes⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨all j mem yes, yes⟩) small)

theorem fresh_iff (sub : g.dag.past i ⊆ t) :
    Policy.fresh g.dag g.event t x i = true ↔
      saved g.event t (g.event i).author x =
        saved g.event (g.dag.past i) (g.event i).author x := by
  simp only [Policy.fresh, decide_eq_true_eq, saved, stamp, count, Prod.mk.injEq,
    exact_filter sub]
  constructor
  · exact fun h ↦ ⟨fun j hj m ↦ h j hj (.inl m), fun j hj m ↦ h j hj (.inr (.inl m)),
      fun j hj m ↦ h j hj (.inr (.inr m))⟩
  rintro ⟨h₁,h₂,h₃⟩ j hj (m | m | m)
  · exact h₁ j hj m
  · exact h₂ j hj m
  exact h₃ j hj m

@[ext] structure Tally (U : Type) where
  size : Nat
  get : U → Count

def totals (v : Nat → Event U) (s : View) : Tally U :=
  ⟨Threshold.size v s, count v s⟩

def zero (U : Type) : Tally U := ⟨0,fun _ ↦ ⟨0,0⟩⟩

def push (t : Tally U) : Event U → Tally U
  | .join x => ⟨t.size+1, Function.update t.get x ⟨(t.get x).joins+1,(t.get x).drops⟩⟩
  | .remove _ x => ⟨t.size+1, Function.update t.get x ⟨(t.get x).joins,(t.get x).drops+1⟩⟩
  | .update _ => {t with size := t.size+1}
  | .grant _ _ => t

theorem totals_empty (v : Nat → Event U) : totals v ∅ = zero U := by
  simp [totals, zero, Threshold.size, structuralView]
  rfl

theorem totals_stable (ext : g.Extends h) (sub : s ⊆ g.seen) :
    totals h.event s = totals g.event s := by
  rw [totals, totals, Threshold.size, ext.structure_eq sub, funext (count_stable ext sub)]

private theorem filter_insert (p : Nat → Bool) (hi : i ∉ s) :
    ((insert i s).filter fun j ↦ p j).card =
      (s.filter fun j ↦ p j).card + if p i then 1 else 0 := by
  rw [Finset.filter_insert]
  split
  · exact Finset.card_insert_of_notMem (fun h ↦ hi (Finset.mem_filter.mp h).1)
  exact (Nat.add_zero _).symm

theorem push_totals (v : Nat → Event U) (hi : i ∉ s) :
    push (totals v s) (v i) = totals v (insert i s) := by
  apply Tally.ext
  · have real := filter_insert (fun j ↦ (v j).structural) hi
    simp only [totals, Threshold.size, structuralView, real]
    cases ev : v i <;> rfl
  funext x
  have joins := filter_insert (fun j ↦ Policy.joined x (v j)) hi
  have drops := filter_insert (fun j ↦ Policy.removed x (v j)) hi
  simp only [totals, count, joins, drops]
  cases ev : v i with
  | join y | remove _ y =>
    by_cases eq : x = y
    · subst y
      simp [push, count, Policy.joined, Policy.removed]
    simp [push, count, Policy.joined, Policy.removed, eq]
  | _ => simp [push, count, Policy.joined, Policy.removed]

theorem push_grant (v : Nat → Event U) (hi : i ∉ s) (ev : v i = .grant a x) :
    totals v (insert i s) = totals v s := by
  rw [← push_totals v hi, ev, push]

theorem replay (v : Nat → Event U) (xs : List Nat) (uniq : xs.Nodup)
    (new : ∀ i ∈ xs, i ∉ s) :
    (xs.map v).foldl push (totals v s) = totals v (s ∪ xs.toFinset) := by
  induction xs generalizing s with
  | nil => simp
  | cons j xs ih =>
    obtain ⟨out, nodup⟩ := List.nodup_cons.mp uniq
    rw [List.map_cons, List.foldl_cons, push_totals v (new j (List.mem_cons_self ..)),
      ih nodup]
    · simp
    intro y hy hi
    rcases Finset.mem_insert.mp hi with eq | mem
    · exact out (eq ▸ hy)
    exact new y (List.mem_cons_of_mem j hy) mem

structure Packet (U : Type) where
  event : Event U
  width : Nat
  label : Stamp

def issue (c : Tally U) (e : Event U) : Packet U :=
  ⟨e,c.size,match e with
  | .grant a x => stamp (c.get a) (c.get x)
  | _ => (0,0,0)⟩

def packet (g : History U) (i : Nat) := issue (totals g.event (g.dag.past i)) (g.event i)

theorem packet_stable (ext : g.Extends h) (known : i ∈ g.seen) :
    packet h i = packet g i := by
  rw [packet, ext.past i known, ext.event i known, totals_stable ext (g.closed i known)]
  rfl

theorem issue_eq (g : History U) (e : Event U) :
    issue (totals g.event (g.inbox e.author)) e = packet (g.publish e) g.rank := by
  rw [packet, History.publish_past, History.publish_event,
    totals_stable (g.publish_extends e) (g.sub _)]

end Proofs.BeeKEM.Variants.C1.Permit
