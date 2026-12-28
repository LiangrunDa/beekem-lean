module

public import Proofs.BeeKEMVariants.D1.Controller.Causal

@[expose] public section

namespace BeeKEMVariants.Dynamic.Controller
open Replay
variable {B : ℕ} {P S W A : Type} (π : Primitive P S W) (L : Program B P S W A)
  {d e : Lane B P S W} {b q j : Fin B} {n : ℕ}

/-- Neither the stored public component nor the actual packet changes. -/
structure Mask (b : Fin B) (d e : Lane B P S W) : Prop where
  rest : ∀ i, i ≠ b → d i = e i
  pk : (d b).1.pair.1 = (e b).1.pair.1
  session : L.role b = .session → (d b).1.word = (e b).1.word
  same : PacketEqual π L d e b

structure Invisible (b : Fin B) (d e : Lane B P S W) : Prop extends Mask π L b d e where
  known : L.role b = .member → (d b).1.pair.2 = (e b).1.pair.2

variable {π L}

theorem Mask.pk_eq (p : Mask π L b d e) (i : Fin B) :
    (d i).1.pair.1 = (e i).1.pair.1 := by
  by_cases h : i = b
  · exact h.symm ▸ p.pk
  rw [p.rest _ h]

theorem Mask.packet (p : Mask π L b d e) (i : Fin B) : PacketEqual π L d e i := by
  by_cases h : i = b
  · exact h.symm ▸ p.same
  exact emit_eq π L _ (p.rest _ h) (fun a _ ↦ p.pk_eq a)

theorem Mask.read (p : Mask π L b d e)
    (safe : b ∈ (prefixAt π L d n).exposed → L.role b = .member →
      (d b).1.pair.2 = (e b).1.pair.2) :
    prefixAt π L d n = prefixAt π L e n := by
  apply prefix_probe π L (fun i _ ↦ p.packet i)
  · intro i _ session
    by_cases h : i = b
    · subst i
      exact p.session session
    rw [p.rest _ h]
  intro i hi k _
  unfold available
  split
  · rename_i access
    by_cases h : i = b
    · subst i
      rw [safe hi access.2]
    rw [p.rest _ h]
  rfl

theorem Invisible.full (p : Invisible π L b d e) (n : ℕ) :
    prefixAt π L d n = prefixAt π L e n := p.read fun _ ↦ p.known

theorem Mask.rev (p : Mask π L b d e) : Mask π L b e d := by
  have eq : prefixAt π L e b.val = prefixAt π L d b.val :=
    prior π L fun i hi ↦ (p.rest i (Fin.ne_of_val_ne (ne_of_lt hi))).symm
  refine ⟨fun i hi ↦ (p.rest i hi).symm,p.pk.symm,fun h ↦ (p.session h).symm,?_⟩
  unfold PacketEqual
  rw [eq]
  exact (show _ = _ from p.same).symm

theorem start_packet (π : Primitive P S W) (L : Program B P S W A)
    (lt : b < j) (s : Rule) (x : Coins B (Material P S W)) (f : A) :
    emit π (L.role b) (L.edge b f) b (start d j s x) =
      emit π (L.role b) (L.edge b f) b d := by
  apply emit_eq π L _ (keep j d s x lt)
  intro a ha
  rw [keep j d s x (ha.trans lt)]

theorem Mask.later (p : Mask π L b d e) (lt : b < j)
    (s : Rule) (x : Coins B (Material P S W)) :
    Mask π L b (start d j s x) (start e j s x) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ne
    simp [start,p.rest a ne]
  · rw [keep j d s x lt,keep j e s x lt]
    exact p.pk
  · rw [keep j d s x lt,keep j e s x lt]
    exact p.session
  have eq : prefixAt π L (start d j s x) b.val = prefixAt π L d b.val :=
    prior π L fun i hi ↦ keep _ _ _ _ ((show i < b from hi).trans lt)
  unfold PacketEqual
  rw [eq]
  dsimp only
  rw [start_packet π L lt,start_packet π L lt]
  exact p.same

theorem Invisible.later (p : Invisible π L b d e) (lt : b < j)
    (s : Rule) (x : Coins B (Material P S W)) :
    Invisible π L b (start d j s x) (start e j s x) := by
  refine ⟨p.toMask.later lt s x,?_⟩
  rw [keep j d s x lt,keep j e s x lt]
  exact p.known

variable (π L)

def hidden : Change B (Material P S W) where
  rel := Mask π L
  rev := fun p ↦ p.rev
  later := fun p ↦ p.later

def visible : SameView (tree π L) where
  atSlot := Invisible π L
  stable := fun p ↦ p.later
  refs := fun p _ b ↦ tree_agree π L (fun n _ ↦ p.full n) (le_refl b.val) b le_rfl _

end BeeKEMVariants.Dynamic.Controller
