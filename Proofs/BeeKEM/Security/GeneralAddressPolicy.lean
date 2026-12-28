module

public import Proofs.BeeKEM.Security.GeneralFinalRound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

namespace Archive

variable {U : Type} {k c i r : Nat} {x : U} {qs : List (Query U)} {g : DAG}

def InitialGone (qs : List (Query U)) (k c : Nat) (x : U) : Prop :=
  ∀ s, Query.compromise x s ∈ qs → ∃ r,
    (∀ a j l, j ∈ s → l ∈ s → Query.add a x j ∈ qs → Query.update x l ∈ qs → r < l → j < l) ∧
    ((r ≤ c ∧ c ∈ s) ∨ k ≤ ((Security.rotations qs s x).filter (r < ·)).card)

def RotationGone (g : DAG) (qs : List (Query U)) (k c i : Nat) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → i ∈ s → Query.update x i ∈ qs →
    (i ≤ c ∧ c ∈ s) ∨ LastRotation g qs c x i ∨
      k ≤ ((Security.rotations qs s x).filter (i < ·)).card

theorem InitialGone.absent (never : ∀ s, Query.compromise x s ∉ qs) : InitialGone qs k c x :=
  fun s leak ↦ (never s leak).elim

theorem InitialGone.zero (qs : List (Query U)) (c : Nat) (x : U) : InitialGone qs 0 c x :=
  fun s _ ↦ ⟨s.sup id, fun _ _ _ hi _ _ _ lt ↦ (Finset.le_sup (f := id) hi).trans_lt lt, .inr (Nat.zero_le _)⟩

theorem InitialGone.received (order : ∀ a j, Query.add a x j ∈ qs → j ≤ c)
    (received : ∀ s, Query.compromise x s ∈ qs → c ∈ s) : InitialGone qs k c x :=
  fun s leak ↦ ⟨c, fun a i _ _ _ add _ lt ↦ (order a i add).trans_lt lt, .inl ⟨le_rfl, received s leak⟩⟩

theorem Window.initial (h : Window qs k c) (x : U) : InitialGone qs k c x := by
  intro s leak
  obtain ⟨r, _, adds, enough⟩ := h x s leak
  exact ⟨r, adds, enough.imp_left (fun a ↦ ⟨a.1.le, a.2⟩)⟩

theorem RotationGone.target (g : DAG) (qs : List (Query U)) (k c : Nat) :
    RotationGone g qs k c c :=
  fun _ _ _ _ _ ↦ .inr (.inl (LastRotation.self ..))

theorem RotationGone.last (h : ∀ x, Query.update x i ∈ qs → LastRotation g qs c x i) :
    RotationGone g qs k c i :=
  fun x _ _ _ rot ↦ .inr (.inl (h x rot))

theorem OutsideOrLast.gone (h : OutsideOrLast g qs k r c) (late : r < i) (le : i ≤ c) :
    RotationGone g qs k c i := by
  intro x s leak hi rot
  by_cases seen : c ∈ s
  · exact .inl ⟨le, seen⟩
  · exact .inr (h x s leak seen _ hi rot late le)

end Archive

namespace Wide.Origin

variable {m q h k r c : Nat} {i : Slot q} {l : Fin h} {dst : Address m q h}
  {qs : List (Query (User m))} {g : DAG}

def Gone (g : DAG) (qs : List (Query (User m))) (k c : Nat) : Address m q h → Prop
  | .inl x => Archive.InitialGone qs k c x
  | .inr (.inl _) => True
  | .inr (.inr (i,l)) => 0 < l.val ∨ Archive.RotationGone g qs k c (i.val+1)

theorem Gone.target (g : DAG) (qs : List (Query (User m))) (k : Nat)
    (i : Slot q) (l : Fin h) : Gone g qs k (i.val+1) (focus i l) :=
  .inr (Archive.RotationGone.target g qs k (i.val+1))

theorem Gone.upper (g : DAG) (qs : List (Query (User m))) (k c : Nat)
    (i : Slot q) (pos : 0 < l.val) : Gone g qs k c (focus i l) :=
  .inl pos

theorem Gone.of_segment (h : Archive.OutsideOrLast g qs k r c) (mem : InSegment r c dst) :
    Gone g qs k c dst := by
  rcases dst with x | ⟨j,d⟩ | ⟨j,d⟩
  · contradiction
  · trivial
  · exact .inr (h.gone (Nat.lt_succ_of_le mem.1) mem.2)

end Wide.Origin

end Proofs.BeeKEM.Security.Live
