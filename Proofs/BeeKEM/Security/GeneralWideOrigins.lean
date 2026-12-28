module

public import Proofs.BeeKEM.Security.GeneralLiveIsolation
public import Proofs.BeeKEM.Security.GeneralSeriesRegister
public import Proofs.BeeKEM.Security.WideDraw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Origin

open IdealSecret SingleChallenge

variable {P : Suite} {n m q h i j c : Nat}
  {y : Sample (User m) P}
  {u x b : User m} {τ : Tape P}
  {r s : Option Nat}
  {A : Game.Player (User m) (Controller.Reply n (Reply (User m) P))}

def personal (q : Nat) (hh : 0 < h) (x : User m) : Option Nat → Address m q h
  | none => init x
  | some i => focus (Repeated.slot q i) ⟨0, hh⟩

def place (q : Nat) (hh : 0 < h) (N : Network (User m) P) :
    Security.Slot (User m) → Option (Address m q h)
  | .person x idx => some (personal q hh x (Archive.entry N idx))
  | .layer i d =>
    let l := (N.materialize (N.dag.past i)).depth - d
    if hl : l < h then some (focus (Repeated.slot q i) ⟨l, hl⟩) else none
  | .spare i d =>
    if hl : d-1 < h then some (spare (Repeated.slot q i) ⟨d-1, hl⟩) else none

def Reserved (hh : 0 < h) (y : Sample (User m) P) (c : Nat) (dst : Address m q h) : Prop :=
  ∃ a, Ancestor y.net y.ops y.seen a (.layer c 0) ∧ place q hh y.net a = some dst

def Bounded (q : Nat) (y : Sample (User m) P) : Prop :=
  ∀ i ∈ y.seen, 0 < i ∧ i ≤ q+1

theorem bounded {Ω : Type} (D : Data (User m) Ω P n)
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (queries : Game.QueryBound A (q+1)) :
    Bounded q (D.controller.final A k w ω) :=
  fun i hi ↦ ⟨(D.numbered.present _ _ hi).1, D.numbered.operation_le queries k ω w i hi⟩

theorem Bounded.same (bound : Bounded q y) (hi : i ∈ y.seen) (hj : j ∈ y.seen)
    (eq : Repeated.slot q i = Repeated.slot q j) : i = j := by
  obtain ⟨pi, bi⟩ := bound i hi
  obtain ⟨pj, bj⟩ := bound j hj
  have val := congrArg Fin.val eq
  rw [Repeated.slot_val bi, Repeated.slot_val bj] at val
  omega

theorem Bounded.before (bound : Bounded q y) (hi : i ∈ y.seen) (hj : j ∈ y.seen)
    (lt : i < j) : Repeated.slot q i < Repeated.slot q j := by
  obtain ⟨pi, bi⟩ := bound i hi
  obtain ⟨pj, bj⟩ := bound j hj
  rw [Fin.lt_def, Repeated.slot_val bi, Repeated.slot_val bj]
  omega

theorem Bounded.injective (hh : 0 < h) (bound : Bounded q y)
    (hr : Archive.Used y x r) (hs : Archive.Used y b s)
    (eq : personal q hh x r = personal q hh b s) : x = b ∧ r = s := by
  cases r with
  | none =>
    cases s with
    | none => exact ⟨Sum.inl.inj eq, rfl⟩
    | some => contradiction
  | some i =>
    cases s with
    | none => contradiction
    | some j =>
      have same := (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj eq))).1
      obtain rfl := bound.same hr.1 hs.1 same
      have hx := hr.2
      have hb := hs.2
      cases msg : y.net.msg i <;> simp [msg, Message.Rotates] at hx hb
      exact ⟨hx.trans hb.symm, rfl⟩

theorem personal_value (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (seed : Draw P m q h) (x : User m) (r : Option Nat) :
    Archive.value (generate m q h hh K e) seed x r = table seed (personal q hh x r) := by
  cases r with
  | none => rfl
  | some => simp [Archive.value, generate, tape, personal, hh]

theorem used_of_issued {idx : Nat} (hi : idx ∈ y.net.issued y.seen x) :
    Archive.Used y x (Archive.entry y.net idx) := by
  cases idx with
  | zero => trivial
  | succ i =>
    obtain ⟨mem, src⟩ := issued_succ_iff.mp hi
    cases eq : y.net.msg i <;>
      simp [eq, Message.Adds, Message.Rotates, Archive.entry, Network.isUpdate,
        Archive.Used, mem] at src ⊢
    exact src

theorem reserved_personal (hh : 0 < h) (bound : Bounded q y)
    (hi : c ∈ y.seen) (up : y.ops c = .update u τ) (used : Archive.Used y x r) :
    Reserved hh y c (personal q hh x r) ↔ Archive.AncestorEntry y c x r := by
  constructor
  · rintro ⟨src, path, eq⟩
    obtain ⟨p, issued, _⟩ := path.to_root y.closed y.honest hi up
    cases src with
    | person b idx =>
      have same := bound.injective hh (used_of_issued issued.1) used (Option.some.inj eq)
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨idx, rfl, path⟩
    | spare i d =>
      rw [place] at eq
      split at eq <;> cases r <;> simp [personal, init, spare, focus] at eq
    | layer i d =>
      obtain ⟨_, _, _, lt, _⟩ := issued.2.issuer y.honest issued.1
      simp only [place] at eq
      split at eq
      · cases r with
        | none => simp [personal, init, focus] at eq
        | some j =>
          have both := Sum.inr.inj (Sum.inr.inj (Option.some.inj eq))
          have zero := congrArg Fin.val (Prod.mk.inj both).2
          exact ((Nat.sub_pos_of_lt lt).ne' zero).elim
      · contradiction
  · rintro ⟨idx, rfl, path⟩
    exact ⟨_, path, rfl⟩

end Proofs.BeeKEM.Security.Live.Wide.Origin
