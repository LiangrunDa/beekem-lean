module

public import Proofs.BeeKEMVariants.D1.Retry.Visible

/-! The deterministic slot format. A slot has only one role, even when it
is unused in the current run. No terminal test needs the private inverse
of an externally supplied public key. -/

@[expose] public section

namespace BeeKEMVariants.Dynamic.Controller
open Replay

inductive Role where
  | member
  | parent
  | session
  deriving DecidableEq

variable {B : ℕ} {P S W : Type}

/-- One ordinary recipient pair, two independent temporary pairs, one
session word, two independent replacement boxes. Override is absent on
every honest tape. -/
structure Material (P S W : Type) where
  pair : P × S
  temp : Bool → P × S
  word : W
  mask : Bool → W
  overrideBox : Bool → Option (P × W)

structure Primitive (P S W : Type) where
  encode : S → W
  pad : P → S → W
  xor : W → W → W

structure Packet (P W : Type) where
  recipient : Option P
  boxes : Bool → Option (P × W)

abbrev Lane (B : ℕ) (P S W : Type) := Env B (Material P S W)

def pointer (K : Fin B → Role) (b : Fin B) (r : Bool) (choice : Option (Fin B)) :
    Child B :=
  if K b = .member ∨ (K b = .session ∧ r) then .skip else
    match choice with
    | none => .skip
    | some a =>
      if a < b then
        match K a with
        | .member => .leaf a
        | .parent => .fork a
        | .session => .skip
      else .skip

theorem pointer_leaf {K : Fin B → Role} {b q : Fin B} {r : Bool} {c : Option (Fin B)}
    (h : pointer K b r c = .leaf q) : K q = .member ∧ q < b ∧ K b ≠ .member := by
  unfold pointer at h
  split at h
  · contradiction
  rename_i ok
  cases c with
  | none => contradiction
  | some a =>
    dsimp only at h
    split at h
    · cases f : K a <;> simp [f] at h
      subst q
      exact ⟨f,by assumption,fun bad ↦ ok (.inl bad)⟩
    contradiction

theorem pointer_fork {K : Fin B → Role} {b q : Fin B} {r : Bool} {c : Option (Fin B)}
    (h : pointer K b r c = .fork q) : K q = .parent ∧ q < b ∧ K b ≠ .member := by
  unfold pointer at h
  split at h
  · contradiction
  rename_i ok
  cases c with
  | none => contradiction
  | some a =>
    dsimp only at h
    split at h
    · cases f : K a <;> simp [f] at h
      subst q
      exact ⟨f,by assumption,fun bad ↦ ok (.inl bad)⟩
    contradiction

variable (π : Primitive P S W)

def message (k : Role) (v : Material P S W) :=
  if k = .session then v.word else π.encode v.pair.2

def cipher (k : Role) (r : Bool) (p : P) (v : Material P S W) (s : Rule) : P × W :=
  match v.overrideBox r with
  | some t => t
  | none => ((v.temp r).1, if low r < s then v.mask r else
      π.xor (message π k v) (π.pad p (v.temp r).2))

def packet (k : Role) (edge : Bool → Child B)
    (pub : Fin B → P) (v : Material P S W) (s : Rule) : Packet P W where
  recipient := if k = .session then none else some v.pair.1
  boxes r := match edge r with
    | .skip => none
    | .leaf a | .fork a => some (cipher π k r (pub a) v s)

def emit (k : Role) (edge : Bool → Child B) (b : Fin B) (d : Lane B P S W) :=
  packet π k edge (fun a ↦ (d a).1.pair.1) (d b).1 (d b).2

variable {k : Role} {edge : Bool → Child B} {u v : Material P S W}
    {pub pub' : Fin B → P} {s t : Rule} {r : Bool}

theorem packet_eq (same : u.pair.1 = v.pair.1)
    (boxes : ∀ i a, edge i = .leaf a ∨ edge i = .fork a →
       cipher π k i (pub a) u s = cipher π k i (pub' a) v t) :
    packet π k edge pub u s = packet π k edge pub' v t := by
  unfold packet
  rw [same]
  congr 1
  funext i
  cases h : edge i with
  | skip => rfl
  | leaf a => exact congrArg some (boxes i a (.inl h))
  | fork a => exact congrArg some (boxes i a (.inr h))

theorem cipher_other {i : Bool} (ne : i ≠ r) (p : P) :
    cipher π k i p v (low r) = cipher π k i p v (high r) := by
  cases i <;> cases r <;> first | contradiction | simp [cipher,low,high]

theorem packet_skip (h : edge r = .skip) :
    packet π k edge pub v (low r) = packet π k edge pub v (high r) := by
  apply packet_eq π rfl
  rintro i a ref
  have ne : i ≠ r := by
    rintro rfl
    simp [h] at ref
  exact cipher_other π ne _

def changeKey (v : Material P S W) (key : S) : Material P S W :=
  { v with pair := (v.pair.1,key) }

theorem packet_full (key : S) :
    packet π k edge pub v 2 = packet π k edge pub (changeKey v key) 2 := by
  refine packet_eq π ?_ ?_
  · rfl
  intro i a _
  cases i <;> simp [cipher,changeKey,low]

def replaceBox (v : Material P S W) (r : Bool) (t : P × W) : Material P S W :=
  { v with overrideBox := Function.update v.overrideBox r (some t) }

theorem packet_patch (h : s = low r ∨ s = high r)
    {z : P × W} (actual : ∀ a, edge r = .leaf a ∨ edge r = .fork a →
      cipher π k r (pub a) v s = z) :
    packet π k edge pub v s =
      packet π k edge pub (replaceBox v r z) (low r) := by
  refine packet_eq π ?_ ?_
  · rfl
  intro i a valid
  by_cases same : i = r
  · subst i
    rw [actual a valid]
    simp [cipher,replaceBox]
  rcases h with h | h
  · subst s
    simp [cipher,replaceBox,message,same]
  rw [h,← cipher_other π same]
  simp [cipher,replaceBox,message,same]

theorem cipher_low (reg : v.overrideBox r = none) (p : P) :
    cipher π k r p v (low r) =
      ((v.temp r).1, π.xor (message π k v) (π.pad p (v.temp r).2)) := by
  simp [cipher,reg]

theorem cipher_high (reg : v.overrideBox r = none) (p : P) :
    cipher π k r p v (high r) = ((v.temp r).1, v.mask r) := by
  have h : low r < high r := by cases r <;> decide
  simp [cipher,reg,h]

end BeeKEMVariants.Dynamic.Controller
