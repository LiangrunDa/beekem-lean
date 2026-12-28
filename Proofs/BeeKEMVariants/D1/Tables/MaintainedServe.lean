module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedRegister

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {Q : Nat} {P S W A : Type} (tr : Stage.Trace Q M P S W A)
    {φ : Slots M} {tape : Fin Q → Input M} {w : Network M} {msg : Input M}
    {n : Nat} {q : Fin Q}

variable {r : Request (Fin M)} {u a : Fin M} {j : Nat}

open Head.LocalName HistoryPull.Named
open D1Wire.Meta (token archiveHeaders papers pool)

def save (files : Files (Fin M) Unit) : Option (PacketAt M) → Files (Fin M) Unit
  | none => files
  | some p => post files p

def directory (n : Nat) :=
  ((List.finRange Q).take n).foldl (fun files b ↦ save files (upload tr b)) (fun _ ↦ none)

theorem directory_step (b : Fin Q) :
    directory tr (b.val+1) = save (directory tr b.val) (upload tr b) := by
  simp only [directory,Home.segment,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem archive_step (b : Fin Q) :
    pool tr (b.val+1) = fun p ↦ pool tr b.val p ∨ upload tr b = some p := by
  funext p
  rw [eq_iff_iff,archive_iff tr _ b.isLt,archive_iff tr _ b.isLt.le]
  constructor
  · rintro ⟨u,lt,post⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with prior | same
    · exact .inl ⟨u,prior,post⟩
    exact .inr (Fin.ext same ▸ post)
  rintro (⟨u,lt,post⟩ | post)
  · exact ⟨u,Nat.lt_succ_of_lt lt,post⟩
  exact ⟨b,Nat.lt_succ_self _,post⟩

theorem directory_ok (n : Nat) (le : n ≤ Q) : Published (pool tr n) (directory tr n) := by
  induction n with
  | zero =>
    have nil : pool tr 0 = fun _ ↦ False := by
      funext p
      rw [eq_iff_iff,archive_iff tr _ le]
      simp
    rw [nil]
    exact HistoryPull.Named.empty
  | succ n ih =>
    let b : Fin Q := ⟨n,le⟩
    rw [show n+1 = b.val+1 from rfl,archive_step,directory_step]
    have now := ih b.isLt.le
    cases hit : upload tr b with
    | none =>
      simp only [reduceCtorEq,or_false,save]
      exact now
    | some p =>
      simp only [Option.some.injEq,save]
      have eq : (fun u ↦ pool tr b.val u ∨ p = u) = (fun u ↦ pool tr b.val u ∨ u = p) := by
        funext u
        rw [eq_comm (a := p)]
      rw [eq]
      exact now.add p

def remote (b : Fin Q) : Link tr b :=
  ⟨⟨fun _ ↦ .absent,directory tr b.val⟩,directory_ok tr _ b.isLt.le,by intro _ _ hit; contradiction⟩

def names (M : Nat) : Resolve M := fun _ v ↦ Nat.pair v.1.val v.2

def untouched (x : Fin M) : Metadata M := fun _ ↦ ⟨.update x,0,0,0⟩

def stream := traffic tr (untouched tr.anchor) (names M) (remote tr)

def online (n : Nat) := localAt tr (handles tr (names M)) (stream tr) n

theorem stream_ok (n : Nat) : Fits tr (handles tr (names M)) (stream tr) n :=
  traffic_fits tr _ _ _ _

theorem online_ok (n : Nat) (le : n ≤ Q) :
    Exact tr (online tr n) (handles tr (names M)) n :=
  running tr _ _ _ n le

end BeeKEMVariants.Dynamic.Maintained
