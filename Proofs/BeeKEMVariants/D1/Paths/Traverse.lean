module

public import Proofs.BeeKEMVariants.D1.Paths.ResetActual
public import Proofs.BeeKEMVariants.D1.History.CorrectDelivery

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage D1Path

variable {α : Type} {M Q n v z : ℕ} {t : Layout α} {s : Open.Slice}
  {C : Local}

structure Source (α : Type) where
  parent : α → Bool → Option Open.Box
  last : Unit → Option Open.Box

structure Work where
  word : Word
  parentReads : ℕ
  topReads : ℕ
  shares : ℕ
  replacements : ℕ

def Work.bump (w : Work) : Work :=
  ⟨w.word,w.parentReads+1,w.topReads,w.shares+1,w.replacements+1⟩

def Work.done (m : Word) : Work := ⟨m,0,1,1,1⟩

def walk (C : Local) (z : ℕ) (src : Source α) :
    ℕ → Word → List (Node α) → Option Work
  | v,sk,[] =>
    if v = 1 then
      (src.last ()).map fun box ↦ Work.done (Open.openBox C z sk box)
    else none
  | _,_,.leaf _ :: _ => none
  | v,sk,.fork p _ _ :: rest =>
    if 2 ≤ v then do
      let box ← src.parent p (Open.side v)
      let w ← walk C z src (v/2) (Open.openBox C z sk box) rest
      return w.bump
    else none

structure Run extends Work where
  down : ℕ
  keyReads : ℕ

def Run.value (r : Run) := (r.word,r.shares)

def descend (C : Local) (z : ℕ) (src : Source α) (keys : α → Option Word) (root : Node α)
    (v : ℕ) : Option Run :=
  let c := seek root v
  match c.here with
  | .fork .. => none
  | .leaf j => do
    let sk ← keys j
    let w ← walk C z src v sk c.stack
    return ⟨w,c.down,1⟩

def run (C : Local) (z : ℕ) (src : Source (Symbol Q M)) (keys : ℕ → Option Word)
    (f : D1Reset.Header Q M) : Option Run :=
  f.mark.bind fun v ↦ descend C z src (fun a ↦ a.elim keys (fun _ ↦ none)) f.out.root v

def Sized (w : Work) (v : ℕ) : Prop :=
  w.parentReads = Nat.log 2 v ∧ w.topReads = 1 ∧ w.shares = Nat.log 2 v + 1 ∧
    w.replacements = w.shares

structure Aligned (src : Source α) (t : Layout α) (n : ℕ) (s : Open.Slice) : Prop where
  wired : Wired n t
  parent : ∀ i ∈ parents n, ∀ b, src.parent (label (t i)) b = some ((s.node i).boxes b)
  last : src.last () = some s.top

variable {src : Source α}

theorem walk_eq (C : Local) (z : ℕ) (aligned : Aligned src t n s)
    (lo : 0 < v) (hi : v < 2*n) (sk : Word) :
    ∃ w, walk C z src v sk (ancestors t v) = some w ∧
      (w.word,w.shares) = Open.receive C z s v sk ∧ Sized w v := by
  induction v using Nat.strong_induction_on generalizing sk with
  | ind v ih =>
    rw [ancestors,Open.receive,Open.route]
    by_cases split : 2 ≤ v
    · rw [dite_eq_left split,dite_eq_left split]
      have hp : v/2 ∈ parents n := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
      obtain ⟨p,eq⟩ := aligned.wired _ hp
      have box := aligned.parent _ hp (Open.side v)
      rw [eq,label] at box
      obtain ⟨w,got,value,a,b,c,e⟩ := ih (v/2) (by omega) (by omega) (by omega)
        (Open.openBox C z sk ((s.node (v/2)).boxes (Open.side v)))
      refine ⟨w.bump,?_,?_,?_⟩
      · rw [eq,walk,ite_eq_left split,box]
        simp [got]
      · rw [Open.receive] at value
        rw [Open.follow,← value]
        rfl
      rw [Sized,Nat.log_of_one_lt_of_le (by decide : 1 < 2) split]
      exact ⟨congrArg (·+1) a,b,congrArg (·+1) c,congrArg (·+1) e⟩
    have one : v = 1 := by omega
    rw [dite_eq_right split,dite_eq_right split,one,walk,ite_eq_left rfl,aligned.last]
    exact ⟨_,rfl,rfl,by simp [Sized,Work.done]⟩

end BeeKEMVariants.Dynamic.D1Traverse
