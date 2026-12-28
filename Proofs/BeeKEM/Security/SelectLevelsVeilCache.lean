module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veil

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

abbrev Cache (U : Type) [DecidableEq U] (P : Suite) := Option (Public.Group U P)

def blank (g : Cache U P) (x : U) : Snapshot U P where
  seen := g.elim ∅ fun t ↦ t.inbox x
  count := g.elim 0 fun t ↦ t.count x
  publicTree := g.bind fun t ↦
    if t.net.issued (t.inbox x) x = ∅ then none else some (t.tree x)
  messages := g.elim [] fun t ↦ t.history x
  held := []

theorem blank_eq (D : Data U Ω P n) (s : Live.State U Ω P) (k : Nat) (x : U) :
    blank s.project x = {D.snapshot s k x with held := []} := by
  rcases s with ⟨_,_|_⟩ <;> rfl

def record : Cache U P → Request U → Response U P n → Cache U P
  | none, _, .inl (.created x p) => some (Public.Group.create x p)
  | some g, _, .inl (.published _ e) => some (g.publish e.author e.msg)
  | some g, .deliver x c y, _ => (g.deliver x c y).state
  | g, _, _ => g

theorem issued (g : Public.Group U P) (x : U) (msg : Message U P) (r : Request U) :
    record (n := n) (some g) r (.inl (g.issue x msg).reply) = (g.issue x msg).state := by
  change some (g.publish (if g.rank = g.rank then x else g.author g.rank)
    (if g.rank = g.rank then msg else g.net.msg g.rank)) = _
  simp only [ite_true]
  rfl

theorem process (I : Public.Inputs U P) (k : Nat) (g : Cache U P) (r : Request U) :
    let a := I.process k g r
    record (n := n) g r (.inl a.reply) = a.state := by
  cases g with
  | none =>
    cases r with
    | create _ us => cases us <;> rfl
    | _ => rfl
  | some g =>
    cases r with
    | create _ us => cases us <;> rfl
    | add | remove | update =>
      dsimp only [Public.Inputs.process]
      split
      · exact issued _ _ _ _
      · rfl
    | deliver x c y =>
      change record (some g) _ (.inl (g.deliver x c y).reply) = _
      unfold Public.Group.deliver
      split
      · rfl
      · split
        · split <;> rfl
        · rfl
    | _ => rfl

theorem transition (D : Data U Ω P n) (k : Nat) (s : Live.State U Ω P)
    (r : Request U) (src : D.Sourced s) :
    let a := (D.transition k s r).answer
    record (n := n) s.project r (.inl a.reply) = a.state.project := by
  have eq := process (n := n) (D.publicInputs s.seed) k s.project r
  rw [← D.process_project s src k r] at eq
  exact eq

theorem reading_eq (g : Cache U P) (x : U) (c : Nat) (y : Option (Bits n)) :
    record g (.challenge x c) (.inr y) = g ∧ record g (.reveal x c) (.inr y) = g := by
  cases g <;> exact ⟨rfl,rfl⟩

theorem call (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n))
    (st : Backend U Ω P) (r : Request U) (b : Bool) (src : D.Sourced st.1.1) :
    let a := (D.derived f).game.call k ω st r (resulting r b)
    record st.1.1.project r a.reply = a.state.1.1.project := by
  cases r with
  | challenge x c =>
    cases b <;> exact (reading_eq st.1.1.project x c (n := n) _).1
  | reveal x c => exact (reading_eq st.1.1.project x c (n := n) _).2
  | _ => exact transition D k st.1.1 _ src

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veil
