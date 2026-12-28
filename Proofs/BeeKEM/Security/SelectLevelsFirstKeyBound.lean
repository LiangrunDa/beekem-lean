module

public import Proofs.BeeKEM.Security.SelectLevelsFirstKeyPool

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Finset

def offered : Request U → Response U P n → List P.PK
  | .compromise _, .inl (.snapshot s) => s.held.map Prod.fst
  | _, _ => []

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n))

theorem allowance (st : Backend U Ω P) (r : Request U) (b : Bool) :
    let a := (D.derived f).game.call k ω st r (resulting r b)
    ∃ p, (offered r a.reply).toFinset ∪ pool (D.sample a.state.1.1) ⊆
      insert p (pool (D.sample st.1.1)) := by
  have kept :
      let a := (D.derived f).game.call k ω st r (resulting r b)
      Keeps (D.sample st.1.1) (D.sample a.state.1.1) (r.record a) := by
    dsimp only [resulting]
    have eq := D.derived_step f k ω st r b
    rw [eq.1,eq.2.1]
    exact D.publishes.call k ω st r _
  obtain ⟨v,h⟩ := grow kept
  cases r with
  | compromise x =>
    obtain ⟨p,bound⟩ := snapshot D st.1.1 k x
    refine ⟨p,union_subset ?_ (subset_insert _ _)⟩
    exact fun _ hy ↦ bound _ (List.mem_toFinset.mp hy)
  | _ => exact ⟨v,union_subset (by simp [offered]) h⟩

theorem cost (st : Backend U Ω P) (r : Request U) (b : Bool) (known : Finset P.PK) :
    let a := (D.derived f).game.call k ω st r (resulting r b)
    ((known ∪ (offered r a.reply).toFinset) ∪ pool (D.sample a.state.1.1)).card ≤
      (known ∪ pool (D.sample st.1.1)).card + 1 := by
  obtain ⟨p,bound⟩ := allowance D f k ω st r b
  dsimp only
  rw [union_assoc]
  refine (card_le_card ?_).trans (card_insert_le p (known ∪ pool (D.sample st.1.1)))
  rw [← union_insert]
  exact union_subset_union (Subset.refl _) bound

def disclosed (l : List (Frame U Ω P n)) :=
  (l.flatMap fun v ↦ offered v.request v.answer.reply).toFinset

variable (w : Nat → Bool)

theorem frames_bound (j : Nat) (st : Backend U Ω P) (a : Strategy U (Response U P n))
    (known : Finset P.PK) :
    let l := frames (D.derived f).game k ω w j st a
    (known ∪ disclosed l).card ≤ (known ∪ pool (D.sample st.1.1)).card + l.length := by
  induction a generalizing j st known with
  | stop =>
    simp only [frames,disclosed,List.flatMap_nil,List.toFinset_nil,union_empty,List.length_nil,
      Nat.add_zero]
    exact card_le_card subset_union_left
  | ask r next ih =>
    let y := (D.derived f).game.call k ω st r (resulting r (w j))
    let keys := (offered r y.reply).toFinset
    have tail := ih y.reply (j+r.cost) y.state (known ∪ keys)
    have paid := cost D f k ω st r (w j) known
    simp only [frames,disclosed,List.flatMap_cons,List.toFinset_append,List.length_cons]
    rw [← union_assoc]
    apply tail.trans
    dsimp only [keys,y] at *
    omega

theorem bound (A : Veil.Player U P n) :
    let l := journal (D.derived f).game k ω w A
    (disclosed l).card ≤ l.length := by
  have b := frames_bound D f k ω w 0 ((D.derived f).game.init k ω).1
    (A ((D.derived f).game.init k ω).2) ∅
  have none : pool (D.sample ((D.derived f).game.init k ω).1.1.1) = ∅ := by
    change (∅ : Finset Nat).biUnion _ = _
    simp
  simpa only [journal,empty_union,none,card_empty,Nat.zero_add] using b

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey
