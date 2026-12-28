module

public import Proofs.BeeKEM.Security.SelectLevelsAdvanceLimit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Height.ByRows

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (x : Draw P m q (h+1))

local notation "D" => generate m q h hh K e
local notation "J" => generate m q (h+1) (Nat.succ_pos h) K e

section
variable (k : Nat) (B : Player P n m)
    (queries : Advance.Limit B (q+1)) (room : Nat.clog 2 (q+2) ≤ h)

include queries room

theorem reachable :
    ((D).publicInputs (project x)).OpenMulti k B (fun p ↦
      p.tree.Perfect ∧ p.tree.depth ≤ h ∧
      ∀ l < p.tree.depth, ∀ a ∈ layerPeers p.tree p.author (tape hh (project x) (Repeated.slot q p.op)) l,
        a ∈ List.ofFn (prior (Repeated.slot q p.op) (table (project x)))) (fun _ _ ↦ True) := by
  have all : ((D).publicInputs (project x)).OpenMulti k B (Range.Located (D) (project x))
      (fun _ _ ↦ True) := Range.open_roots (s := (none,∅)) (fun _ eq ↦ nomatch eq)
  apply (Advance.bounded all queries).roots_mono
  rintro p ⟨⟨pf,depth,src⟩,bound⟩
  have le := depth.trans ((Nat.clog_mono_right 2 (show p.op-1+2 ≤ q+2 by omega)).trans room)
  exact ⟨pf,le,fun _ lt _ mem ↦ Correct.peer_mem hh src le bound lt mem⟩

theorem tree :
    ((D).publicInputs (project x)).tree B k = ((J).publicInputs x).tree B k := by
  have many := reachable hh K e x k B queries room
  exact many.tree_eq rfl (fun p ok ↦ path hh K x _ _ _ ok.1 ok.2.1 ok.2.2) (fun _ _ _ ↦ rfl)

theorem views (f : Transform (Draw P m q h) n) (g : Transform (Draw P m q (h+1)) n)
    (same : f (project x) = g x) :
    (D).derivedView f (fun _ ↦ B) k (project x) = (J).derivedView g (fun _ ↦ B) k x := by
  have many := reachable hh K e x k B queries room
  unfold Data.derivedView
  dsimp only
  rw [← tree hh K e x k B queries room]
  apply many.tree_roots.fill_eq
  intro p ok
  rw [same]
  simp only [Data.rootOutput,generate,key hh x _ ok.2.1]

end

theorem visible (k : Nat) (B : Player P n m) (queries : Advance.Limit B (q+1))
    (room : Nat.clog 2 (q+2) ≤ h)
    (f : Transform (Draw P m q h) n) (g : Transform (Draw P m q (h+1)) n)
    (same : f (project x) = g x) (w : Nat → Bool) (t : Nat → Bits n) :
    Public.visible (((D).derived f).game.run B k w (project x,t)) =
      Public.visible (((J).derived g).game.run B k w (x,t)) := by
  rw [Data.derived_tree,Data.derived_tree]
  exact congrArg (fun a ↦ a.eval (Controller.schedule w t))
    (views hh K e x k B queries room f g same)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (k : Nat) (A : Derived.Tagged P n m q) (limit : ∀ tags, Advance.Limit (A tags) (q+1))
    (room : Nat.clog 2 (q+2) ≤ h)

include independent limit room in
theorem step (f : Transform (Draw P m q h) n) (g : Transform (Draw P m q (h+1)) n)
    (same : ∀ x, f (project x) = g x) (p : Draw P m q h → Transcript (User m) → Prop)
    (b : Bool) :
    Groups.originalRate hh K e f k A S p b =
      Groups.originalRate (Nat.succ_pos h) K e g k A S (fun x ↦ p (project x)) b := by
  let mp := (preserving S independent m q h).prod
    (MeasurePreserving.id (Measure.infinitePi fun _ : Nat ↦ uniform n))
  have ms := Endpoint.measurable (D) f (fun y ↦ A (Derived.tags y)) k p b
  refine (mp.measureReal_preimage ms.nullMeasurableSet).symm.trans ?_
  unfold Groups.originalRate
  congr 1
  ext ⟨x,t⟩
  exact iff_of_eq (congrArg (p (project x))
    (visible hh K e x k (A (Derived.tags x)) (limit _) room f g (same x) (fun _ ↦ b) t))

variable {H : Nat} (hH : 0 < H) (upper : Nat.clog 2 (q+2) ≤ H)
    (F : Transform (Slot q → P.PK) n)
    (p : (Slot q → P.PK) → Transcript (User m) → Prop)

include independent limit room in
theorem extend (large : h ≤ H) :
    Groups.originalRate hh K e (F ∘ Derived.tags) k A S (p ∘ Derived.tags) =
      Groups.originalRate hH K e (F ∘ Derived.tags) k A S (p ∘ Derived.tags) := by
  induction H,large using Nat.le_induction with
  | base => rfl
  | succ a le ih =>
    refine (ih (hh.trans_le le)).trans ?_
    funext b
    exact step (hh.trans_le le) K e S independent k A limit (room.trans le)
      (F ∘ Derived.tags) (F ∘ Derived.tags) (fun _ ↦ rfl) (p ∘ Derived.tags) b

include independent limit room upper in
theorem original :
    Groups.originalRate hh K e (F ∘ Derived.tags) k A S (p ∘ Derived.tags) =
      Groups.originalRate hH K e (F ∘ Derived.tags) k A S (p ∘ Derived.tags) := by
  have pos := hh.trans_le (Nat.le_max_left h H)
  exact (extend hh K e S independent k A limit room pos F p (Nat.le_max_left h H)).trans
    (extend hH K e S independent k A limit upper pos F p (Nat.le_max_right h H)).symm

include independent limit room upper in
theorem flex_rate (enc : P.DK → Bits n) (decode : Bits n → P.SK) :
    Derived.rate hh K e enc decode S A k = Derived.rate hH K e enc decode S A k :=
  original hh K e S independent k A limit room hH upper
    (fun names op z ↦ enc (P.share (names (Repeated.slot q op)) (decode z)))
    (fun _ ↦ Game.Accept k true)

include independent room upper in
theorem raw_rate (B : Player P n m) (queries : Advance.Limit B (q+1)) :
    Plain.rate (q := q) hh K e S B k = Plain.rate (q := q) hH K e S B k := by
  have eq := original hh K e S independent k (fun _ ↦ B) (fun _ ↦ queries) room hH upper
    Data.unchanged (fun _ ↦ Game.Accept k true)
  funext b
  have e₀ := congrFun eq b
  change (law (draws S m q h) (uniform n)).real
    ((D).derivedEvent Data.unchanged (fun _ ↦ B) k b) =
    (law (draws S m q H) (uniform n)).real
      ((generate m q H hH K e).derivedEvent Data.unchanged (fun _ ↦ B) k b) at e₀
  unfold Data.derivedEvent at e₀
  rw [Data.original,Data.original] at e₀
  exact e₀

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Height.ByRows
