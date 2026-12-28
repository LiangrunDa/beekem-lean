module

public import Proofs.BeeKEM.Security.CommonPackThrough

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

structure Labeling (α : Type) (m q B : Nat) where
  trace : α → Transcript (User m)
  group : α → Fin B
  cut : Slice m q
  use : Access m

namespace Labeling

variable {α : Type} {m q B k : Nat} (S : Labeling α m q B)

def view (a : α) (s : Slot q) : List (Query (User m)) := S.cut s (S.trace a).log

def chosen (D : Online m q B) (a : α) : Mask m q :=
  (D.planWith S.cut).selected (S.group a) (S.trace a)

def Covers (D : Online m q B) (k : Nat) : Prop :=
  ∀ a, ValidMask S.use k (S.trace a) (S.chosen D a)

def Closed (D : Online m q B) : Prop :=
  ∀ a, (∀ s, Targets S.use (S.trace a).log s → (S.chosen D a).row s = true) ∧
    (S.chosen D a).Rostered (S.trace a).dag (S.trace a).log

inductive Demand : Fin B → Slot q → List (Query (User m)) → Prop
  | target (a : α) (s : Slot q) (hit : Targets S.use (S.trace a).log s) :
      Demand (S.group a) s (S.view a s)
  | earlier (a : α) (s j : Slot q)
      (required : Demand (S.group a) j (S.view a j))
      (edge : RosterRow (S.trace a).dag (S.trace a).log j s) :
      Demand (S.group a) s (S.view a s)

def Initial (i : Fin B) (u : User m) : Prop :=
  ∃ a, S.group a = i ∧ ∃ j, S.Demand (S.group a) j (S.view a j) ∧
    RosterInitial (S.trace a).dag (S.trace a).log j u

noncomputable def smallest : Online m q B := by
  classical
  exact ⟨fun i u ↦ decide (S.Initial i u),fun i s xs ↦ decide (S.Demand i s xs)⟩

theorem initial_iff (i : Fin B) (u : User m) :
    S.smallest.initial i u = true ↔ S.Initial i u := by
  classical
  exact decide_eq_true_iff

theorem read_iff (i : Fin B) (s : Slot q) (xs : List (Query (User m))) :
    S.smallest.read i s xs = true ↔ S.Demand i s xs := by
  classical
  exact decide_eq_true_iff

theorem row_iff (a : α) (s : Slot q) :
    (S.chosen S.smallest a).row s = true ↔ S.Demand (S.group a) s (S.view a s) :=
  S.read_iff _ _ _

theorem user_iff (a : α) (u : User m) :
    (S.chosen S.smallest a).initial u = true ↔ S.Initial (S.group a) u := S.initial_iff _ _

theorem closed_smallest : S.Closed S.smallest := by
  intro a
  refine ⟨fun s hit ↦ (S.row_iff a s).mpr (.target a s hit),?_⟩
  intro j yes
  have must := (S.row_iff a j).mp yes
  exact ⟨fun u leak ↦ (S.user_iff a u).mpr ⟨a,rfl,j,must,leak⟩,
    fun s edge ↦ (S.row_iff a s).mpr (.earlier a s j must edge)⟩

def Clear (k : Nat) : Prop :=
  ∀ a, (S.chosen S.smallest a).OutsideWallet (S.trace a).log k

variable {S} {D : Online m q B}

theorem Covers.closed (ok : S.Covers D k) : S.Closed D :=
  fun a ↦ ⟨(ok a).1,(ok a).2.1⟩

theorem Demand.forces {i : Fin B} {s : Slot q} {xs : List (Query (User m))}
    (must : S.Demand i s xs) (closed : S.Closed D) : D.read i s xs = true := by
  induction must with
  | target a s hit => exact (closed a).1 s hit
  | earlier a s j _ edge ih => exact ((closed a).2 j ih).2 s edge

theorem Initial.forces {i : Fin B} {u : User m} (must : S.Initial i u) (closed : S.Closed D) :
    D.initial i u = true := by
  obtain ⟨a,rfl,j,need,edge⟩ := must
  exact ((closed a).2 j (need.forces closed)).1 u edge

theorem Closed.minimal (ok : S.Closed D) (a : α) :
    (∀ u, (S.chosen S.smallest a).initial u = true → (S.chosen D a).initial u = true) ∧
      ∀ s, (S.chosen S.smallest a).row s = true → (S.chosen D a).row s = true :=
  ⟨fun u h ↦ ((S.user_iff a u).mp h).forces ok,
    fun s h ↦ ((S.row_iff a s).mp h).forces ok⟩

theorem Covers.clear (ok : S.Covers D k) : S.Clear k :=
  fun a ↦ (ok a).2.2.down (ok.closed.minimal a).1 (ok.closed.minimal a).2

theorem Clear.covers (ok : S.Clear k) : S.Covers S.smallest k :=
  fun a ↦ ⟨(S.closed_smallest a).1,(S.closed_smallest a).2,ok a⟩

theorem clear_iff : S.Clear k ↔ ∃ D, S.Covers D k :=
  ⟨fun ok ↦ ⟨_,ok.covers⟩,fun ⟨_,ok⟩ ↦ ok.clear⟩

theorem Covers.admitted (ok : S.Covers D k) (pos : 0 < B) (a : α) :
    ((D.planWith S.cut).earliest pos k S.use).ok (S.trace a) = true :=
  ((D.planWith S.cut).earliest_iff pos k S.use _).mpr ⟨S.group a,ok a⟩

theorem exists_iff (trace : α → Transcript (User m)) (cut : Slice m q)
    (use : Access m) (k : Nat) (pos : 0 < B) :
    (∃ D : Online m q B, ∀ a, ((D.planWith cut).earliest pos k use).ok (trace a) = true) ↔
      ∃ group : α → Fin B, (Labeling.mk trace group cut use).Clear k := by
  constructor
  · rintro ⟨d,all⟩
    refine ⟨fun a ↦ (d.planWith cut).first pos k use (trace a),clear_iff.mpr ⟨d,?_⟩⟩
    exact fun a ↦ (fits_iff ..).mp (all a)
  rintro ⟨g,ok⟩
  exact ⟨_,ok.covers.admitted pos⟩

end Labeling
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
