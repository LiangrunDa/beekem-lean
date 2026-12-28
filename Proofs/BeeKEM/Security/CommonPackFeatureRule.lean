module

public import Proofs.BeeKEM.Security.CommonPackFeatureExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature

variable {m q W B : Nat}

abbrev Cell (m q W : Nat) := User m ⊕ Slot q × Fin W
abbrev Rule (m q W : Nat) := Option (Cell m q W) × Option (Cell m q W)

def Table.atCell (T : Table m q B W) (i : Fin B) (base : Bool) :
    Option (Cell m q W) → Bool
  | none => base
  | some (.inl u) => T.initial[i.val][u.val]
  | some (.inr (s,w)) => T.bits[i.val][s.val][w.val]

def Table.Meets (T : Table m q B W) (i : Fin B) (r : Rule m q W) : Prop :=
  T.atCell i true r.1 = true → T.atCell i false r.2 = true

def row (F : Feature m q W) (t : Transcript (User m)) (s : Slot q) : Cell m q W :=
  .inr (s,F.get s (throughRow s t.log))

inductive Reports (F : Feature m q W) (use : Access m) (k : Nat) (t : Transcript (User m)) :
    Rule m q W → Prop
  | goal (s : Slot q) (hit : Targets use t.log s) :
      Reports F use k t (none,some (F.row t s))
  | leaf (s : Slot q) (u : User m) (edge : RosterInitial t.dag t.log s u) :
      Reports F use k t (some (F.row t s),some (.inl u))
  | earlier (s j : Slot q) (edge : RosterRow t.dag t.log s j) :
      Reports F use k t (some (F.row t s),some (F.row t j))
  | initial (x : User m) (v : View) (leak : Query.compromise x v ∈ t.log)
      (young : Scan.later t.log v x (Scan.lastAdd t.log v x) < k) :
      Reports F use k t (some (.inl x),none)
  | personal (x : User m) (v : View) (s : Slot q) (leak : Query.compromise x v ∈ t.log)
      (seen : s.val+1 ∈ v) (up : Query.update x (s.val+1) ∈ t.log)
      (young : Scan.issuedAfter t.log v x (s.val+1) < k) :
      Reports F use k t (some (F.row t s),none)

variable (F : Feature m q W) (use : Access m) (k : Nat) (T : Table m q B W)
    (t : Transcript (User m))

theorem valid_iff (i : Fin B) :
    ValidMask use k t (((T.online F).planWith throughRow).selected i t) ↔
      ∀ r, F.Reports use k t r → T.Meets i r := by
  constructor
  · rintro ⟨goals,dependencies,ages⟩ r required
    cases required with
    | goal s hit => exact fun _ ↦ goals s hit
    | leaf s u edge => exact fun chosen ↦ (dependencies s chosen).1 u edge
    | earlier s j edge => exact fun chosen ↦ (dependencies s chosen).2 j edge
    | initial x v leak young => exact fun yes ↦ (young.not_ge ((ages x v leak).1 yes)).elim
    | personal x v s leak seen up young =>
      exact fun yes ↦ (young.not_ge ((ages x v leak).2 s yes seen up)).elim
  intro rules
  refine ⟨fun s hit ↦ rules _ (.goal s hit) rfl,?_,?_⟩
  · exact fun s chosen ↦ ⟨fun u edge ↦ rules _ (.leaf s u edge) chosen,
      fun j edge ↦ rules _ (.earlier s j edge) chosen⟩
  intro x v leak
  exact ⟨fun yes ↦ le_of_not_gt fun young ↦
      Bool.false_ne_true (rules _ (.initial x v leak young) yes),
    fun s yes seen up ↦ le_of_not_gt fun young ↦
      Bool.false_ne_true (rules _ (.personal x v s leak seen up young) yes)⟩

abbrev Assignment (m q B W : Nat) := Fin B → Rule m q W

def Accepts : Prop :=
  ∃ i, ValidMask use k t (((T.online F).planWith throughRow).selected i t)

theorem accepts_iff :
    F.Accepts use k T t ↔
      ∀ v : Assignment m q B W, (∀ i, F.Reports use k t (v i)) → ∃ i, T.Meets i (v i) := by
  unfold Accepts
  simp only [valid_iff]
  constructor
  · rintro ⟨i,all⟩ v jobs
    exact ⟨i,all _ (jobs i)⟩
  intro every
  by_contra none
  push Not at none
  choose r issued unmet using none
  obtain ⟨i,ok⟩ := every r issued
  exact unmet i ok

theorem accepts_earliest (pos : 0 < B) :
    F.Accepts use k T t ↔ (((T.online F).planWith throughRow).earliest pos k use).ok t = true :=
  (RowPlan.earliest_iff ..).symm

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature
