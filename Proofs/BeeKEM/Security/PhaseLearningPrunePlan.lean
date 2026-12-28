module

public import Proofs.BeeKEM.Security.PhaseLearningPruneLogic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Keyed (Policy)
open HeldOut (Trace)
open Joint (Pair combine screen)

variable {P : Suite} {m q k B W n w t h : Nat}

variable {F : Feature m q W} {pool : Set (Trace m)} {r : Nat}
    {D : Online m q B} {i : Fin B} {x : Trace m} {α : Type}
    {v : α → Trace m} {c : α → Fin B}

variable (C : Plan m q B W) (k : Nat) (Y : Fin t → Pair m)

def install (P : Suite) (h : Nat) (pos : 0 < B) (F : Feature m q W) (D : Online m q B) :
    Policy P m q h B where
  pos := pos
  slice := throughRow
  causal := Pack.causal_through
  use := Common.all m
  initial i u _ := D.initial i u
  read i j _ _ xs := (Traffic.Guard.program D F).read i j xs

def learn (P : Suite) (h : Nat) (C : Plan m q B W) (k : Nat) (Y : Fin t → Pair m) :
    Policy P m q h B :=
  install P h C.pos C.field (data C k Y).unionTable

def code : Code m q B W := encode W (data C k Y).unionTable

def reject (F : Feature m q W) (k : Nat) (a : Code m q B W) : Set (Pair m) :=
  {v | ∃ b, Game.Accept k true (v b) ∧ ¬∃ i, Between F k (decode a) i (v b)}

theorem read_back (F : Feature m q W) (D : Online m q B) (i : Fin B) (x : Trace m) :
    (((decode (encode W D)).planWith F.cut).selected i x) =
      ((D.planWith F.cut).selected i x) := by
  simp only [decode,encode,Online.planWith,Pack.RowPlan.selected,Feature.cut,Feature.unpack_key]

theorem between_iff : Between F k (decode (encode W D)) i x ↔ Between F k D i x := by
  constructor
  · rintro ⟨a,b,w⟩
    rw [read_back] at a b w
    exact ⟨a,b,w⟩
  · rintro ⟨a,b,w⟩
    refine ⟨?_,?_,?_⟩ <;> rw [read_back] <;> assumption

theorem passes (ok : (data C k Y).WalletPairs k) (j : Fin t) :
    Y j ∉ reject C.field k (code C k Y) := by
  rintro ⟨b,win,miss⟩
  obtain ⟨a,eq⟩ := Joint.pair_mem k Y j b
  rw [Joint.screen_eq k win] at eq
  apply miss
  rw [← eq]
  exact ⟨_,(between_iff _).mpr (union_between ok a)⟩

theorem failure {y : Pair m} (actual : ∀ b, Replayed (y b)) (x : Draw P m q h)
    (bad : Joint.failure k (Policy.profile (fun _ ↦ learn P h C k Y)) x y) :
    y ∈ reject C.field k (code C k Y) := by
  obtain ⟨b,score,miss⟩ := bad
  refine ⟨b,score,?_⟩
  rintro ⟨i,valid⟩
  exact miss ⟨i,((between_iff k).mp valid).valid (actual b)⟩

variable {k C Y}

def Ready (C : Plan m q B W) (k t : Nat) (good : Set (Pair m)) : Prop :=
  ∀ Y : Fin t → Pair m, (∀ i, Y i ∈ good) → (data C k Y).WalletPairs k

theorem Feasible.ready (ok : Feasible F k (r+1) pool)
    {u : Nat} (pos : 0 < u) (bound : t*2 ≤ u^(r+1)) :
    Ready (Many.plan (rule F) r u pos) k t {v | Joint.Eligible k pool v} := by
  intro v inside
  let Z := combine k v
  have inc (a) : Z a ∈ Greedy.allowed pool := Greedy.screened (inside _ _)
  obtain ⟨d,good⟩ := (ok.allowed (by omega)).pairs inc
  apply wallet_iff.mpr
  exact Many.proper (edge := fun a b ↦ edge F k (Z a) (Z b)) pos bound
    (fun _ _ ↦ symm ..) ⟨d,wallet_iff.mp good⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
