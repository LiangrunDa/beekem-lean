module

public import Proofs.BeeKEM.Security.PhaseLearningManyRule
public import Proofs.BeeKEM.Security.PhaseLearningColorUnion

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

structure Between (F : Feature m q W) (k : Nat) (D : Online m q B)
    (i : Fin B) (x : Trace m) : Prop where
  initial : ∀ a, (Common.least q (Common.all m) x).initial a = true →
    ((D.planWith F.cut).selected i x).initial a = true
  row : ∀ s, (Common.least q (Common.all m) x).row s = true →
    ((D.planWith F.cut).selected i x).row s = true
  wallet : ((D.planWith F.cut).selected i x).OutsideWallet x.log k

theorem of_valid (ok : Greedy.Serves F k D i x) : Between F k D i x :=
  let sub := Common.least_minimal ok.2.1 ok.1
  ⟨sub.1,sub.2,ok.2.2⟩

theorem blank (h : x.log = []) : Between F k D i x :=
  of_valid (Joint.empty_valid h _)

def Feasible (F : Feature m q W) (k B : Nat) (pool : Set (Trace m)) : Prop :=
  ∃ D : Online m q B, ∀ x ∈ pool, ∃ i, Between F k D i x

theorem of_cover (h : Cover F k B pool) : Feasible F k B pool := by
  obtain ⟨D,ok⟩ := h
  exact ⟨D,fun x hx ↦ (ok x hx).imp fun _ ↦ of_valid⟩

theorem Feasible.allowed (h : Feasible F k B pool) (pos : 0 < B) :
    Feasible F k B (Greedy.allowed pool) := by
  obtain ⟨D,ok⟩ := h
  refine ⟨D,?_⟩
  rintro x (inside | nil)
  · exact ok _ inside
  · exact ⟨⟨0,pos⟩,blank nil⟩

theorem pairs_of_between (ok : ∀ a, Between F k D (c a) (v a)) :
    (F.data v c (Common.all m)).WalletPairs k := by
  intro a b same x z leak
  have key : c b = c a := same
  obtain ⟨leaf,row⟩ := (ok a).wallet x z leak
  constructor
  · intro need
    have on := (ok b).initial x need
    rw [key] at on
    exact leaf on
  intro j need view
  apply row j
  have on := (ok b).row j need
  change D.read (c b) j (F.cut j (v b).log) = true at on
  change F.cut j (v b).log = F.cut j (v a).log at view
  rw [key,view] at on
  exact on

theorem Feasible.pairs (h : Feasible F k B pool) (inside : ∀ a, v a ∈ pool) :
    ∃ c : α → Fin B, (F.data v c (Common.all m)).WalletPairs k := by
  obtain ⟨D,ok⟩ := h
  choose d pass using fun a ↦ ok (v a) (inside a)
  exact ⟨d,pairs_of_between pass⟩

theorem union_between {Y : Fin n → Trace m} {d : Fin n → Fin B}
    (ok : (F.data Y d (Common.all m)).WalletPairs k) (a : Fin n) :
    Between F k (F.data Y d (Common.all m)).unionTable (d a) (Y a) := by
  let S := F.data Y d (Common.all m)
  refine ⟨fun u hit ↦ (S.union_initial _ _).mpr ⟨a,rfl,hit⟩,
    fun j hit ↦ (S.union_row _ _ _).mpr ⟨a,rfl,rfl,hit⟩,?_⟩
  intro x z leak
  constructor
  · intro select
    obtain ⟨b,group,yes⟩ := (S.union_initial _ _).mp select
    exact (ok a b group x z leak).1 yes
  intro j select
  obtain ⟨b,group,view,yes⟩ := (S.union_row _ _ _).mp select
  exact (ok a b group x z leak).2 j yes view

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
