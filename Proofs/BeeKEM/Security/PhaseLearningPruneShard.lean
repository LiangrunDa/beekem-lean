module

public import Proofs.BeeKEM.Security.PhaseLearningPruneSupported
public import Proofs.BeeKEM.Security.PhaseLearningManyExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard

open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open HeldOut (Trace)

structure Rule (m q L W : Nat) where
  pos : 0 < L
  field : Feature m q W
  group : Trace m → Fin L

variable {m q L W k B r u n t : Nat} {R : Rule m q L W} {pool : Set (Trace m)}

def ofTeach (C : Teach.Plan m q L W) : Rule m q L W := ⟨C.pos,C.field,C.group⟩

def fiber (R : Rule m q L W) (pool : Set (Trace m)) (i : Fin L) : Set (Trace m) :=
  {x | x ∈ pool ∧ R.group x = i}

def Buckets (R : Rule m q L W) (k B : Nat) (pool : Set (Trace m)) : Prop :=
  ∀ i, Feasible R.field k B (fiber R pool i)

theorem buckets_iff :
    Buckets R k B pool ↔ ∃ c : pool → Fin B,
      ∀ x y : pool, R.group x = R.group y → edge R.field k x y = true → c x ≠ c y := by
  constructor
  · intro ok
    choose tint proper using fun i ↦ feasible_iff.mp (ok i)
    let c (x : pool) := tint (R.group x) ⟨x,x.2,rfl⟩
    have eq (x : pool) (i : Fin L) (h : R.group x = i) :
        c x = tint i ⟨x,x.2,h⟩ := by subst i; rfl
    refine ⟨c,?_⟩
    intro x y same hit
    rw [eq x _ same,eq y _ rfl]
    exact proper (R.group y) ⟨x,x.2,same⟩ ⟨y,y.2,rfl⟩ hit
  · rintro ⟨c,ok⟩ i
    apply feasible_iff.mpr
    exact ⟨fun x ↦ c ⟨x,x.2.1⟩,fun x y ↦
      ok ⟨x.1,x.2.1⟩ ⟨y.1,y.2.1⟩ (x.2.2.trans y.2.2.symm)⟩

theorem Buckets.allowed (ok : Buckets R k B pool) (pos : 0 < B) :
    Buckets R k B (Greedy.allowed pool) := by
  intro i
  obtain ⟨T,serve⟩ := (ok i).allowed pos
  refine ⟨T,fun x hx ↦ serve x ?_⟩
  rcases hx with ⟨inside | blank,eq⟩
  · exact Or.inl ⟨inside,eq⟩
  · exact Or.inr blank

theorem Buckets.feasible (ok : Buckets R k B pool) : Feasible R.field k (L*B) pool := by
  obtain ⟨c,proper⟩ := buckets_iff.mp ok
  apply feasible_iff.mpr
  refine ⟨fun x ↦ finProdFinEquiv (R.group x,c x),?_⟩
  intro x y hit eq
  obtain ⟨same,color⟩ := Prod.mk.inj (finProdFinEquiv.injective eq)
  exact proper x y same hit color

theorem buckets_of_feasible (ok : Feasible R.field k B pool) :
    Buckets R k B pool := by
  obtain ⟨T,serve⟩ := ok
  exact fun _ ↦ ⟨T,fun x hx ↦ serve x hx.1⟩

def graph (R : Rule m q L W) (k : Nat) (Y : Fin n → Trace m) (a b : Fin n) : Bool :=
  (R.group (Y a) == R.group (Y b)) && edge R.field k (Y a) (Y b)

theorem graph_iff (R : Rule m q L W) (k : Nat) (Y : Fin n → Trace m) (a b : Fin n) :
    graph R k Y a b = true ↔
      R.group (Y a) = R.group (Y b) ∧ edge R.field k (Y a) (Y b) = true := by
  simp [graph]

theorem graph_symm (R : Rule m q L W) (k : Nat) (Y : Fin n → Trace m) (a b : Fin n) :
    graph R k Y a b = graph R k Y b a := by
  rw [Bool.eq_iff_iff,graph_iff,graph_iff,Prune.symm R.field k (Y a) (Y b)]
  exact and_congr eq_comm Iff.rfl

theorem Buckets.colorable (ok : Buckets R k B pool) {Y : Fin n → Trace m}
    (inside : ∀ a, Y a ∈ pool) :
    ∃ c : Fin n → Fin B, ∀ a b, graph R k Y a b = true → c a ≠ c b := by
  obtain ⟨c,proper⟩ := buckets_iff.mp ok
  refine ⟨fun a ↦ c ⟨_,inside a⟩,fun a b hit ↦ ?_⟩
  obtain ⟨same,conflict⟩ := (graph_iff ..).mp hit
  exact proper ⟨_,inside a⟩ ⟨_,inside b⟩ same conflict

def label (R : Rule m q L W) (r u : Nat) (pos : 0 < u)
    (k n : Nat) (Y : Fin n → Trace m) : Fin n → Fin (L * Many.Exact.width r u) :=
  let c := Many.Exact.color r u pos n (graph R k Y)
  fun a ↦ finProdFinEquiv (R.group (Y a),c a)

def plan (R : Rule m q L W) (r u : Nat) (pos : 0 < u) :
    Plan m q (L * Many.Exact.width r u) W :=
  ⟨Nat.mul_pos R.pos (Many.Exact.width_pos r pos),R.field,label R r u pos⟩

theorem Buckets.pairs (ok : Buckets R k (r+2) pool)
    {Y : Fin n → Trace m} (inside : ∀ a, Y a ∈ pool) (pos : 0 < u)
    (bound : n ≤ u^(r+1)) :
    (R.field.data Y (label R r u pos k n Y) (Common.all m)).WalletPairs k := by
  have color := Many.Exact.proper pos bound (graph_symm R k Y) (ok.colorable inside)
  apply wallet_iff.mpr
  intro a b hit eq
  obtain ⟨same,shade⟩ := Prod.mk.inj (finProdFinEquiv.injective eq)
  exact color _ _ ((graph_iff ..).mpr ⟨same,hit⟩) shade

theorem Buckets.ready (ok : Buckets R k (r+2) pool)
    (pos : 0 < u) (bound : t*2 ≤ u^(r+1)) :
    Prune.Ready (plan R r u pos) k t {v | Joint.Eligible k pool v} := by
  intro v inside
  have inc (a) : Joint.combine k v a ∈ Greedy.allowed pool := Greedy.screened (inside _ _)
  exact (ok.allowed (by omega)).pairs inc pos bound

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard
