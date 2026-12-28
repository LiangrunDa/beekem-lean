module

public import Proofs.BeeKEM.Security.PhaseCostPruneShardFamily
public import Proofs.BeeKEM.Security.PhaseCostPruneNormalized

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard.Unary

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Phase.Auto (Cuts)
open FixedCoins (Bounded)
open Pack (Feature Online)

open Joint (Pair)
open Oracle.RandomBits (SameTraining)
open Residual (Amount magnitude)

section Local

variable {P : Suite} {m q h L W Q u t w : Nat}

theorem label_eq (R : Rule m q L W) (k r : Nat) (pos : 0 < u)
    {v : Fin t → HeldOut.Trace m} (len : ∀ a, (v a).log.length ≤ Q) :
    label R r u pos k t v = label R r u pos (cap Q k) t v := by
  have eq : graph R k v = graph R (cap Q k) v := by
    funext i j
    rw [graph,graph,Cap.edge_eq _ _ (len i) (len j)]
  unfold label
  rw [eq]

theorem train_eq (R : Rule m q L W) (k r : Nat) (pos : 0 < u)
    {Y : Fin w → Pair m} (len : ∀ i b, (Y i b).log.length ≤ Q) (pw : 0 < w) (t i : Nat) :
    Prune.train (P := P) (h := h) k (plan R r u pos) Y pw t i =
      Prune.train (cap Q k) (plan R r u pos) Y pw t i := by
  let U := fun j ↦ Y (select pw t i j)
  have size : ∀ j b, (U j b).log.length ≤ Q := fun _ _ ↦ len _ _
  have same : data (plan R r u pos) k U = data (plan R r u pos) (cap Q k) U := by
    simp only [data,plan,Cap.combine_eq k size,label_eq R k r pos (Cap.combine_length _ size)]
  change Prune.learn P h _ k U = Prune.learn P h _ (cap Q k) U
  unfold Prune.learn
  rw [same]

end Local

variable {P : Nat → Suite} {bits m q N L W h : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {R : Rules bits m q N L W} {err : Amount} {r : Nat}

def clipped (R : Rules bits m q N L W) : Rules bits m q N L W :=
  fun z k ↦ R z (cap (q z+1) k)

theorem training (R : Rules bits m q N L W) (r d : Nat) :
    SameTraining (plans (clipped R) r d) J P h := by
  intro w hh K e f A X lim pw t i z k
  funext u
  simp only [Prune.fit,plans,Oracle.RandomBits.clipped,clipped,Cap.idempotent,
    ← Cap.records_eq J hh K e f X lim z k]
  exact train_eq _ k r (limit_pos m q L W r d z)
    (Cap.records_length J hh K e f X lim z k u) _ _ _

variable (V : Meter.Programs R)

def programs : Meter.Programs (clipped R) := fun z k u ↦
  let orig := V z (cap (q z+1) k) u
  ⟨orig.value,orig.steps+5⟩

theorem ready (ok : Meter.Ready V) : Meter.Ready (programs V) := by
  obtain ⟨p,pp,ok⟩ := ok
  refine ⟨_,pp.add (PolyBound.const 5),?_⟩
  intro z k pos d
  obtain ⟨build,run⟩ := ok z _ (cap_pos (q z+1) pos) d
  exact ⟨Nat.add_le_add_right build _,fun i xs len views ↦
    (run.field i xs len views).trans (Nat.le_add_right _ _),
    fun x len views ↦ (run.group x len views).trans (Nat.le_add_right _ _)⟩

variable (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L) (pW : PolyBound W)
    (ok : Meter.Ready V)

def directory : FixedCoins.Algorithms Nat bits m q N :=
  fun r d ↦ ⟨_,W,plans (clipped R) r d, Meter.codes (programs V) r d,
    groups_poly pm pq pL pW r d,pW,Meter.fast _ pm pq pL pW (ready V ok) r d⟩

theorem sameTraining (r d : Nat) :
    SameTraining ((directory V pm pq pL pW ok) r d).plan J P h :=
  training R r d

theorem shrink {m q L W B k Q : Nat} {R : Rule m q L W} {pool : Set (HeldOut.Trace m)}
    (ok : Buckets R (cap Q k) B pool) : Buckets R k B (Cap.short Q pool) := by
  intro i
  obtain ⟨D,assign⟩ := Cap.feasible (ok i)
  exact ⟨D,fun y hit ↦ assign y ⟨⟨hit.1.1,hit.2⟩,hit.1.2⟩⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

theorem normalize (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (support : Supported J hh K e S f A R r err) :
    Supported J hh K e S f A (clipped R) r (Cap.amount q err) := by
  intro z k hk
  obtain ⟨b,each,price⟩ := support z (cap (q z+1) k) (cap_pos _ hk)
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,possible,miss⟩ := each u
  refine ⟨_,shrink possible,?_⟩
  simp only [Cap.eligible_iff (Cap.outputs_length lim J hh K e f z (cap (q z+1) k) u _),
    Cap.outputs_eq lim J hh K e f z k u]
  exact miss

theorem adequate (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (rare : UniformSmall (magnitude err)) (support : Supported J hh K e S f A R r err) :
    FixedCoins.Adequate (directory V pm pq pL pW ok) J hh K e S f A :=
  fun d ↦ ⟨r,_,Cap.rare q rare,(normalize lim support).attains d⟩

theorem of_full (lim : ∀ z a, Game.QueryBound (A z a) (q z+1)) (h : Full J hh K e f A R r) :
    FixedCoins.Adequate (directory V pm pq pL pW ok) J hh K e S f A :=
  adequate V pm pq pL pW ok lim Teach.no_exceptions h.supported

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard.Unary
