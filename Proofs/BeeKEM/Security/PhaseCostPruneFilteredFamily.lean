module

public import Proofs.BeeKEM.Security.PhaseCostPruneFiltered
public import Proofs.BeeKEM.Security.OracleRandomBitsCapLearn
public import Proofs.BeeKEM.Security.OracleRandomBitsCapProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Meter

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open Joint (Pair)
open Phase.Auto (Cuts)
open Oracle.RandomBits (SameTraining)

section One

variable {P : Suite} {m q h B Q W n w : Nat}

theorem possible_eq (q k : Nat) {x : Trace m} (len : x.log.length ≤ Q) :
    possible q k x = possible q (cap Q k) x := by
  rw [Bool.eq_iff_iff]
  simp only [possible,Common.clear,Scan.outsideWallet_iff,Cap.wallet_iff k _ len]

theorem clean_eq (q k : Nat) {x : Trace m} (len : x.log.length ≤ Q) :
    clean q k x = clean q (cap Q k) x := by
  unfold clean
  rw [possible_eq q k len]

theorem clean_length (q k : Nat) {x : Trace m} (len : x.log.length ≤ Q) :
    (clean q k x).log.length ≤ Q := by
  unfold clean
  split
  · exact len
  exact Nat.zero_le _

def Stable (C : Plan m q B W) (Q : Nat) : Prop :=
  ∀ k n, ∀ X : Fin n → Trace m, (∀ j, (X j).log.length ≤ Q) →
    C.label k n X = C.label (cap Q k) n X

theorem stable {C : Plan m q B W} (ok : Stable C Q) : Stable (plan C) Q := by
  intro k t X len
  have same : clean q k ∘ X = clean q (cap Q k) ∘ X := funext fun i ↦ clean_eq _ _ (len i)
  funext i
  simp only [plan,label,possible_eq q k (len i),same,
    ok k _ (clean q (cap Q k) ∘ X) (fun j ↦ clean_length _ _ (len j))]

theorem train_eq {C : Plan m q B W} (ok : Stable C Q) (k : Nat)
    {Y : Fin w → Pair m} (len : ∀ i b, (Y i b).log.length ≤ Q) (pw : 0 < w) (t i : Nat) :
    Prune.train (P := P) (h := h) k C Y pw t i =
      Prune.train (cap Q k) C Y pw t i := by
  let U := fun j ↦ Y (select pw t i j)
  have size : ∀ j b, (U j b).log.length ≤ Q := fun _ _ ↦ len _ _
  have eq : data C k U = data C (cap Q k) U := by
    simp only [data,Cap.combine_eq k size,ok k _ _ (Cap.combine_length _ size)]
  change Prune.learn P h _ k U = Prune.learn P h _ (cap Q k) U
  unfold Prune.learn
  rw [eq]

end One

variable {P : Nat → Suite} {bits m q N W h B : Nat → Nat} {J : Cuts q N}

theorem of_stable {C : Plans bits m q N B W} (outer : ∀ z k, C z k = C z (cap (q z+1) k))
    (inner : ∀ z k u, Stable (C z k u) (q z+1)) : SameTraining (plans C) J P h := by
  intro w hh K e f A X lim pw t i z k
  funext u
  simp only [Prune.fit,plans,Oracle.RandomBits.clipped,← outer z k,
    ← Cap.records_eq J hh K e f X lim z k]
  exact train_eq (stable (inner z k u)) k (Cap.records_length J hh K e f X lim z k u) _ _ _

theorem training (F : Fields bits m q N W)
    (st : ∀ z k, F z k = F z (cap (q z+1) k)) (r d : Nat) :
    SameTraining (plans (Exact.plans F r d)) J P h := by
  apply of_stable
  · intro z k
    funext u
    exact congrArg (fun a ↦ Many.Exact.plan (rule a) r (Many.limit m q W (r+1) d z)
      (Many.limit_pos m q W (r+1) d z)) (congrFun (st z k) u)
  intro z k u a t X len
  exact Cap.label_eq (F z k u) a r (Many.limit_pos m q W (r+1) d z) len

variable {F : Fields bits m q N W} (V : Programs F)
    (pm : PolyBound m) (pq : PolyBound q) (pW : PolyBound W) (ready : Greedy.Meter.Ready V)

def directory : FixedCoins.Algorithms Nat bits m q N :=
  wrap pm pq (FixedCoins.exactEnd (Cap.programs V) pm pq pW (Cap.ready V ready))

theorem sameTraining (r d : Nat) :
    SameTraining ((directory V pm pq pW ready) r d).plan J P h :=
  training (Cap.fields F) (Cap.stable F) r d

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Meter
