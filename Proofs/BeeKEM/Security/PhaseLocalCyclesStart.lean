module

public import Proofs.BeeKEM.Security.LiveGrowingFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles

open Growing Wave

variable {U : Type} {P : Suite} {a b u x y : U} {xs us work : List U}
    {d r c k e j : Nat} {g : DAG} {s v : View} {qs : List (Query U)}

def base (xs : List U) := xs.length + 4

def start (a b : U) (xs : List U) : List (Request U) :=
  setup a b xs ++ request a (base xs + 1) ++ sendTo a (base xs + 1) (b :: xs)

def startLog (a b : U) (xs : List U) : List (Query U) :=
  setupLog a b xs ++ receipt a (base xs + 1) (base xs) ++ deliveries a (base xs + 1) (b :: xs)

variable [DecidableEq U]

def counters (a : U) (c : Nat) (u : U) := if u = a then c + 1 else 0

def raise (C : U → Nat) (u : U) (r : Nat) (x : U) : Nat :=
  if x = u then C u + r + 1 else C x

def tasks (r : Nat) (C : U → Nat) : List U → List (Request U)
  | [] => []
  | u :: us => steps u r ++ [.compromise u] ++ request u (C u + r + 1) ++
      tasks r (raise C u r) us

def requests (a b : U) (xs : List U) (r : Nat) (work : List U) : List (Request U) :=
  start a b xs ++ tasks r (counters a (base xs)) work

structure Ready (us : List U) (c : Nat) (C : U → Nat) (h : Public.Group U P)
    (used : Finset (U × Nat)) : Prop where
  room : c < h.rank
  fixed : ∃ w, Fixed w us h
  common : ∀ x ∈ us, c ∈ h.inbox x
  count : ∀ x, h.count x = C x
  asked : ∀ x i, (x,i) ∈ used → i ≤ C x

theorem beginRun (I : Public.Inputs U P) (k : Nat) (good : (a :: b :: xs).Nodup) :
    ∃ h used, Run I k (none, ∅) (start a b xs) (some h, used) (startLog a b xs) ∧
      Ready (a :: b :: xs) (base xs) (counters a (base xs)) h used ∧
      h.rank = base xs + 1 ∧ TwoHeights h := by
  obtain ⟨t,first,pre⟩ := prepare I k good
  have id : t.rank = base xs := pre.rank
  obtain ⟨post,ready⟩ := pre.toLeader.rotateStep I
  let h := posted t a (Round.message I t a) (b :: xs)
  let used := insert (a,base xs+1) (∅ : Finset (U × Nat))
  have idx : (Round.post I t a).index a (base xs+1) = some t.rank := by
    simpa only [Round.post, pre.count, id] using t.index_new a (Round.message I t a)
  have done := spread.run I k used (g := Round.post I t a)
    (show t.rank ∈ (Round.post I t a).seen from Finset.mem_insert_self _ _) idx
    (List.nodup_cons.mp pre.distinct).2 ready
  have ask := query I k ∅ pre.member (congrArg Nat.succ (pre.count.trans id)) (Finset.notMem_empty _)
  rw [id] at ask
  have rank : h.rank = base xs + 1 := (posted.rank _ _ _ _).trans (congrArg Nat.succ id)
  refine ⟨h,used,(first.append ask).append done,?_,rank,pre.toTwoHeights.keep _ _ _⟩
  refine ⟨by omega,⟨h.seen,Finset.Subset.refl _, fun _ he out ↦ (out he).elim,
    fun x hx ↦ (post.members x).mpr hx, post.size, fun x hx ↦ (post.sync x hx).symm.subset⟩,
    ?_,?_,?_⟩
  · intro x hx
    change base xs ∈ (posted t a _ _).inbox x
    rw [post.sync _ hx,posted.seen,id]
    exact Finset.mem_insert_self _ _
  · intro x
    unfold counters
    split
    · subst x
      exact post.count.trans rank
    · exact post.others _ ‹_›
  · intro x i hi
    simp only [used,Finset.mem_insert,Finset.notMem_empty,or_false,Prod.mk.injEq] at hi
    rcases hi with ⟨rfl,rfl⟩
    simp [counters]

end LocalCycles
end Proofs.BeeKEM.Security.Live.Phase
