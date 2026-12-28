module

public import Proofs.BeeKEM.Security.SelectLevelsNarrowAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

variable {a b : List (Query U)} {g : DAG} {c i e o : Nat} {x : U}

theorem latest (up : Query.update x e ∈ a) (seen : o ∈ ctou g a (g.atEvent e)) : o = e := by
  obtain ⟨h,head,hit⟩ := seen
  have eq : h = e := (Finset.mem_insert.mp head.1).resolve_right
    (head.2 e (Finset.mem_insert_self _ _))
  subst h
  exact (latestAt_update head.1 ⟨x,up⟩).mp hit

theorem single (up : Query.update x e ∈ a) (lt : i < e)
    (seen : o ∈ ctou g a (g.atEvent e)) :
    FSU g 1 a i x o ∨ PCS g a i x o ∨ CFS g 1 a i x o := by
  have eq := latest up seen
  subst o
  have chain : UpdateChain g a x (fun _ : Fin 1 ↦ e) :=
    ⟨fun _ ↦ up,fun {i j} h ↦ (lt_irrefl _ ((Subsingleton.elim i j) ▸ h : i < i)).elim⟩
  by_cases past : i ∈ g.past e
  · exact Or.inl ⟨Nat.zero_lt_one,_,chain,past,Finset.mem_insert_self _ _⟩
  have together : Concurrent g i e := ⟨lt.ne,past,fun h ↦ lt.not_ge (g.ranked h).le⟩
  exact Or.inr (Or.inr ⟨Nat.zero_lt_one,_,chain,Finset.mem_insert_self _ _,together,together⟩)

structure More (c : Nat) (g : DAG) (a b : List (Query U)) : Prop where
  update : ∀ x i, Query.update x i ∈ a ↔ Query.update x i ∈ b
  challenge : ∀ x k i, Query.challenge x k i ∈ a → Query.challenge x k i ∈ b
  leak : ∀ x s, Query.compromise x s ∈ a → Query.compromise x s ∈ b ∨
    ∃ i, c < i ∧ Query.update x i ∈ a ∧ s = g.atEvent i

theorem More.safe (ok : More c g a b) (old : BeePred g k b) (pos : 0 < k)
    (cap : ∀ x j i, Query.challenge x j i ∈ a → i ≤ c) : BeePred g 1 a := by
  have base := old.shorten Nat.zero_lt_one
  intro u n i hc x s hs o seen
  rcases ok.leak x s hs with leak|⟨e,lt,up,rfl⟩
  · have mem : o ∈ ctou g b s := by
      simpa only [ctou,Set.mem_ofPred_eq,LatestAt,IsUpdate,ok.update] using seen
    have chain {f : Fin 1 → Nat} (t : UpdateChain g b x f) : UpdateChain g a x f :=
      ⟨fun j ↦ (ok.update x _).mpr (t.present j),t.ordered⟩
    rcases base pos u n i (ok.challenge _ _ _ hc) x s leak o mem with
      ⟨p,f,t,h⟩|⟨r,t,h⟩|⟨p,f,t,h⟩
    · exact .inl ⟨p,f,chain t,h⟩
    · exact .inr (.inl ⟨r,(ok.update x r).mpr t,h⟩)
    · exact .inr (.inr ⟨p,f,chain t,h⟩)
  · exact single up ((cap _ _ _ hc).trans_lt lt) seen

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect
