module

public import Proofs.BeeKEM.Security.SelectLevelsRedactTouch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Finset

def pool (y : BeeKEM.Sample U P) : Finset P.PK :=
  y.seen.biUnion fun i ↦ (((y.net.msg i).fresh.map Prod.snd).toFinset)

theorem pool_iff {x : P.PK} {y : BeeKEM.Sample U P} :
    x ∈ pool y ↔ ∃ i ∈ y.seen, ∃ a, (y.net.msg i).fresh = some (a,x) := by
  simp [pool,Option.map_eq_some_iff]

omit [DecidableEq U] in
theorem pub {i : Nat} {r : Query U} {v : Message U P} (made : Published i r v) :
    r.qtoop = some i := by
  cases v with
  | add | remove =>
    obtain ⟨_,rfl⟩ := made
    rfl
  | update =>
    obtain rfl := made
    rfl

theorem grow {a b : BeeKEM.Sample U P} {r : Query U} (ok : Keeps a b r) :
    ∃ x, pool b ⊆ insert x (pool a) := by
  let i := r.qtoop.getD 0
  refine ⟨((b.net.msg i).fresh.map Prod.snd).getD b.net.initial,?_⟩
  intro p hp
  obtain ⟨j,hj,u,eq⟩ := pool_iff.mp hp
  rcases ok j hj with ⟨old,same⟩|made
  · exact mem_insert_of_mem (pool_iff.mpr ⟨j,old,u,same.symm ▸ eq⟩)
  have he : i = j := by rw [show i = r.qtoop.getD 0 from rfl,pub made]; rfl
  exact mem_insert.mpr (.inl (by rw [he,eq]; rfl))

theorem archive (g : Group U P) (u : U) (k : Nat) {x : P.PK}
    (hx : x ∈ g.whole.net.archive (g.inbox u) u (.last k)) :
    x ∈ insert g.whole.net.initial (pool g.whole) := by
  obtain ⟨b,hb,hx⟩ := List.mem_filterMap.mp hx
  have mem := (mem_filter.mp (issued_of_kept hb)).1
  cases b with
  | zero =>
    rw [Network.personal] at hx
    split at hx
    · exact mem_insert.mpr (.inl (Option.some.inj hx).symm)
    contradiction
  | succ j =>
    have seen : j ∈ g.inbox u := by simpa using mem
    rw [Network.personal] at hx
    obtain ⟨⟨a,p⟩,fresh,h⟩ := Option.bind_eq_some_iff.mp hx
    split at h
    · obtain rfl := Option.some.inj h
      exact mem_insert_of_mem (pool_iff.mpr ⟨j,g.sub u seen,a,fresh⟩)
    contradiction

theorem snapshot (D : Data U Ω P n) (s : Live.State U Ω P) (k : Nat) (x : U) :
    ∃ p, ∀ y ∈ (D.snapshot s k x).held.map Prod.fst, y ∈ insert p (pool (D.sample s)) := by
  have pending : ∀ y ∈ (D.pending s.seed k x).map Prod.fst, y = D.initial s.seed x := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    have mem := List.mem_of_mem_take hv
    obtain rfl := List.mem_singleton.mp mem
    rfl
  change ∃ p, ∀ y ∈ (D.personalKeys s k x).map Prod.fst, _
  rw [Data.personalKeys]
  split
  · exact ⟨_,fun y h ↦ mem_insert.mpr (.inl (pending y h))⟩
  · rename_i g hg
    split
    · exact ⟨_,fun y h ↦ mem_insert.mpr (.inl (pending y h))⟩
    refine ⟨g.whole.net.initial,fun y h ↦ ?_⟩
    rw [Data.sample,hg]
    exact archive g x k (by simpa [Network.wallet,List.map_map,Function.comp_def] using h)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey
