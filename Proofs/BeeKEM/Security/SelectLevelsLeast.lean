module

public import Proofs.BeeKEM.Security.SelectLevelsLineage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

def Profile.Compatible (M : Profile m q) (tab : Table P m q h) : Prop :=
  ∀ i, 1 < M.keep i → ∀ a b, old i a → old i b →
    tab a = tab b → M.mark a = true → M.mark b = true

theorem Profile.Compatible.of_injective {M : Profile m q} {tab : Table P m q h}
    (inj : Function.Injective tab) : M.Compatible tab :=
  fun _ _ _ _ _ _ eq hit ↦ inj eq ▸ hit

namespace Lineage

open Origin

variable {x : Draw P m q h} {v : BeeKEM.Sample (User m) P} {hh : 0 < h}
    {u : User m} {τ : Tape P} {c : Nat} {a : Address m q h} {i : Slot q}
    (ok : Allocated hh x v) (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)

variable {M : Profile m q} (src : M.Sources x v) (agree : M.Compatible (table x))

include ok src agree in
theorem step {b d : Security.Slot (User m)} (edge : Dependency v.net v.ops v.seen b d)
    (parent : ∀ dst, place q hh v.net d = some dst → M.mark dst = true)
    (dst : Address m q h) (atDst : place q hh v.net b = some dst) : M.mark dst = true := by
  obtain ⟨op,inside,z,σ,up,j,lt,rfl,input⟩ := edge
  have active : j+1 < M.keep (Repeated.slot q op) :=
    of_decide_eq_true (parent _ (ok.path_place inside up lt))
  rcases input with rfl | ⟨p,hp,origin,_⟩
  · obtain rfl := Option.some.inj (atDst.symm.trans (ok.path_place inside up lt.le))
    exact decide_eq_true (Nat.lt_of_succ_lt active)
  obtain ⟨other,prev,marked,pk⟩ := src op inside z σ up j lt active p hp
  obtain ⟨a,eq,value⟩ := ok.lookup (origin.issued v.closed inside up lt)
  obtain rfl := Option.some.inj (eq.symm.trans atDst)
  exact agree _ (by omega) _ _ prev (ok.old_peer inside origin eq)
    (pk.trans value.symm) marked

include ok mem sent src agree

theorem needed (high : (v.net.materialize (v.net.dag.past c)).depth <
    M.keep (Repeated.slot q c)) (saved : Reserved hh v c a) : M.mark a = true := by
  obtain ⟨b,path,whereAt⟩ := saved
  suffices all : ∀ dst, place q hh v.net b = some dst → M.mark dst = true from all _ whereAt
  clear whereAt
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro dst eq
    have height := (ok.row c mem u τ sent).1
    rw [place, Nat.sub_zero, dite_eq_left height] at eq
    obtain rfl := Option.some.inj eq
    exact decide_eq_true high
  | head edge _ ih => exact step ok src agree edge ih

theorem least (deep : h ≤ M.keep (Repeated.slot q c)) :
    (∀ b, (plan q hh v c).initial b = true → M.initial b = true) ∧
      ∀ j, (plan q hh v c).keep j ≤ M.keep j := by
  have high := ((ok.row c mem u τ sent).1.trans_le deep)
  constructor
  · intro b on
    apply needed (a := init b) ok mem sent src agree high
    simpa only [plan,decide_eq_true_eq] using on
  intro j
  simp only [plan]
  split
  · rename_i eq
    exact eq ▸ deep
  refine Finset.sup_le fun l hit ↦ ?_
  exact of_decide_eq_true (needed ok mem sent src agree high (mem_levels.mp hit))

theorem wallet {qs : List (Query (User m))} {k : Nat} (deep : h ≤ M.keep (Repeated.slot q c))
    (free : M.leaves.OutsideWallet qs k) : (plan q hh v c).leaves.OutsideWallet qs k := by
  obtain ⟨init,rows⟩ := least ok mem sent src agree deep
  exact free.down init fun j on ↦
    decide_eq_true ((of_decide_eq_true on : 0 < (plan q hh v c).keep j).trans_le (rows j))

end Lineage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
