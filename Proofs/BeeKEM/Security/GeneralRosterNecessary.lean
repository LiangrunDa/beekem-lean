module

public import Proofs.BeeKEM.Security.GeneralRosterClosure
public import Proofs.BeeKEM.Security.GeneralRosterSources

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

variable {P : Suite} {m q h op : Nat} {M : Mask m q} {hh : 0 < h}
  {x : Draw P m q h} {v : BeeKEM.Sample (User m) P}
  {i j : Slot q} {u b : User m} {τ : Tape P} {p : P.PK}

def Mask.MarkedAt (M : Mask m q) (tab : Table P m q h) (i : Slot q) (p : P.PK) : Prop :=
  ∃ a, old i a ∧ M.mark a = true ∧ tab a = p

def Mask.Compatible (M : Mask m q) (tab : Table P m q h) : Prop :=
  ∀ i, M.row i = true → ∀ a, old i a → M.MarkedAt tab i (tab a) → M.mark a = true

theorem Mask.Compatible.of_injective {tab : Table P m q h} (inj : Function.Injective tab) :
    M.Compatible tab := by
  rintro _ _ a _ ⟨d, _, marked, eq⟩
  exact inj eq ▸ marked

theorem Mask.MarkedAt.mono {tab : Table P m q h} (hit : M.MarkedAt tab i p)
    (lt : i < j) : M.MarkedAt tab j p := by
  obtain ⟨a, valid, mark, eq⟩ := hit
  refine ⟨a, ?_, mark, eq⟩
  rcases a with _ | _ | ⟨k,l⟩
  · trivial
  · trivial
  · exact Fin.lt_trans valid lt

theorem Mask.Sources.recipients (src : M.Sources x v) (ok : Origin.Allocated hh x v)
    (agree : M.Compatible (table x)) (mem : op ∈ v.seen)
    (selected : M.row (Repeated.slot q op) = true) :
    ∀ r ∈ broadcasts v.net (v.net.dag.past op),
      M.MarkedAt (table x) (Repeated.slot q op) r.pk →
      ∀ k ∈ r.recipients, M.MarkedAt (table x) (Repeated.slot q op) k := by
  intro r known cover k used
  obtain ⟨e, he, hm⟩ := mem_broadcasts.mp known
  have present := v.closed _ mem he
  have before := ok.bound.before present mem (v.net.dag.ranked he)
  rw [(v.honest e present).2] at hm
  cases act : v.ops e with
  | update a σ =>
    rw [act, Action.send, Message.versions] at hm
    obtain ⟨l, atLayer⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr hm)
    have lt := (List.getElem?_eq_some_iff.mp atLayer).choose
    have perfect := (materialize_fits v.net (v.net.dag.past e)).perfect
    rw [List.length_reverse, Tree.plan_length perfect] at lt
    obtain rfl := Option.some.inj (atLayer.symm.trans (plan_layer perfect v.keys a σ lt))
    obtain ⟨height, eq⟩ := ok.row e present a σ act
    have small : l + 1 < h := Nat.lt_of_le_of_lt lt height
    have mark : M.row (Repeated.slot q e) = true := by
      apply agree _ selected (focus (Repeated.slot q e) ⟨l+1, small⟩) before
      simpa only [Version.wrap, eq, tape, dite_eq_left small] using cover
    rw [Version.recipients, List.mem_cons] at used
    rcases used with rfl | peer
    · have sub := lt.trans height
      exact ⟨focus (Repeated.slot q e) ⟨l,sub⟩, before, mark,
        by simp only [Version.wrap, eq, tape, dite_eq_left sub]⟩
    · exact Mask.MarkedAt.mono (src e present a σ act mark l lt k
        (by simpa [Version.wrap, Function.comp_def] using peer)) before
  | _ => simp [act, Action.send, Message.versions] at hm

theorem Mask.Sources.leaf (src : M.Sources x v) (ok : Origin.Allocated hh x v)
    (agree : M.Compatible (table x)) (mem : op ∈ v.seen)
    (sent : v.ops op = .update u τ) (selected : M.row (Repeated.slot q op) = true)
    (other : b ≠ u)
    (leaf : (v.net.materialize (v.net.dag.past op)).key b = some p) :
    M.MarkedAt (table x) (Repeated.slot q op) p := by
  have pub : v.net.Honest v.keys v.ops (v.net.dag.past op) :=
    fun i hi ↦ v.honest i (v.closed _ mem hi)
  have cov := (materialize_indexed pub (Finset.Subset.refl _)).covered
  have sender := (v.honest _ mem).1
  rw [sent, Action.Enabled] at sender
  exact cov.leaf_of_peers (materialize_fits _ _).perfect
    (src.recipients ok agree mem selected) (src _ mem _ _ sent selected) sender other leaf

end Proofs.BeeKEM.Security.Live.Wide.Select
