module

public import Proofs.BeeKEM.Security.SelectLevelsCapacityInputs

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Origin Finset

variable {x : Draw P m q h} {v : BeeKEM.Sample (User m) P} {hh : 0 < h}
    {u : User m} {τ : Tape P} {c j d : Nat} {a : Address m q h} {p : P.PK}
    {s t : Security.Slot (User m)}

noncomputable def upstream (q : Nat) (hh : 0 < h) (v : BeeKEM.Sample (User m) P)
    (high : Bool) (p : P.PK) : Finset (Address m q h) := by
  classical
  exact univ.filter fun a ↦ decide (0 < altitude a) = high ∧
    ∃ s t, IssuedAt v.net v.ops v.seen p t ∧ Ancestor v.net v.ops v.seen s t ∧
      place q hh v.net s = some a

variable {high : Bool}

theorem in_upstream :
    a ∈ upstream q hh v high p ↔ decide (0 < altitude a) = high ∧
      ∃ s t, IssuedAt v.net v.ops v.seen p t ∧ Ancestor v.net v.ops v.seen s t ∧
        place q hh v.net s = some a := by
  classical
  simp only [upstream,mem_filter,mem_univ,true_and]

theorem root_covers (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)
    (reserved : Reserved hh v c a) :
    a ∈ upstream q hh v (decide (0 < altitude a))
      (τ.key (v.net.materialize (v.net.dag.past c)).depth) := by
  obtain ⟨s,path,atS⟩ := reserved
  exact in_upstream.mpr ⟨rfl,s,.layer c 0,⟨mem,(head_layer mem v.honest sent).1⟩,path,atS⟩

variable (ok : Allocated hh x v) (inj : Function.Injective (table x))

include ok inj

theorem upstream_zero (given : Issued v 0 p) (high : Bool) :
    (upstream q hh v high p).card + high.toNat ≤ 1 := by
  obtain ⟨s,src,zero⟩ := given
  obtain ⟨a,atS,_⟩ := ok.lookup src
  have sub : upstream q hh v high p ⊆ if high then ∅ else {a} := by
    intro b hb
    obtain ⟨kind,z,t,dst,path,atZ⟩ := in_upstream.mp hb
    have ht := same_height ok inj ⟨s,src,zero⟩ dst
    rcases path.cases_tail with rfl|⟨_,_,edge⟩
    · have eq := (same_place ok inj dst src).trans atS
      obtain rfl := Option.some.inj (atZ.symm.trans eq)
      rw [altitude_of_place atZ,ht] at kind
      simp [← kind]
    exact (Nat.not_lt_zero _ (edge.height.trans_eq ht)).elim
  have count := card_le_card sub
  cases high <;> simpa using count

theorem upstream_step (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)
    (lt : j < (v.net.materialize (v.net.dag.past c)).depth) (high : Bool) :
    let F := upstream q hh v high
    (F (τ.key (j+1))).card ≤ high.toNat + (F (τ.key j)).card +
      (gather F (layerPeers (v.net.materialize (v.net.dag.past c)) u τ j)).card := by
  intro F
  let ps := layerPeers (v.net.materialize (v.net.dag.past c)) u τ j
  let a := focus (m := m) (Repeated.slot q c) (⟨j+1,Nat.lt_of_le_of_lt lt (ok.row c mem u τ sent).1⟩ : Fin h)
  let seed : Finset (Address m q h) := if high then {a} else ∅
  have cost : seed.card = high.toNat := by cases high <;> simp [seed]
  have sub : F (τ.key (j+1)) ⊆ seed ∪ F (τ.key j) ∪ gather F ps := by
    intro b hb
    obtain ⟨kind,z,t,dst,path,atZ⟩ := in_upstream.mp hb
    rcases path.cases_tail with rfl|⟨s,prev,edge⟩
    · have eq := (same_place ok inj dst (issued_pathSlot v.honest mem sent lt)).trans
        (ok.path_place mem sent lt)
      have beq : b = a := Option.some.inj (atZ.symm.trans eq)
      refine mem_union_left _ (mem_union_left _ ?_)
      rw [beq] at kind ⊢
      simp [seed,← kind,a,focus,altitude]
    rcases inputs ok inj mem sent lt dst edge with seen|⟨r,peer,seen⟩
    · exact mem_union_left _ (mem_union_right _ (in_upstream.mpr ⟨kind,z,s,seen,prev,atZ⟩))
    exact mem_union_right _ ((mem_gather F).mpr
      ⟨r,peer,in_upstream.mpr ⟨kind,z,s,seen,prev,atZ⟩⟩)
  rw [← cost]
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right
    (card_union_le ..) _))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage
