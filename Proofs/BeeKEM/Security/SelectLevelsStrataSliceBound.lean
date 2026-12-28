module

public import Proofs.BeeKEM.Security.SelectLevelsStrataSlice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Origin Finset

variable {x : Draw P m q h} {v : BeeKEM.Sample (User m) P} {hh : 0 < h}
    {u : User m} {τ : Tape P} {c j d : Nat} {a : Address m q h} {p : P.PK}
    {s t : Security.Slot (User m)}

theorem weighted_peers {α : Type} [DecidableEq α] (F : P.PK → Finset α) (w : Nat)
    (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)
    (lt : j < (v.net.materialize (v.net.dag.past c)).depth)
    (cost : ∀ l ≤ j, ∀ p, Issued v l p → (F p).card * w ≤ 2^l) :
    (gather F (layerPeers (v.net.materialize (v.net.dag.past c)) u τ j)).card * w ≤ 2^j := by
  let G := fun p ↦ F p ×ˢ range w
  have eq (ps : List P.PK) : gather G ps = gather F ps ×ˢ range w := by
    ext e
    simp only [mem_gather,G,mem_product]
    exact ⟨fun ⟨p,h,a,b⟩ ↦ ⟨⟨p,h,a⟩,b⟩,fun ⟨⟨p,h,a⟩,b⟩ ↦ ⟨p,h,a,b⟩⟩
  have bound := peers_bound G (Nat.zero_le 1) mem sent lt (by
    intro l le p given
    simpa only [G,card_product,card_range,add_zero] using cost l le p given)
  rwa [eq,card_product,card_range,add_zero] at bound

variable (ok : Allocated hh x v) (inj : Function.Injective (table x))
include ok inj

theorem slice_step (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)
    (lt : j < (v.net.materialize (v.net.dag.past c)).depth) (below : d ≤ j) :
    let F := slice q hh v d
    (F (τ.key (j+1))).card ≤ (F (τ.key j)).card +
      (gather F (layerPeers (v.net.materialize (v.net.dag.past c)) u τ j)).card := by
  intro F
  refine (card_le_card ?_).trans (card_union_le ..)
  intro a ha
  obtain ⟨kind,z,t,dst,path,atZ⟩ := in_slice.mp ha
  rcases path.cases_tail with rfl|⟨s,prev,edge⟩
  · have eq := same_height ok inj (issued_key mem sent lt) dst
    rw [altitude_of_place atZ] at kind
    omega
  rcases inputs ok inj mem sent lt dst edge with seen|⟨r,peer,seen⟩
  · exact mem_union_left _ (in_slice.mpr ⟨kind,z,s,seen,prev,atZ⟩)
  exact mem_union_right _ ((mem_gather F).mpr
    ⟨r,peer,in_slice.mpr ⟨kind,z,s,seen,prev,atZ⟩⟩)

theorem slice_bound (d : Nat) (given : Issued v j p) :
    (slice q hh v d p).card * 2^d ≤ 2^j := by
  induction j using Nat.strong_induction_on generalizing p with
  | ind j ih =>
    rcases lt_trichotomy j d with lt | rfl | lt
    · rw [slice_below ok inj given lt,card_empty,zero_mul]
      exact Nat.zero_le _
    · rw [slice_self ok inj given,one_mul]
    cases j with
    | zero => exact (Nat.not_lt_zero d lt).elim
    | succ j =>
      obtain ⟨c,mem,u,τ,sent,inside,rfl⟩ := given.update
      have step := slice_step ok inj mem sent inside (Nat.le_of_lt_succ lt)
      have low := ih j (Nat.lt_succ_self _) (issued_key mem sent inside.le)
      have peers := weighted_peers (slice q hh v d) (2^d) mem sent inside
        (fun l le _ hp ↦ ih l (Nat.lt_succ_of_le le) hp)
      refine (Nat.mul_le_mul_right _ step).trans ?_
      rw [Nat.add_mul,pow_succ,Nat.mul_two]
      exact Nat.add_le_add low peers

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage
