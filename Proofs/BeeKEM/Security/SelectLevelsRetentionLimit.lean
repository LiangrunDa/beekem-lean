module

public import Proofs.BeeKEM.Security.SelectLevelsRetentionOptimal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (different edits Near pending)
open TracePlan (required Contains extract)
open Cover (touched)

variable {t : Transcript (User m)} {i j : Slot q} {a b u : Coord m q}
    {c : Seed m q h} {M N : Profile m q} {k R W : Nat} {hh : 0 < h}
    {L J : Finset (Coord m q)}

open Pairing (Matching)

def candidates (T : Finset (Coord m q)) (R : Nat) :=
  ((T ×ˢ T).powersetCard (R+1)).filter fun G ↦
    (G.image Prod.fst).card = G.card ∧ (G.image Prod.snd).card = G.card

variable {G : Finset (Coord m q × Coord m q)} {p : Coord m q → Coord m q → Prop}

theorem candidate_iff :
    G ∈ candidates L R ∧ (∀ e ∈ G, p e.1 e.2) ↔ Matching p L G ∧ G.card = R+1 := by
  rw [candidates,mem_filter,mem_powersetCard,card_image_iff,card_image_iff]
  constructor
  · rintro ⟨⟨⟨sub,size⟩,left,right⟩,edges⟩
    exact ⟨⟨left,right,fun e mem ↦ ⟨(mem_product.mp (sub mem)).1,
      (mem_product.mp (sub mem)).2,edges e mem⟩⟩,size⟩
  rintro ⟨g,size⟩
  exact ⟨⟨⟨fun e mem ↦ mem_product.mpr ⟨(g.edges e mem).1,(g.edges e mem).2.1⟩,size⟩,
    g.left,g.right⟩,fun e mem ↦ (g.edges e mem).2.2⟩

def limit (hh : 0 < h) (R : Nat) (i : Slot q) (t : Transcript (User m)) (c : Seed m q h) :=
  (candidates (touched i t.log) R).inf fun G ↦ G.sup fun e ↦ conflict hh i t c e.1 e.2

theorem positive (pos : 0 < k) : (⊥ : WithTop Nat) < (k : WithTop Nat) :=
  WithTop.coe_lt_coe.mpr pos

theorem limit_lt (hh : 0 < h) (pos : 0 < k) :
    limit hh R i t c < (k : WithTop Nat) ↔ Over k R i t c := by
  simp only [limit,Finset.inf_lt_iff,Finset.sup_lt_iff (positive pos),conflict_lt hh pos,Over]
  exact exists_congr fun _ ↦ candidate_iff

theorem limit_le (hh : 0 < h) (pos : 0 < k) :
    (k : WithTop Nat) ≤ limit hh R i t c ↔ ¬ Over k R i t c := by
  rw [← limit_lt hh pos,not_lt]

theorem impossible_large (hh : 0 < h) (small : (touched i t.log).card ≤ R) :
    limit hh R i t c = ⊤ := by
  have none : candidates (touched i t.log) R = ∅ := by
    apply eq_empty_of_forall_notMem
    intro G mem
    obtain ⟨g,eq⟩ := (candidate_iff (p := fun _ _ ↦ True)).mp ⟨mem,fun _ _ ↦ trivial⟩
    exact Nat.not_succ_le_self _ (eq.ge.trans (g.size.trans small))
  rw [limit,none,inf_empty]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention
