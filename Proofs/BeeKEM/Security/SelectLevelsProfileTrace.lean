module

public import Proofs.BeeKEM.Security.SelectLevelsProfileOptimal
public import Proofs.BeeKEM.Security.GeneralHeaderAliases
public import Proofs.BeeKEM.Security.PhaseLearningColorSpread

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open IdealSecret SingleChallenge

variable {m q h n k d l : Nat} {i j : Slot q} {c : Address m q h} {M N : Profile m q}

open HeaderLog
open Common.Pack (Labeling)

namespace Evidence

variable {P : Suite} {L : Type} [DecidableEq L]
  {t : Transcript (User m)} {x : Draw P m q h} {v : BeeKEM.Sample (User m) P}
  {hh : 0 < h} {z : Tags L m q h} {read : L → P.PK} {op : Nat} {u : User m} {τ : Tape P}

def group (z : Tags L m q h) (p : L) : Finset (Address m q h) :=
  Finset.univ.filter fun a ↦ z a = p

theorem mem_group {p : L} : c ∈ group z p ↔ z c = p := by
  simp only [group,Finset.mem_filter,Finset.mem_univ,true_and]

def issued (t : Transcript (User m)) (i : Slot q) : Bool :=
  (Scan.updates t.log).any fun e ↦ decide (e.2 = i.val+1)

theorem issued_iff : issued t i = true ↔ IsUpdate t.log (i.val+1) := by
  rw [issued,List.any_eq_true]
  constructor
  · rintro ⟨⟨u,op⟩,mem,eq⟩
    have e : op = i.val+1 := of_decide_eq_true eq
    subst op
    exact ⟨u,Scan.mem_updates.mp mem⟩
  rintro ⟨u,up⟩
  exact ⟨⟨u,i.val+1⟩,Scan.mem_updates.mpr up,decide_eq_true rfl⟩

def view (k : Nat) (t : Transcript (User m)) (z : Tags L m q h) : Evidence m q h where
  initial x := Labeling.permitted (q := q) k t (.inl x)
  row i := Labeling.permitted k t (.inr i)
  inputs i := if issued t i then
    (peerRows z t.dag t.log (i.val+1)).map (List.map (group z)) else []

theorem wallet :
    M.leaves.OutsideWallet t.log k ↔
      (∀ x, M.initial x = true → (view k t z).initial x = true) ∧
      (∀ i, 0 < M.keep i → (view k t z).row i = true) := by
  rw [Labeling.wallet_iff_permitted]
  refine ⟨fun ok ↦ ⟨fun x ↦ ok (.inl x),
    fun i pos ↦ ok (.inr i) (decide_eq_true pos)⟩,?_⟩
  rintro ⟨init,row⟩ (x | j) yes
  · exact init _ yes
  exact row j (of_decide_eq_true yes)

theorem Valid.wallet_of_view (ok : (view k t z).Valid M) :
    M.leaves.OutsideWallet t.log k :=
  (wallet (z := z)).mpr ⟨ok.1,fun i ↦ (ok.2 i).1⟩

theorem read_group (sim : HeaderLog.Matches hh x v t.dag t.log z read) (p : L) :
    c ∈ group z p ↔ table x c = read p := by
  rw [mem_group,← sim.value]
  exact sim.inj.eq_iff.symm

omit [DecidableEq L] in
theorem issued_slot (sim : HeaderLog.Matches hh x v t.dag t.log z read)
    (mem : op ∈ v.seen) (sent : v.ops op = .update u τ) :
    issued t (Repeated.slot q op) = true := by
  rw [issued_iff,sim.allocated.bound.number mem]
  refine ⟨u,Roster.update_log.mp ((sim.log.records _ (sim.allocated.bound op mem).1 _).mpr
    ⟨mem,?_⟩)⟩
  rw [sent]
  rfl

theorem inputs_eq (sim : HeaderLog.Matches hh x v t.dag t.log z read)
    (mem : op ∈ v.seen) (sent : v.ops op = .update u τ) :
    (view k t z).inputs (Repeated.slot q op) =
      (peerRows z t.dag t.log op).map (List.map (group z)) := by
  simp only [view,issued_slot sim mem sent,↓reduceIte,sim.allocated.bound.number mem]

theorem depth_eq (sim : HeaderLog.Matches hh x v t.dag t.log z read)
    (mem : op ∈ v.seen) (sent : v.ops op = .update u τ) :
    ((view k t z).inputs (Repeated.slot q op)).length =
      (v.net.materialize (v.net.dag.past op)).depth := by
  rw [inputs_eq sim mem sent,List.length_map,sim.length mem sent]

theorem input_layer (sim : HeaderLog.Matches hh x v t.dag t.log z read)
    (mem : op ∈ v.seen) (sent : v.ops op = .update u τ)
    (lt : l < (v.net.materialize (v.net.dag.past op)).depth) :
    ((view k t z).inputs (Repeated.slot q op))[l]? =
      some ((layerPeers (v.net.materialize (v.net.dag.past op)) u τ l).map
        (HeaderLog.addresses (table x))) := by
  obtain ⟨ps,found,real⟩ := sim.layer mem sent lt
  have eq (p : L) : HeaderLog.addresses (table x) (read p) = group z p := by
    ext a
    simp only [HeaderLog.addresses,Finset.mem_filter,Finset.mem_univ,true_and,read_group sim]
  rw [inputs_eq sim mem sent,List.getElem?_map,found,Option.map_some,← real]
  simp only [List.map_map,Function.comp_def,eq]

end Evidence

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
