import Proofs.BeeKEM.Security.GeneralRosterLatest
import Proofs.BeeKEM.Security.SelectLevelsRecentLift
import Proofs.BeeKEM.Security.SelectLevelsCapacity
import Proofs.BeeKEM.Security.SelectLevelsReentryCurrent
import Proofs.BeeKEM.Security.GeneralRosterClosure
import Scratch.BeeKEMPPT.Research.global.ExposureSegment

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage.Occupied

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Origin Finset Timing

variable {P : Suite} {m q h : Nat} {hh : 0 < h}
  {v : BeeKEM.Sample (User m) P} {x : Draw P m q h}
  {t : Tree (User m) P} {p r : P.PK} {u : User m}

variable {b : Tree (User m) P} {path : List (List (Version P))}
  {s : View} {D : Finset (User m)} {c k : Nat} {qs : List (Query (User m))}

theorem sub_index (pos : t.Path b path) (idx : Indexed v.net v.seen b) :
    Indexed v.net v.seen t := by
  induction pos with
  | here => exact idx
  | left _ ih => exact ih idx.left
  | right _ ih => exact ih idx.right

theorem sub_levels (pos : t.Path b path) (issued : Security.Levels (Issued v) b) :
    Security.Levels (Issued v) t := by
  induction pos with
  | here => exact issued
  | left _ ih => exact ih issued.1
  | right _ ih => exact ih issued.2.1

theorem root_issued (lev : Security.Levels (Issued v) t) (key : t.root = some p) :
    Issued v t.depth p := by
  cases t with
  | leaf _ r => cases key; exact lev
  | node _ _ w =>
    match w with
    | [] | _ :: _ :: _ => contradiction
    | [z] => cases key; exact lev.2.2 z List.mem_cons_self
  | _ => contradiction

variable (alloc : Allocated hh x v) (inj : Function.Injective (table x))
include alloc inj

theorem current_path (idx : Indexed v.net v.seen t)
    (key : t.root = some p) (given : Issued v t.depth p) (leaf : t.key u = some r) :
    ∃ a ∈ upstream q hh v false p, table x a = r := by
  obtain ⟨z,hz,route⟩ := idx.up leaf
  rw [Tree.resolve_of_root key,List.mem_singleton] at hz
  subst z
  obtain ⟨b,dst,_⟩ := given
  obtain ⟨a,src,anc⟩ := TracePlan.route_lift alloc inj route dst
  obtain ⟨i,hi,own⟩ := idx.owner _ _ leaf
  have zero := same_height alloc inj (show Issued v 0 r from ⟨.person u i,⟨hi,own⟩,rfl⟩) src
  obtain ⟨w,where_,eq⟩ := alloc.lookup src
  exact ⟨w,in_upstream.mpr ⟨by rw [altitude_of_place where_,zero]; rfl,a,b,dst,anc,where_⟩,eq⟩

theorem protected_count {F : Finset (Address m q h)}
    (pos : t.Path (v.net.materialize s) path) (sub : s ⊆ v.seen)
    (key : t.root = some p) (charged : F ⊆ upstream q hh v false p)
    (live : ∀ u ∈ D, t.Member u)
    (off : ∀ u ∈ D, ∀ a ∈ F, t.key u ≠ some (table x a)) :
    F.card + D.card ≤ 2 ^ t.depth := by
  classical
  have idx := sub_index pos (materialize_indexed v.honest sub)
  have giv := root_issued (sub_levels pos ((issued_log v).materialize sub)) key
  let A := upstream q hh v false p
  have supply (u) (hu : u ∈ D) : ∃ a ∈ A \ F, t.key u = some (table x a) := by
    obtain ⟨r,hr⟩ := live _ hu
    obtain ⟨a,inside,eq⟩ := current_path alloc inj idx key giv hr
    have same : t.key u = some (table x a) := by rw [eq,hr]
    exact ⟨a,mem_sdiff.mpr ⟨inside,fun h ↦ off _ hu a h same⟩,same⟩
  choose! f mem eq using supply
  have count : D.card ≤ (A \ F).card := by
    apply Finset.card_le_card_of_injOn f mem
    intro i hi j hj he
    have hi' := eq _ hi
    rw [he] at hi'
    obtain ⟨k,hk,pi⟩ := idx.owner i _ hi'
    obtain ⟨l,hl,pj⟩ := idx.owner j _ (eq j hj)
    exact (TracePlan.separated_keys alloc inj).owner _ _ _ _ _ hk hl pi pj
  have limit : A.card ≤ 2 ^ t.depth := by simpa using upstream_bound alloc inj false giv
  have total : (A \ F).card + F.card = A.card := card_sdiff_add_card_eq_card charged
  omega

#print axioms protected_count

omit alloc inj in
theorem outer_key (pos : t.Path b path) (un : b.Unique) (leaf : t.key u = some r) :
    b.key u = some r := by
  induction pos with
  | here => exact leaf
  | left _ ih => simp [Tree.key,ih un.1]
  | right _ ih =>
    have inside := ih un.2.1
    have gone := (un.2.2 u).resolve_right (by simp [inside])
    simp [Tree.key,gone,inside]

def PositivePath (v : BeeKEM.Sample (User m) P) (x : Draw P m q h) (hh : 0 < h)
    (qs : List (Query (User m))) (k : Nat) (p : P.PK) (a : Address m q h) : Prop :=
  ∃ u e L, e ∈ v.seen ∧ Query.update u e ∈ qs ∧ a = personal q hh u (some e) ∧
    Query.compromise u L ∈ qs ∧ e ∈ L ∧ Scan.issuedAfter qs L u e < k ∧
    Route (broadcasts v.net v.seen) (table x a) p

noncomputable def paid (v : BeeKEM.Sample (User m) P) (x : Draw P m q h) (hh : 0 < h)
    (qs : List (Query (User m))) (k : Nat) (p : P.PK) : Finset (Address m q h) := by
  classical
  exact univ.filter (PositivePath v x hh qs k p)

omit alloc inj in
theorem mem_paid {a : Address m q h} :
    a ∈ paid v x hh qs k p ↔ PositivePath v x hh qs k p a := by
  classical
  simp only [paid,mem_filter,mem_univ,true_and]

theorem paid_sub (log : Roster.Aligned v v.net.dag qs) (given : Issued v t.depth p) :
    paid v x hh qs k p ⊆ upstream q hh v false p := by
  intro a ha
  obtain ⟨w,e,_,em,up,rfl,_,_,_,route⟩ := mem_paid.mp ha
  have rot := (log.rotate_iff em).mp up
  have idx : e+1 ∈ v.net.issued v.seen w := issued_succ_iff.mpr ⟨em,.inr rot⟩
  obtain ⟨r,pr⟩ : ∃ r, v.net.personal w (e+1) = some r := by
    cases msg : v.net.msg e <;> simp [msg,Message.Rotates,Network.personal,Message.fresh] at rot ⊢
    exact rot.symm
  have eq : Archive.entry v.net (e+1) = some e := by
    cases msg : v.net.msg e <;> simp [msg,Message.Rotates,Archive.entry,Network.isUpdate] at rot ⊢
  have same := alloc.leaf _ _ _ idx pr
  rw [eq] at same
  rw [← same] at route
  obtain ⟨j,dst,_⟩ := given
  obtain ⟨i,src,anc⟩ := TracePlan.route_lift alloc inj route dst
  have issued : IssuedAt v.net v.ops v.seen r (.person w (e+1)) := ⟨idx,pr⟩
  exact in_upstream.mpr ⟨rfl,i,j,dst,anc,by rw [same_place alloc inj src issued,place,eq]⟩

variable {B : User m → Nat}

def BeforeBound (g : DAG) (qs : List (Query (User m))) (c : Nat) (B : User m → Nat) : Prop :=
  ∀ u w l back cut, AtLeak g qs u w l back cut → IsUpdate back c →
    counter qs w u < counter qs (g.atEvent c) u → counter qs w u ≤ B u

theorem avoid (log : Roster.Aligned v v.net.dag qs) (entry : EntryLog v.net.dag qs)
    (clock : Timeline v.net.dag qs) (safe : BeePred v.net.dag k qs)
    (pt : Checkpoint qs c) (hc : c ∈ v.seen) (limit : BeforeBound v.net.dag qs c B)
    (incl : s ⊆ v.net.dag.atEvent c)
    (pos : t.Path (v.net.materialize s) path)
    (guarded : counter qs s u = 0 ∨ B u < counter qs s u)
    (a : Address m q h) (ha : a ∈ paid v x hh qs k p) :
    t.key u ≠ some (table x a) := by
  intro leaf
  obtain ⟨w,e,L,em,up,rfl,leak,seen,small,_⟩ := mem_paid.mp ha
  have sub := incl.trans (v.net.dag.event_subset v.closed hc)
  have outer := outer_key pos (materialize_indexed v.honest sub).unique leaf
  obtain ⟨idx,issued,eq,label⟩ := (log.replay_tied hc sub).label outer
  have all := issued_subset v.net u sub issued
  have used : Archive.Used v w (some e) := ⟨em,(log.rotate_iff em).mp up⟩
  obtain ⟨rfl,he⟩ := alloc.bound.injective hh (used_of_issued all) used
    (inj (alloc.leaf _ _ _ all eq).symm)
  obtain rfl := Archive.entry_some he
  have here := (issued_succ_iff.mp issued).1
  have later := log.replay_latest c sub u _ label
  have rank : counter qs s u ≤ counter qs (v.net.dag.atEvent e) u := by
    rw [counter_eq,counter_eq]
    apply card_le_card
    intro j hj
    obtain ⟨mem,rot⟩ := mem_rotations.mp hj
    have le := Nat.le_of_succ_le_succ (later j mem ((log.rotate_iff (sub mem)).mp rot))
    exact mem_rotations.mpr ⟨entry.prefix (entry.toActual.event (log.positive _ em) ⟨u,up⟩)
      (mem_insert_self ..) up (log.positive _ (sub mem)) rot le,rot⟩
  have high := guarded.resolve_left ((counter_pos.mpr ⟨e,here,up⟩).ne')
  exact small.not_ge (Exposure.target_band clock entry safe pt (limit u)
    (incl here) up (high.trans_le rank) L leak seen)

#print axioms avoid

theorem band_count (log : Roster.Aligned v v.net.dag qs) (entry : EntryLog v.net.dag qs)
    (clock : Timeline v.net.dag qs) (safe : BeePred v.net.dag k qs)
    (pt : Checkpoint qs c) (hc : c ∈ v.seen) (limit : BeforeBound v.net.dag qs c B)
    (incl : s ⊆ v.net.dag.atEvent c)
    (pos : t.Path (v.net.materialize s) path) (key : t.root = some p)
    (live : ∀ u ∈ D, t.Member u)
    (guarded : ∀ u ∈ D, counter qs s u = 0 ∨ B u < counter qs s u) :
    (paid v x hh qs k p).card + D.card ≤ 2 ^ t.depth := by
  have sub := incl.trans (v.net.dag.event_subset v.closed hc)
  have given := root_issued (sub_levels pos ((issued_log v).materialize sub)) key
  exact protected_count alloc inj pos sub key (paid_sub alloc inj log given) live
    (fun _ hu ↦ avoid alloc inj log entry clock safe pt hc limit incl pos (guarded _ hu))

theorem full_block (log : Roster.Aligned v v.net.dag qs) (entry : EntryLog v.net.dag qs)
    (clock : Timeline v.net.dag qs) (safe : BeePred v.net.dag k qs)
    (pt : Checkpoint qs c) (hc : c ∈ v.seen) (limit : BeforeBound v.net.dag qs c B)
    (incl : s ⊆ v.net.dag.atEvent c)
    (pos : t.Path (v.net.materialize s) path) (key : t.root = some p)
    (live : ∀ u ∈ D, t.Member u)
    (guarded : ∀ u ∈ D, counter qs s u = 0 ∨ B u < counter qs s u)
    (full : D.card = 2 ^ t.depth) :
    ∀ a, ¬ PositivePath v x hh qs k p a := by
  have count := band_count alloc inj log entry clock safe pt hc limit incl pos key live guarded
  intro a hit
  have pos := card_pos.mpr (show (paid v x hh qs k p).Nonempty from ⟨_,mem_paid.mpr hit⟩)
  omega

#print axioms band_count
#print axioms full_block

theorem rotation_below {e i d : Nat} (mem : i ∈ v.seen) (layer : Layer v.net i d p)
    (seen : e ∈ v.seen) (rot : (v.net.msg e).Rotates u)
    (path : Route (broadcasts v.net v.seen) (table x (personal q hh u (some e))) p) :
    e ∈ v.net.dag.atEvent i := by
  have idx : e+1 ∈ v.net.issued v.seen u := issued_succ_iff.mpr ⟨seen,.inr rot⟩
  obtain ⟨r,pr⟩ : ∃ r, v.net.personal u (e+1) = some r := by
    cases msg : v.net.msg e <;> simp [msg,Message.Rotates,Network.personal,Message.fresh] at rot ⊢
    exact rot.symm
  have eq : Archive.entry v.net (e+1) = some e := by
    cases msg : v.net.msg e <;> simp [msg,Message.Rotates,Archive.entry,Network.isUpdate] at rot ⊢
  have same := alloc.leaf _ _ _ idx pr
  rw [eq] at same
  rw [← same] at path
  have dst : IssuedAt v.net v.ops v.seen p (.layer i d) := ⟨mem,layer⟩
  have src : IssuedAt v.net v.ops v.seen r (.person u (e+1)) := ⟨idx,pr⟩
  obtain ⟨w,hw,reach⟩ := TracePlan.route_lift alloc inj path dst
  have stop : IssuedAt v.net v.ops (v.net.dag.atEvent i) p (.layer i d) :=
    ⟨mem_insert_self ..,layer⟩
  have cl := v.net.dag.event_closed i
  have sub := v.net.dag.event_subset v.closed mem
  have hon : v.net.Honest v.keys v.ops (v.net.dag.atEvent i) := fun j hj ↦ v.honest _ (sub hj)
  obtain ⟨_,here,_⟩ := (reach.restrict cl hon stop).route cl hon stop
  cases w with
  | layer => cases TracePlan.layer_unique alloc inj hw src
  | spare => cases TracePlan.spare_unique alloc inj hw src
  | person y l =>
    have he := (alloc.bound.injective hh (used_of_issued hw.1) (used_of_issued idx)
      (inj ((alloc.leaf _ _ _ hw.1 hw.2).symm.trans (alloc.leaf _ _ _ idx pr)))).2
    rw [eq] at he
    obtain rfl := Archive.entry_some he
    exact (issued_succ_iff.mp here.1).1

#print axioms rotation_below

theorem target_count (log : Roster.Aligned v v.net.dag qs) (entry : EntryLog v.net.dag qs)
    (clock : Timeline v.net.dag qs) (safe : BeePred v.net.dag k qs)
    (pt : Checkpoint qs c) (hc : c ∈ v.seen)
    (pos : t.Path (v.net.materialize (v.net.dag.atEvent c)) path)
    (key : t.root = some p) (live : ∀ u ∈ D, t.Member u) :
    (paid v x hh qs k p).card + D.card ≤ 2 ^ t.depth := by
  let B (u : User m) := counter qs (v.net.dag.atEvent c) u - 1
  have limit : BeforeBound v.net.dag qs c B := by
    intro u w _ _ _ _ _ lt
    unfold B
    omega
  apply band_count alloc inj log entry clock safe pt hc limit (Finset.Subset.refl _) pos key live
  intro u _
  unfold B
  omega

#print axioms target_count

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage.Occupied
