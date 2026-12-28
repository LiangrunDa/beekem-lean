import Scratch.BeeKEMPPT.Research.lineage.OccupiedBand
import Proofs.BeeKEM.Security.GeneralErasure
import Proofs.BeeKEM.Security.GeneralOrder
import Proofs.BeeKEM.Security.SelectLevelsFoldDuoObserve

namespace Proofs.BeeKEM.Security.StableSeat

open Finset Proximity
variable {U : Type} {P : Suite} {x y : U} {z : Nat → Bool}
    {a b t : Tree U P} {p : P.PK}

def Walk (x : U) (z : Nat → Bool) : Tree U P → Prop
  | .leaf y _ => x = y
  | .node l r _ => if z l.depth then Walk x z r else Walk x z l
  | _ => False

def At (x : U) (z : Nat → Bool) (t : Tree U P) :=
  Walk x z t ∧ ∀ j, t.depth ≤ j → z j = false

theorem same (eq : skeleton p t = skeleton p a) : At x z t ↔ At x z a := by
  have trim (b : Tree U P) : Walk x z (skeleton p b) ↔ Walk x z b := by
    induction b <;> simp_all [skeleton,Walk]
  simp only [At,← trim t,← trim a,← skeleton.depth p t,← skeleton.depth p a,eq]

theorem grow : At x z t.grow ↔ At x z t := by
  have vac (d : Nat) : ¬ Walk x z (Tree.vacant (P := P) d) := by
    induction d <;> simp_all [Tree.vacant,Walk]
  rw [Tree.grow]
  split
  · rfl
  simp only [At,Walk,Tree.depth]
  by_cases right : z t.depth = true
  · simp [right,vac]
    exact fun _ ↦ ⟨_, le_rfl, right⟩
  rw [ite_eq_right right]
  exact and_congr_right fun _ ↦ ⟨fun h j le ↦ le.eq_or_lt.elim
    (fun eq ↦ eq ▸ Bool.eq_false_iff.mpr right) (fun lt ↦ h _ lt),fun h j le ↦ h j (by omega)⟩

theorem fill (ne : x ≠ y) : At x z (t.fill y p) ↔ At x z t := by
  have walk : Walk x z (t.fill y p) ↔ Walk x z t := by
    induction t with
    | node l r _ il ir =>
      rw [Tree.fill]
      split_ifs <;> simp [Walk,Tree.depth_fill,il,ir]
    | _ => simp [Tree.fill,Walk,ne]
  simp only [At,Tree.depth_fill,walk]

variable [DecidableEq U]

theorem drop (ne : x ≠ y) : At x z (t.removeMember y) ↔ At x z t := by
  have walk : Walk x z (t.removeMember y) ↔ Walk x z t := by
    induction t with
    | node l r _ il ir =>
      rw [Tree.removeMember]
      split <;> simp [Walk,Tree.depth_remove,il,ir]
    | leaf =>
      rw [Tree.removeMember]
      split <;> simp_all [Walk]
    | _ => rfl
  simp only [At,Tree.depth_remove,walk]

variable {ms : List (Message U P)} {N : Network U P} {all S B J : View}
    {K : Keys P} {ops : Nat → Action U P}

theorem one {m : Message U P} (fix : Fixed x m) :
    At x z (Batch.applyOne t m) ↔ At x z t := by
  cases m with
  | add => rw [Batch.applyOne]; split <;> simp [Tree.addMember,grow,fill fix.1]
  | remove => exact drop fix.2
  | update _ path _ => exact same (skeleton.splice path.personal _ _ _ _)

theorem pass (fix : ∀ m ∈ ms, Fixed x m) : At x z (Batch.pass t ms) ↔ At x z t := by
  induction ms generalizing t with
  | nil => rfl
  | cons m ms ih =>
    exact (ih (t := Batch.applyOne t m) (fun a ha ↦ fix _ (List.mem_cons_of_mem _ ha))).trans
      (one (fix m List.mem_cons_self))

theorem merge {n : Nat} (fit : Fits t n) (k : P.PK) (fix : ∀ m ∈ ms, Fixed x m) :
    At x z (Batch.merge t ms) ↔ At x z t := by
  have blank (ys : List U) (b : Tree U P) (away : x ∉ ys) :
      At x z (Batch.reblank b ys) ↔ At x z b := by
    induction ys generalizing b with
    | nil => rfl
    | cons y ys ih =>
      obtain ⟨ne,rest⟩ := not_or.mp (mt List.mem_cons.mpr away)
      exact (ih (b.removeMember y) rest).trans (drop ne)
  have away : x ∉ ms.filterMap Message.removed := by
    intro h
    obtain ⟨m,hm,bad⟩ := Batch.out_iff.mp h
    exact (fix m hm).2 bad
  unfold Batch.merge
  dsimp only
  exact (same (skeleton.finish k ((((fit.pass ms).reorder _).reblank _).space))).trans
    ((blank _ _ away).trans ((same (skeleton.reorder k _ _)).trans (pass fix)))

theorem through (hon : N.Honest K ops all) (inc : S ⊆ all) (bar : Barrier N.dag B S)
    (fix : ∀ i ∈ S \ B, Fixed x (N.msg i)) :
    At x z (N.materialize S) ↔ At x z (N.materialize B) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases eq : S = B
    · rw [eq]
    have hs : S.Nonempty := (Finset.sdiff_nonempty.mpr
      (show ¬ S ⊆ B from fun le ↦ eq (Finset.Subset.antisymm le bar.sub))).mono Finset.sdiff_subset
    have lt := N.dag.prior_lt hs
    refine Iff.trans ?_ (ih _ lt (lt.1.trans inc) (bar.restrict (bar.le_prior eq) lt.1)
      (fun i hi ↦ fix _ (sdiff_subset_sdiff_left B lt.1 hi)))
    rw [Network.materialize,dite_eq_left hs]
    dsimp only
    split
    · rename_i he
      have m := S.max'_mem hs
      have fx : Fixed x (N.msg (S.max' hs)) :=
        fix _ (bar.batch_sub eq (by rw [congrArg N.dag.batch he,N.dag.batch_event];simp))
      obtain ⟨enabled,send⟩ := hon _ (inc m)
      have cut := (congrArg N.dag.prior he).trans (N.dag.prior_event _)
      rw [cut,send,Action.apply_send,← Action.applyOne_send (materialize_fits _ _).perfect enabled,
        ← send]
      exact one fx
    · apply merge (materialize_fits _ _) N.initial
      intro msg hm
      obtain ⟨i,hi,rfl⟩ := N.mem_payload.mp hm
      exact fix _ (bar.batch_sub eq hi)

variable {path : List (List (Version P))} {M : Finset U} {w : List (Version P)}

theorem subclear (pos : t.Path b path) (same : sweep M b = b) :
    sweep M t = t := by
  induction pos with
  | here => exact same
  | left _ ih =>
    rw [sweep] at same
    exact ih (Tree.node.inj same).1
  | right _ ih =>
    rw [sweep] at same
    exact ih (Tree.node.inj same).2.1

theorem swept (uniq : (Batch.pass t ms).Unique) :
    sweep (addedUsers ms) (Batch.merge t ms) = Batch.merge t ms := by
  have finish (a : Tree U P) : sweep (addedUsers ms) (Batch.finish a) =
      Batch.finish (sweep (addedUsers ms) a) := by
    match a with
    | .leaf .. | .tomb .. | .empty => simp [sweep,Batch.finish,Tree.createGroup]
    | .node l r vs =>
      cases vs with
      | nil => simp [Batch.finish,sweep]
      | cons v vs =>
        cases vs <;> simp only [Batch.finish,sweep] <;> split_ifs <;> rfl
  rw [sweep.merge uniq,finish,sweep.reblank,sweep.compose,union_self]

theorem fixed_at (uniq : (Batch.pass t ms).Unique)
    (pos : (a.node b w).Path (Batch.merge t ms) path) (root : (a.node b w).root = some p)
    (live : (a.node b w).key x ≠ none) : ∀ m ∈ ms, Fixed x m := by
  intro m hm
  constructor
  · intro inv
    have mem := mem_addedUsers.mpr (show ∃ e ∈ ms, e.Adds x from ⟨m,hm,inv⟩)
    have eq := subclear pos (swept uniq)
    rw [sweep.of_marked (marked.of_key mem live)] at eq
    rw [← eq] at root
    contradiction
  · intro rem
    have gone : (Batch.merge t ms).key x = none := by
      rw [Batch.key_merge,ite_eq_left (Batch.out_iff.mpr ⟨m,hm,rem⟩)]
    apply live
    clear root
    generalize Batch.merge t ms = y at pos gone
    induction pos with
    | here => exact gone
    | left _ ih => exact ih (Tree.none_children gone).1
    | right _ ih => exact ih (Tree.none_children gone).2

#print axioms through
#print axioms fixed_at

theorem live (walk : Walk x z t) : t.key x ≠ none := by
  induction t with
  | node l r _ il ir =>
    intro gone
    have both := Tree.none_children gone
    rw [Walk] at walk
    split at walk
    · exact ir walk both.2
    · exact il walk both.1
  | leaf => simp only [Walk] at walk; simp [Tree.key,walk]
  | _ => contradiction

theorem old (hon : N.Honest K ops all) (inc : S ⊆ all) (bar : Barrier N.dag B S)
    (none : ∀ i ∈ S \ B, (N.msg i).fresh ≠ some (x,p))
    (key : (N.materialize S).key x = some p) : (N.materialize B).key x = some p := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases eq : S = B
    · exact eq ▸ key
    have hs : S.Nonempty := (Finset.sdiff_nonempty.mpr
      (show ¬ S ⊆ B from fun le ↦ eq (Finset.Subset.antisymm le bar.sub))).mono Finset.sdiff_subset
    have lt := N.dag.prior_lt hs
    apply ih _ lt (lt.1.trans inc) (bar.restrict (bar.le_prior eq) lt.1)
      (fun i hi ↦ none _ (sdiff_subset_sdiff_left B lt.1 hi))
    rw [Network.materialize,dite_eq_left hs] at key
    dsimp only at key
    split at key
    · rename_i he
      obtain ⟨enabled,send⟩ := hon _ (inc (S.max'_mem hs))
      have cut := (congrArg N.dag.prior he).trans (N.dag.prior_event _)
      rw [cut,send,← Action.one_eq enabled,← send,← cut] at key
      exact (Batch.one_key key).resolve_right (none _ (bar.batch_sub eq (by
        rw [congrArg N.dag.batch he,N.dag.batch_event];simp)))
    · apply (Batch.key_origin key).resolve_right
      rintro ⟨m,hm,out⟩
      obtain ⟨i,hi,rfl⟩ := N.mem_payload.mp hm
      exact none i (bar.batch_sub eq hi) out

open Live Live.Wide Live.Wide.Origin Live.Wide.Select.Levels.Lineage

variable {m q h d i : Nat} {hh : 0 < h} {v : BeeKEM.Sample (User m) P}
    {seed : Draw P m q h} {u : User m} {r : P.PK}

theorem to_birth (ok : Allocated hh seed v) (inj : Function.Injective (table seed))
    {l f : Tree (User m) P} (inc : S ⊆ v.seen) (closed : v.net.dag.Closed S)
    (fork : v.net.dag.Fork S) (issued : i ∈ v.net.dag.batch S) (layer : Layer v.net i d p)
    (pos : (l.node f w).Path (v.net.materialize S) path) (root : (l.node f w).root = some p)
    (leaf : (l.node f w).key u = some r) (seat : At u z (v.net.materialize S)) :
    At u z (v.net.materialize (v.net.dag.atEvent i)) ∧
      (v.net.materialize (v.net.dag.atEvent i)).key u = some r := by
  classical
  let g := v.net.dag
  let base := g.prior S
  let C := g.atEvent i
  have hi := g.batch_sub S issued
  have sub : C ⊆ S := g.event_subset closed hi
  have bar : Barrier g base S := Barrier.split_of_nonempty _ fork.1
  have bc : base ⊆ C := fun _ he ↦ mem_insert_of_mem (g.before_batch he issued)
  have barrier := bar.restrict bc sub
  have idx := materialize_indexed v.honest inc
  have own := Occupied.outer_key pos idx.unique leaf
  obtain ⟨a,ha,route⟩ := (Occupied.sub_index pos idx).up leaf
  rw [Tree.resolve_of_root root,List.mem_singleton] at ha
  subst a
  have fix : ∀ j ∈ S \ base, Fixed u (v.net.msg j) := by
    have passIndex : Indexed v.net v.seen
        (Batch.pass (v.net.materialize base) (v.net.payload S)) := by
      apply (materialize_indexed v.honest (bar.sub.trans inc)).pass
      intro a ha
      obtain ⟨j,hj,rfl⟩ := v.net.mem_payload.mp ha
      exact ⟨j,inc (g.batch_sub _ hj),rfl⟩
    rw [Network.at_fork fork] at pos
    rw [show S \ base = g.batch S from prior_diff_batch g S]
    exact fun j hj ↦ fixed_at passIndex.unique pos root (by simp [leaf])
      _ (v.net.mem_payload.mpr ⟨j,hj,rfl⟩)
  have ins := (through v.honest inc bar fix).mp seat
  have there := (through v.honest (sub.trans inc) barrier
    (fun j hj ↦ fix _ (sdiff_subset_sdiff_left base sub hj))).mpr ins
  refine ⟨there,?_⟩
  obtain ⟨a,other⟩ := Option.ne_none_iff_exists'.mp (live there.1)
  have shape {j : Nat} {k : P.PK} (hj : j ∈ S \ base) (out : (v.net.msg j).fresh = some (u,k)) :
      (v.net.msg j).Rotates u := by
    have away := (fix _ hj).1
    cases msg : v.net.msg j <;> simp [msg,Message.fresh,Message.Adds,Message.Rotates] at out away ⊢
    · exact (away out.1.symm).elim
    exact out.1.symm
  let E := (S \ base).filter fun j ↦ (v.net.msg j).Rotates u
  by_cases has : E.Nonempty
  · let e := E.max' has
    obtain ⟨ein,rot⟩ := mem_filter.mp (E.max'_mem has)
    have last {Y : View} {k : P.PK} (ys : Y ⊆ S) (cy : g.Closed Y) (hy : e ∈ Y)
        (key : (v.net.materialize Y).key u = some k) : (v.net.msg e).fresh = some (u,k) := by
      have hon : v.net.Honest v.keys v.ops Y := fun j hj ↦ v.honest _ (inc (ys hj))
      have bound : v.net.Bound Y u (e+1) := .inr ⟨e,hy,rfl,rot⟩
      obtain ⟨j,hj,le,eq⟩ := (Network.key_origin cy hon bound key).resolve_left (by simp)
      have yes : j ∈ S \ base := mem_sdiff.mpr ⟨ys hj,fun early ↦
        (g.ranked (bar.prior e (mem_sdiff.mp ein).1 (mem_sdiff.mp ein).2 early)).not_ge
          (Nat.le_of_succ_le_succ le)⟩
      have same : j = e := le_antisymm (E.le_max' _ (mem_filter.mpr ⟨yes,shape yes eq⟩))
        (Nat.le_of_succ_le_succ le)
      exact same ▸ eq
    have sig := last (Subset.refl S) closed (mem_sdiff.mp ein).1 own
    have id : e ∈ v.seen := inc (mem_sdiff.mp ein).1
    have ee : e+1 ∈ v.net.issued v.seen u := issued_succ_iff.mpr ⟨id,.inr rot⟩
    have value : v.net.personal u (e+1) = some r := by simp [Network.personal,sig]
    have tag : Archive.entry v.net (e+1) = some e := by
      change (v.net.msg e).Rotates u at rot
      cases msg : v.net.msg e <;> simp [msg,Message.Rotates,Archive.entry,Network.isUpdate] at rot ⊢
    have phys := ok.leaf _ _ _ ee value
    rw [tag] at phys
    rw [phys] at route
    have seen := Occupied.rotation_below ok inj (inc hi) layer id rot route
    have eq := (last sub (g.event_closed i) seen other).symm.trans sig
    exact other.trans (congrArg some (Prod.mk.inj (Option.some.inj eq)).2)
  have none (j) (hj : j ∈ S \ base) (k : P.PK) : (v.net.msg j).fresh ≠ some (u,k) :=
    fun eq ↦ has ⟨j,mem_filter.mpr ⟨hj,shape hj eq⟩⟩
  have one := old v.honest inc bar (fun j h ↦ none _ h _) own
  have two := old v.honest (sub.trans inc) barrier
    (fun j h ↦ none _ (sdiff_subset_sdiff_left base sub h) _) other
  exact other.trans (two.symm.trans one)

#print axioms to_birth

theorem exists_seat (pf : t.Perfect) (here : t.key x ≠ none) : ∃ bits, At x bits t := by
  have congr_bits (a : Tree U P) (ha : a.Perfect) (g h : Nat → Bool)
      (same : ∀ j < a.depth, g j = h j) : Walk x g a ↔ Walk x h a := by
    induction a with
    | node l r _ il ir =>
      rw [Walk,Walk,same _ (Nat.lt_succ_self _)]
      split
      · apply ir ha.2.1
        intro j hj
        exact same j (Nat.lt_succ_of_lt (hj.trans_eq ha.2.2.symm))
      · exact il ha.1 (fun j hj ↦ same j (Nat.lt_succ_of_lt hj))
    | _ => rfl
  induction t with
  | leaf =>
    refine ⟨fun _ ↦ false,?_,fun _ _ ↦ rfl⟩
    simpa [Tree.key,Walk] using here
  | node l r _ il ir =>
    by_cases left : l.key x = none
    · obtain ⟨b,wb,pad⟩ := ir pf.2.1 (by simpa [Tree.key,left] using here)
      let f := Function.update b l.depth true
      refine ⟨f,?_,?_⟩
      · rw [Walk,ite_eq_left (show f l.depth = true by simp [f])]
        exact (congr_bits _ pf.2.1 f b (fun j hj ↦
          Function.update_of_ne (hj.trans_eq pf.2.2.symm).ne _ _)).mpr wb
      · intro j hj
        have hlt : l.depth < j := hj
        exact (Function.update_of_ne hlt.ne' _ _).trans (pad _ (pf.2.2.symm.le.trans hlt.le))
    · obtain ⟨b,wb,pad⟩ := il pf.1 left
      exact ⟨b,by simp [Walk,pad _ le_rfl,wb],fun j hj ↦ pad _ (Nat.le_of_succ_le hj)⟩
  | _ => contradiction

#print axioms exists_seat

theorem send_seat {j : Nat} {a : User m} {τ : Tape P}
    (mem : j ∈ v.seen) (sent : v.ops j = .update a τ) :
    At u z (v.net.materialize (v.net.dag.atEvent j)) ↔
      At u z (v.net.materialize (v.net.dag.past j)) := by
  have bar := Barrier.split_of_nonempty v.net.dag
    (show (v.net.dag.atEvent j).Nonempty from ⟨j,mem_insert_self ..⟩)
  rw [v.net.dag.prior_event] at bar
  apply through v.honest (v.net.dag.event_subset v.closed mem) bar
  intro k hk
  obtain ⟨hk,away⟩ := mem_sdiff.mp hk
  obtain rfl := (mem_insert.mp hk).resolve_right away
  rw [(v.honest _ mem).2,sent]
  simp [Fixed,Action.send,Message.Adds,Message.Removes]

#print axioms send_seat

end Proofs.BeeKEM.Security.StableSeat
