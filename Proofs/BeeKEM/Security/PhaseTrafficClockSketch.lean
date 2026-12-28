module

public import Proofs.BeeKEM.Security.PhaseTrafficClock

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

abbrev OriginTag := Option (Option Nat)

def localSource (q : Nat) (t : Trace m) (e : Nat) (x : User m) : OriginTag :=
  (Roster.source t.dag t.log e x).map <|
    Option.map (fun op ↦ ordinal t.log x (Repeated.slot q op))

theorem source_step (tag : Roster.source t.dag t.log d x = some (some (i.val+1))) :
    localSource q t d x = some (some (ordinal t.log x i)) := by
  simp only [localSource,tag,Option.map_some,slot_number]

theorem source_first : localSource q t d x = some none ↔
    Roster.source t.dag t.log d x = some none := by
  unfold localSource
  cases Roster.source t.dag t.log d x with
  | none => simp
  | some r => cases r <;> simp

theorem source_old (truth : Truth t) (sent : Query.update x (i.val+1) ∈ t.log)
    (other : y ≠ x)
    (tag : localSource q t (i.val+1) y = some (some d)) :
    ∃ j : Wide.Slot q, RosterRow t.dag t.log i j ∧
      Query.update y (j.val+1) ∈ t.log ∧ ordinal t.log y j = d := by
  unfold localSource at tag
  obtain ⟨r,h,rfl'⟩ := Option.map_eq_some_iff.mp tag
  obtain ⟨e,eq,rfl⟩ := Option.map_eq_some_iff.mp rfl'
  subst r
  obtain ⟨pos,past,up,_⟩ := truth.current _ (Nat.succ_pos _) x y sent other _ h
  have lower := t.dag.ranked past
  have upper := i.isLt
  have e_eq : (Repeated.slot q e).val+1 = e := by
    rw [Repeated.slot_val (by omega)]
    omega
  refine ⟨_,truth.edge sent other (by rwa [e_eq]),by rwa [e_eq],rfl⟩

abbrev Sketch (m : Nat) := Key m → Key m → User m → OriginTag

def Follows (H : Sketch m) (t : Trace m) (i : Wide.Slot q) : Prop :=
  ∀ x, Query.update x (i.val+1) ∈ t.log →
    ∀ j, RosterDepends t.dag t.log i j →
      ∀ y, Query.update y (j.val+1) ∈ t.log →
        ∀ z, z ≠ y → localSource q t (j.val+1) z = H (key t.log x i) (key t.log y j) z

def Fits (H : Sketch m) (q : Nat) (t : Trace m) : Prop :=
  ∀ i : Wide.Slot q, Targets (Common.all m) t.log i → Follows H t i

variable {H : Sketch m}

structure Matched (t w : Trace m) (i j : Wide.Slot q) (H : Sketch m) : Prop where
  left : Truth t
  right : Truth w
  start : ∃ x, Query.update x (i.val+1) ∈ t.log ∧ Query.update x (j.val+1) ∈ w.log ∧
    key t.log x i = key w.log x j
  first : Follows H t i
  second : Follows H w j

theorem Matched.symm (h : Matched t w i j H) : Matched w t j i H := by
  obtain ⟨x,up,rot,eq⟩ := h.start
  exact ⟨h.right,h.left,⟨x,rot,up,eq.symm⟩,h.second,h.first⟩

theorem Matched.equal (h : Matched t w i j H)
    (l : RosterDepends t.dag t.log i a) (r : RosterDepends w.dag w.log j b)
    (lu : Query.update x (a.val+1) ∈ t.log) (ru : Query.update x (b.val+1) ∈ w.log)
    (eq : key t.log x a = key w.log x b) (other : y ≠ x) :
    localSource q t (a.val+1) y = localSource q w (b.val+1) y := by
  obtain ⟨p,up,rot,same⟩ := h.start
  rw [h.first p up a l x lu y other,h.second p rot b r x ru y other,same,eq]

theorem Matched.lift (h : Matched t w i j H) (path : RosterDepends t.dag t.log i a)
    (up : Query.update x (a.val+1) ∈ t.log) :
    ∃ b, RosterDepends w.dag w.log j b ∧ Query.update x (b.val+1) ∈ w.log ∧
      key t.log x a = key w.log x b := by
  induction path generalizing x with
  | refl =>
    obtain ⟨z,old,new,same⟩ := h.start
    obtain rfl := h.left.log.unique _ (Nat.succ_pos _) x z up old
    exact ⟨j,.refl,new,same⟩
  | tail p step ih =>
    obtain ⟨x',y,old,other,_,rot,_,tag⟩ := step
    obtain rfl := h.left.log.unique _ (Nat.succ_pos _) x y up rot
    obtain ⟨u,prior,copy,eq⟩ := ih old
    obtain ⟨v,dep,turn,num⟩ := source_old h.right copy other
      ((h.equal p prior old copy eq other).symm.trans (source_step tag))
    exact ⟨v,prior.tail dep,turn,Prod.ext rfl num.symm⟩

theorem Matched.needs (h : Matched t w i j H) (old : RosterNeeds t.dag t.log i x) :
    RosterNeeds w.dag w.log j x := by
  obtain ⟨a,path,⟨y,up,other,_⟩,tag⟩ := old
  obtain ⟨b,dep,rot,eq⟩ := h.lift path up
  have current : Roster.source w.dag w.log (b.val+1) x = some none :=
    source_first.mp ((h.equal path dep up rot eq other).symm.trans (source_first.mpr tag))
  exact ⟨b,dep,⟨y,rot,other,h.right.ground.cold _ (Nat.succ_pos _) ⟨_,rot⟩ x current⟩,current⟩

theorem Matched.of_group (truth : Truth t) (other : Truth w)
    (lt : t.log.length ≤ q+1) (lw : w.log.length ≤ q+1)
    (quiet : Alone q t) (calm : Alone q w)
    (left : Fits H q t) (right : Fits H q w)
    (hit : Targets (Common.all m) t.log i) (eq : group q t = group q w) :
    ∃ j : Wide.Slot q, Targets (Common.all m) w.log j ∧ Matched t w i j H := by
  obtain ⟨j,target⟩ := group_other truth.ground.serial quiet hit eq
  obtain ⟨x,up⟩ := hit.2
  obtain ⟨y,rot⟩ := target.2
  rw [group_hit truth.ground.serial quiet hit up,group_hit other.ground.serial calm target rot] at eq
  have same : key t.log x i = key w.log y j :=
    encode_eq (ordinal_le.trans lt) (ordinal_le.trans lw) eq
  obtain rfl := congrArg Prod.fst same
  exact ⟨j,target,truth,other,⟨x,up,rot,same⟩,left i hit,right j target⟩

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows
