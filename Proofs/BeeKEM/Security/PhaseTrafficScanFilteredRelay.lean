module

public import Proofs.BeeKEM.Security.PhaseTrafficScanFilteredBreak
public import Proofs.BeeKEM.Security.GeneralRosterExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Online Serial throughRow)
open Pack.Labeling (Site Limits Palette permitted_initial permitted_row)
open Learning.BatchFit.Prune
open Learning.Joint.Meter.Color (Lookup Program)
open Pack.Meter (Routine)
open Cost (Tick ViewBound)

namespace Intervals
open Timing
open Frontier (users)
open Bands.Mirror (minimum)
open Oracle.RandomBits (SameTraining)
open Learning.Joint (outputs)
open Phase.Auto (Cuts)

open Bands.Mirror hiding rank
open Neighborhood (Sub)
variable {m q k lo hi r : Nat} {v t : Transcript (User m)}
    {qs ys : List (Query (User m))} {i : Wide.Slot q} {X Y : Mask m q}

namespace Breaks

variable {g : DAG} {x y : User m} {j u l : Wide.Slot q} {d a b : Nat}

structure Truth (t : Transcript (User m)) : Prop where
  ground : Learning.Ground t
  log : EntryLog t.dag t.log
  current : ∀ d, 0 < d → ∀ a x, Query.update a d ∈ t.log → x ≠ a → ∀ e,
    Roster.source t.dag t.log d x = some (some e) →
    0 < e ∧ e ∈ t.dag.past d ∧ Query.update x e ∈ t.log ∧ Archive.LastRotation t.dag t.log d x e

theorem Truth.derived {Ω : Type} {P : Suite} {n : Nat}
    (D : Data (User m) Ω P n) (f : Transform Ω n) (A : Phase.Player (User m) P n)
    (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n)) :
    Truth (Public.visible ((D.derived f).game.run A k w ω)) := by
  have aligned := Roster.aligned_derived D k ω w A f
  have log := Archive.public_log_derived D f k ω w A
  let v := D.derivedFinal f A k w ω
  refine ⟨Learning.Ground.derived D f A k w ω,entries_derived D k ω w A f,?_⟩
  intro d pos a x up ne e tag
  obtain ⟨mem,τ,sent⟩ := update_of_log aligned pos up
  have live := not_not.mp (mt (aligned.source_none (x := x) mem).mpr (fun miss ↦
    by cases tag.symm.trans miss))
  obtain ⟨p,leaf⟩ := live
  obtain ⟨idx,cur,label⟩ := aligned.current_index mem leaf
  have action := Option.some.inj (label.symm.trans tag)
  obtain rfl := Archive.entry_some action
  obtain ⟨old,added | rotated⟩ := issued_succ_iff.mp cur.issued
  · cases eq : (D.derivedFinal f A k w ω).net.msg e <;>
      simp [eq,Archive.entry,Network.isUpdate,Message.Adds] at action added
  have earlier := v.closed d mem old
  refine ⟨aligned.positive _ earlier,?_,(log.records _ earlier x).mpr rotated,
    log.lastUpdate mem sent ne ⟨old,rotated,fun i hi turn ↦
      Nat.le_of_succ_le_succ (cur.latest i hi turn)⟩⟩
  change e ∈ ((D.derived f).game.run A k w ω).dag.past d
  rw [← aligned.graph]
  exact old

theorem Truth.edge (ok : Truth t) (up : Query.update y (j.val+1) ∈ t.log) (ne : x ≠ y)
    (tag : Roster.source t.dag t.log (j.val+1) x = some (some (u.val+1))) :
    RosterRow t.dag t.log j u := by
  obtain ⟨_,past,rot,last⟩ := ok.current _ (Nat.succ_pos _) y x up ne _ tag
  exact ⟨y,x,up,ne,past,rot,last,tag⟩

def Relay (t : Transcript (User m)) (x : User m) (u j : Wide.Slot q) : Prop :=
  ∃ y, y ≠ x ∧ ∃ l : Wide.Slot q,
    Roster.source t.dag t.log (j.val+1) y = some (some (l.val+1)) ∧
    Roster.source t.dag t.log (l.val+1) x = some (some (u.val+1))

theorem Relay.depends (ok : Truth t) (up : Query.update x (j.val+1) ∈ t.log)
    (relay : Relay t x u j) : RosterDepends t.dag t.log j u := by
  obtain ⟨y,ne,l,out,inn⟩ := relay
  have rot := (ok.current _ (Nat.succ_pos _) x y up ne _ out).2.2.1
  exact (Relation.ReflTransGen.single (ok.edge up ne out)).tail (ok.edge rot ne.symm inn)

theorem Truth.source (ok : Truth t) (pos : 0 < d) (up : Query.update y d ∈ t.log) (ne : x ≠ y)
    (active : Roster.active t.dag t.log d x = true)
    (warm : Renewed t.log (t.dag.past d) x) :
    ∃ e, 0 < e ∧ e ∈ t.dag.past d ∧ Query.update x e ∈ t.log ∧
      Archive.LastRotation t.dag t.log d x e ∧
      Roster.source t.dag t.log d x = some (some e) := by
  cases h : Roster.source t.dag t.log d x with
  | none =>
    simp [Roster.source] at h
    simp [Roster.active,h] at active
  | some label =>
    cases label with
    | none => exact ((ok.ground.cold d pos ⟨y,up⟩ x h).2 warm).elim
    | some e =>
      obtain ⟨p,prev,rot,last⟩ := ok.current d pos y x up ne e h
      exact ⟨e,p,prev,rot,last,rfl⟩

def Receipt (t : Transcript (User m)) (x : User m) (u j : Wide.Slot q) : Prop :=
  ∃ y, y ≠ x ∧ Roster.active t.dag t.log (j.val+1) y = true ∧
    Renewed t.log (t.dag.past (j.val+1)) y ∧
    ∃ e ∈ t.dag.past (j.val+1), Query.update y e ∈ t.log ∧ u.val+1 ∈ t.dag.past e ∧
      ∀ d ∈ t.dag.past (j.val+1), Query.update y d ∈ t.log → e ≤ d →
        Roster.active t.dag t.log d x = true ∧ Renewed t.log (t.dag.past d) x

theorem Receipt.relay (ok : Truth t) (adj : Adjacent t.log x u j)
    (ack : Receipt t x u j) : Relay t x u j := by
  obtain ⟨y,ne,active,warm,e,early,sent,previous,openAt⟩ := ack
  obtain ⟨d,pos,prior,rot,last,out⟩ := ok.source (Nat.succ_pos _) adj.2.1 ne active warm
  have dlt := t.dag.ranked prior
  have le := last.2 e (Finset.mem_insert_of_mem early) sent
  obtain ⟨live,new⟩ := openAt d prior rot le
  have prev : u.val+1 ∈ t.dag.past d := by
    have domain := ok.log.toActual.event pos ⟨y,rot⟩
    have old := ok.log.prefix domain (Finset.mem_insert_self ..) rot
      (ok.log.past _ (Nat.succ_pos _) ⟨x,adj.2.1⟩ _ early) sent le
    exact (Finset.mem_insert.mp old).elim (fun eq ↦ eq ▸ previous) (fun h ↦ t.dag.trans h previous)
  obtain ⟨a,positive,before,change,atEnd,inn⟩ := ok.source pos rot ne.symm live new
  have lower := atEnd.2 _ (Finset.mem_insert_of_mem prev) adj.1
  have older := t.dag.ranked before
  have jlim := j.isLt
  let v : Wide.Slot q := ⟨a-1,by omega⟩
  have eq : v.val+1 = a := Nat.sub_add_cancel positive
  have upper := adj.2.2.2 v (by rwa [eq]) (by show v.val < j.val; omega)
  have same : a = u.val+1 := by change v.val ≤ u.val at upper; omega
  let l : Wide.Slot q := ⟨d-1,by omega⟩
  have val : l.val+1 = d := Nat.sub_add_cancel pos
  exact ⟨y,ne,l,by rwa [val],by rwa [val,← same]⟩

def Routed (q k r : Nat) (t : Transcript (User m)) : Prop :=
  ∀ i : Wide.Slot q, Common.Targets (Common.all m) t.log i →
    ∃ E : Finset (User m × Wide.Slot q), (users t.log).card + E.card ≤ r ∧
      ∀ x u j, Adjacent t.log x u j → EarlierLeak t.log k x u j →
        RosterDepends t.dag t.log i j →
        (x,j) ∈ E ∨ RosterDepends t.dag t.log i u ∨ Relay t x u j ∨ Receipt t x u j

theorem Routed.focused (ok : Truth t) (ready : Game.Accept k true t → Routed q k r t) :
    Focused q k r t := by
  intro score i target
  obtain ⟨E,small,route⟩ := ready score i target
  apply Budget.short _ ok.log.toActual
  refine ⟨E,small,?_⟩
  intro x u j adj leak dep
  rcases route x u j adj leak dep with paid | linked | sent | ack
  · exact .inr paid
  · exact .inl linked
  · exact .inl (dep.trans (sent.depends ok adj.2.1))
  · exact .inl (dep.trans ((ack.relay ok adj).depends ok adj.2.1))

theorem Routed.full (small : (users t.log).card ≤ r)
    (route : ∀ x (u j : Wide.Slot q), Adjacent t.log x u j → EarlierLeak t.log k x u j →
      Receipt t x u j) : Routed q k r t := by
  refine fun _ _ ↦ ⟨∅,by simpa using small,?_⟩
  exact fun x u j adj leak _ ↦ .inr (.inr (.inr (route x u j adj leak)))

end Breaks

end Intervals

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows
