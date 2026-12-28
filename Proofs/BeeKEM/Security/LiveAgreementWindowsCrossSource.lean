module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossSecure
public import Proofs.BeeKEM.Security.GeneralRosterSources
public import Proofs.BeeKEM.Security.GeneralSelectLatestLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross

open IdealSecret SingleChallenge Wide Wide.Select
open Wide.Select.Timing

open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune.Filtered
open Common.Pack

namespace Projection

variable {m q k d W n L : Nat} {i j : Wide.Slot q} {x : User m}
  {t v : Trace m} {xs : Set (Trace m)} {use : Common.Access m}
  {label : Trace m → Fin L} {B : Nat}

open Phase.Traffic

namespace Causal

variable {a b : User m} {l : Wide.Slot q} {e : Nat} {P : Suite} {Ω : Type}
    {s : BeeKEM.Sample (User m) P}

def Needs (t : Trace m) (i : Wide.Slot q) (x : User m) (src : Option Nat) : Prop :=
  ∃ a, Query.update a (i.val+1) ∈ t.log ∧ x ≠ a ∧
    Roster.source t.dag t.log (i.val+1) x = some src

structure Exact (t : Trace m) : Prop extends Ground t where
  rotation : ∀ {q : Nat} (i j : Wide.Slot q) (b : User m),
    Needs t i b (some (j.val+1)) → RosterRow t.dag t.log i j

theorem exact_of_log (g : Ground t) (log : Roster.Aligned s t.dag t.log)
    (publicLog : Archive.PublicLog s t.dag t.log) : Exact t := by
  refine ⟨g,?_⟩
  rintro r u v x ⟨a,hit,ne,given⟩
  have seen := Ground.present log (Nat.succ_pos _) (show IsUpdate t.log (u.val+1) from ⟨a,hit⟩)
  have member : (s.net.materialize (s.net.dag.past (u.val+1))).Member x := by
    by_contra off
    rw [(log.source_none seen).mpr off] at given
    contradiction
  obtain ⟨p,key⟩ := member
  obtain ⟨idx,cur,label⟩ := log.current_index seen key
  have hot := Option.some.inj (label.symm.trans given)
  obtain rfl := Archive.entry_some hot
  obtain ⟨old,add | rot⟩ := issued_succ_iff.mp cur.issued
  · cases eq : s.net.msg (v.val+1) <;>
      simp [eq,Message.Adds,Archive.entry,Network.isUpdate] at add hot
  have before : v.val+1 ∈ t.dag.past (u.val+1) := publicLog.graph ▸ old
  refine ⟨a,x,hit,ne,before,(publicLog.records _ (s.closed _ seen old) x).mpr rot,
    ⟨Finset.mem_insert_of_mem before,?_⟩,given⟩
  intro o mem up
  rcases Finset.mem_insert.mp mem with rfl | prior
  · have eq := g.serial.unique hit up (Nat.succ_pos _) rfl
    exact (ne (Query.update.inj eq).1.symm).elim
  rw [← publicLog.graph] at prior
  exact Nat.le_of_succ_le_succ (cur.latest o prior
    ((publicLog.records _ (s.closed _ seen prior) x).mp up))

theorem actual (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n m) :
    Exact (Public.visible ((D.derived f).game.run A k w ω)) :=
  exact_of_log (Ground.derived D f A k w ω) (Roster.aligned_derived D k ω w A f)
    (Archive.public_log_derived D f k ω w A)

theorem latest_exact (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n m) (d : Nat) :
    Exact (Phase.Private.Window.Last.front d (Public.visible ((D.derived f).game.run A k w ω))) := by
  rw [← Phase.Private.Window.Last.front_eq D f k ω w A d]
  exact actual ..

theorem Exact.initial (tExact : Exact t) :
    RosterInitial t.dag t.log i b ↔ Needs t i b none := by
  constructor
  · rintro ⟨⟨a,up,ne,_⟩,label⟩
    exact ⟨a,up,ne,label⟩
  rintro ⟨a,up,ne,label⟩
  exact ⟨⟨a,up,ne,tExact.cold _ (Nat.succ_pos _) ⟨_,up⟩ _ label⟩,label⟩

theorem Exact.row (tExact : Exact t) :
    RosterRow t.dag t.log i j ↔ ∃ x, Needs t i x (some (j.val+1)) := by
  constructor
  · rintro ⟨a,x,up,ne,_,_,_,label⟩
    exact ⟨x,a,up,ne,label⟩
  exact fun ⟨x,h⟩ ↦ tExact.rotation i j x h

def Preserves (t v : Trace m) (i : Wide.Slot q) : Prop :=
  ∀ j, RosterDepends t.dag t.log i j →
    (∀ b, Needs t j b none → Needs v j b none) ∧
    ∀ l : Wide.Slot q, (∃ b, Needs t j b (some (l.val+1))) →
      ∃ b, Needs v j b (some (l.val+1))

theorem Preserves.path (ok : Preserves t v i) (left : Exact t) (right : Exact v)
    (link : RosterDepends t.dag t.log i j) : RosterDepends v.dag v.log i j := by
  induction link with
  | refl => exact .refl
  | tail prev edge carried =>
    exact carried.tail (right.row.mpr ((ok _ prev).2 _ (left.row.mp edge)))

theorem Preserves.initial (ok : Preserves t v i) (left : Exact t) (right : Exact v)
    (need : RosterNeeds t.dag t.log i x) : RosterNeeds v.dag v.log i x := by
  obtain ⟨u,path,init⟩ := need
  exact ⟨u,ok.path left right path,right.initial.mpr ((ok _ path).1 _ (left.initial.mp init))⟩

theorem Preserves.sub (ok : Preserves t v i) (left : Exact t) (right : Exact v) :
    Neighborhood.Sub (rosterLeast t.dag t.log i) (rosterLeast v.dag v.log i) :=
  ⟨fun _ h ↦ rosterLeast_initial.mpr (ok.initial left right (rosterLeast_initial.mp h)),
   fun _ h ↦ rosterLeast_row.mpr (ok.path left right (rosterLeast_row.mp h))⟩

end Causal
end Projection
end Observe.Windows.Cross

end Proofs.BeeKEM.Security.Live.Agreement
