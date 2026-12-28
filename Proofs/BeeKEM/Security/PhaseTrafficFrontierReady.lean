module

public import Proofs.BeeKEM.Security.PhaseTrafficFrontier

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Frontier

open Wide.Select.Common.Pack

variable {r h : Nat}

def Accounted (t : Transcript (User m)) (x : User m) (s : View) (e : Nat) : Prop :=
  Stamped t.dag t.log x s e ∨ Through t.log s e

def Initial (t : Transcript (User m)) (x : User m) (s : View) : Prop :=
  Through t.log s (Scan.lastAdd t.log s x) ∨
    (∃ o ∈ s, IsUpdate t.log o) ∧
      ∃ c, Checkpoint t.log c ∧ Received t.dag t.log x s c ∧ JoinsBefore t.dag t.log c s x

structure Ready (q : Nat) (t : Transcript (User m)) : Prop where
  first : 0 < last q t → ∀ x s, Query.compromise x s ∈ t.log → Initial t x s
  rows : ∀ x s, Query.compromise x s ∈ t.log →
    ∀ e ∈ region q t, e ∈ s → Query.update x e ∈ t.log → Accounted t x s e

theorem Initial.bound (ok : Initial t x s) (log : EntryLog t.dag t.log)
    (safe : BeePred t.dag k t.log) (leak : Query.compromise x s ∈ t.log) :
    k ≤ Scan.later t.log s x (Scan.lastAdd t.log s x) := by
  rcases ok with ⟨c,cp,mem,le⟩ | ⟨seen,c,cp,before,order⟩
  · rw [← Scan.after_adds]
    have closed := log.closed x s leak
    exact (Suffix.of_number cp mem closed le).bound safe leak closed
  exact covered_leaf log safe leak seen cp order (no_restore before)

theorem Accounted.bound (ok : Accounted t x s e) (log : EntryLog t.dag t.log)
    (safe : BeePred t.dag k t.log) (leak : Query.compromise x s ∈ t.log)
    (mem : e ∈ s) (up : Query.update x e ∈ t.log) :
    k ≤ Scan.issuedAfter t.log s x e := by
  rcases ok with ⟨c,cp,before,old⟩ | ⟨c,cp,seen,le⟩
  · exact covered_row log safe leak mem up cp old (no_restore before)
  have closed := log.closed x s leak
  exact (Suffix.of_number cp seen closed le).bound safe leak closed

def Seen (q : Nat) (t : Transcript (User m)) : Prop :=
  ∀ x s, Query.compromise x s ∈ t.log → ∀ d ∈ targets q t, Received t.dag t.log x s d

theorem Seen.ready (seen : Seen q t)
    (snapshot : ∀ x s, Query.compromise x s ∈ t.log → Snapshot t.log x s) : Ready q t := by
  constructor
  · intro pos u v leak
    rcases snapshot u v leak with ⟨update,before⟩ | through
    · exact .inr ⟨update,_,(target_iff.mp (last_target pos)).1,
        seen u v leak _ (last_target pos),before.before _ _⟩
    · exact .inl through
  intro u v leak l old _ _
  obtain ⟨c,hit,prior⟩ := region_iff.mp old
  exact .inl ⟨_,(target_iff.mp hit).1,seen u v leak _ hit,prior⟩

theorem seen (log : RealLog t.dag t.log)
    (early : ∀ d ∈ targets q t, EarlierOwn t.dag t.log d) : Seen q t := by
  intro u v leak c hit
  obtain ⟨left,right,_,moment⟩ := log.time.locate leak
  have cp := (target_iff.mp hit).1
  have absent := (early _ hit _ _ _ _ moment.split).2
  apply (moment.received_iff log.toEntryLog (log.toActual.event cp.2.1 cp.2.2)).mpr
  rintro ⟨l,found,mem⟩
  have future := moment.subsequent cp found mem
  exact absent ⟨future.challenge,cp.2.1,future.operation⟩ l mem future.positive future.sent

theorem of_late (log : RealLog t.dag t.log) (ok : Late t.log) (q : Nat) : Ready q t := by
  apply (seen log (q := q) fun _ _ ↦ ok.earlier _ _).ready
  intro u v leak
  obtain ⟨left,right,eq⟩ := List.append_of_mem leak
  exact (ok _ _ _ _ eq).1

theorem of_steps (log : RealLog t.dag t.log) (ok : Steps t.dag [] t.log)
    (time : t.log.Pairwise Opening.Earlier) (clock : t.log.Pairwise Ordered)
    (q : Nat) : Ready q t := by
  apply (seen log (q := q) fun _ _ ↦ ok.earlier log.toActual time clock _).ready
  intro u v leak
  obtain ⟨left,right,eq⟩ := List.append_of_mem leak
  have check : Snapshot left u v := ok left _ right eq
  rw [eq]
  exact check.extend (eq ▸ time) (log.positive u v leak)

open SingleChallenge IdealSecret

theorem ready_derived {P : Suite} {n : Nat} {Ω : Type} (D : Data (User m) Ω P n)
    (f : Transform Ω n) {A : Wide.Player P n m} (k : Nat) (w : Nat → Bool)
    (ω : Coins Ω (Bits n)) (ok : Allowed A) (q : Nat) :
    Ready q (Public.visible ((D.derived f).game.run A k w ω)) :=
  of_steps (t := Public.visible ((D.derived f).game.run A k w ω)) (real_log_derived D k ω w A f) (ok.steps D f k w ω)
    (Opening.chronology D f A k w ω) (ordered D f A k w ω) q

end Frontier
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
