module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossForward
public import Proofs.BeeKEM.Security.GeneralRecoveryDelivery

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Forward

open IdealSecret SingleChallenge Wide Wide.Select Wide.Select.Timing
open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune
open Phase.Learning.BatchFit.Prune.Filtered
open Common.Pack

variable {m q k d W n L : Nat} {i j a b : Wide.Slot q} {x : User m}
    {s : View} {t v : Trace m} {xs : Set (Trace m)} {use : Common.Access m}

def Sealed (t : Trace m) (x : User m) (s : View) (b : Wide.Slot q) : Prop :=
  ∃ d, Witness t.dag t.log d x s ∧
    ∀ e ∈ t.dag.past (b.val+1), Query.update x e ∈ t.log → e ∈ t.dag.atEvent d

theorem Sealed.of_seen
    (point : Checkpoint t.log d) (recv : d ∈ s) (pre : b.val+1 ∈ t.dag.atEvent d) :
    Sealed t x s b := by
  refine ⟨d, witness_of_not_early point.1 ?_,?_⟩
  · exact fun h ↦ t.dag.not_past d (h d recv point.2.2)
  intro e mem _
  exact Finset.mem_insert_of_mem (before_of_before_at mem pre)

theorem Sealed.of_rotations (log : EntryLog t.dag t.log)
    (leak : Query.compromise x s ∈ t.log) (point : Checkpoint t.log d)
    (sent : ∃ e ∈ s, IsUpdate t.log e) (got : Received t.dag t.log x s d)
    (pre : ∀ e ∈ t.dag.past (b.val+1), Query.update x e ∈ t.log → e ∈ t.dag.atEvent d) :
    Sealed t x s b :=
  ⟨d, Witness.of_counter log point leak sent
    ((log.counter_le_iff (log.toActual.event point.2.1 point.2.2)
      (log.toActual.snapshot leak)).mpr got),pre⟩

theorem Sealed.of_counter (log : EntryLog t.dag t.log)
    (leak : Query.compromise x s ∈ t.log) (point : Checkpoint t.log d)
    (sent : ∃ e ∈ s, IsUpdate t.log e) (up : IsUpdate t.log (b.val+1))
    (left : count t.dag t.log x b ≤ counter t.log (t.dag.atEvent d) x)
    (right : counter t.log (t.dag.atEvent d) x ≤ counter t.log s x) : Sealed t x s b :=
  ⟨d,Witness.of_counter log point leak sent right,
    fun e mem rot ↦ (log.counter_le_iff (log.toActual.event (Nat.succ_pos _) up)
      (log.toActual.event point.2.1 point.2.2)).mp left e (Finset.mem_insert_of_mem mem) rot⟩

def Relay (t : Trace m) (x : User m) (s : View) (i : Wide.Slot q) : Prop :=
  Early t.dag t.log (i.val+1) s → ∀ a b, Via t i a b → InUse t.dag t.log b x →
    NewRotation t.log (t.dag.past (b.val+1)) x s ∨ Sealed t x s b

theorem Relay.rows (ok : Relay t x s i) (log : EntryLog t.dag t.log)
    (leak : Query.compromise x s ∈ t.log) : Rotations t x s i := by
  intro early a b link j edge _ seen up
  rcases ok early a b link (inUse_of_row log.toActual edge up) with new | ⟨d,point,prior⟩
  · exact (log.recovered leak new edge.required up seen).elim
  exact ⟨d,point,prior _ edge.before up⟩

theorem Relay.first (ok : Relay t x s i) (log : Actual t.dag t.log)
    (leak : Query.compromise x s ∈ t.log)
    (once : JoinedFirst t.log x) (seen : ∃ e ∈ s, IsUpdate t.log e) : Initials t x s i := by
  intro b _ leaf access
  obtain ⟨u,sent,_⟩ := leaf.1
  have order := once.in_order (log.positive x s leak)
  have prior := once.in_order (log.past _ (Nat.succ_pos _) ⟨u,sent⟩)
  by_cases early : Early t.dag t.log (i.val+1) s
  · rcases access with asked | ⟨a,link⟩
    · exact .inr ⟨seen,order,fun _ ↦ ⟨asked,prior⟩⟩
    rcases ok early a b link (inUse_of_initial leaf) with ⟨e,mem,up,_⟩ | ⟨d,point,_⟩
    · exact (log.absent leaf.1 prior e (Finset.mem_insert_of_mem mem) up).elim
    exact .inl ⟨d,point,order.before _ _⟩
  exact .inr ⟨seen,order,fun h ↦ (early h).elim⟩

def Hops (t : Trace m) (i : Wide.Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ t.log →
    Relay t x s i ∧
    ((∃ b : Wide.Slot q, b.val+1 ∈ t.dag.atEvent (i.val+1) ∧
       RosterInitial t.dag t.log b x ∧ (Asked t.log (b.val+1) ∨ ∃ a, Via t i a b)) →
      Available t x s ∨ (JoinedFirst t.log x ∧ ∃ o ∈ s, IsUpdate t.log o))

theorem Hops.local (ok : Hops t i) (log : EntryLog t.dag t.log) : Local t i := by
  intro x s leak
  obtain ⟨relay,first⟩ := ok x s leak
  refine ⟨?_,relay.rows log leak⟩
  intro b hb old active
  rcases first ⟨b,hb,old,active⟩ with done | ⟨once,seen⟩
  · exact .inl done
  exact relay.first log.toActual leak once seen b hb old active

theorem Hops.early (log : EntryLog t.dag t.log) (ask : Asked t.log (i.val+1))
    (visible : ∀ x s, Query.compromise x s ∈ t.log → JoinedFirst t.log x ∧
      ∃ o ∈ s, IsUpdate t.log o)
    (quiet : ∀ x s, Query.compromise x s ∈ t.log → Relay t x s i) :
    (rosterLeast t.dag t.log i).UniformWallet t.dag t.log :=
  fun _ safe ↦ ((show Hops t i from fun x s leak ↦
    ⟨quiet x s leak,fun _ ↦ .inr (visible x s leak)⟩).local log).wallet log.toActual safe ask

theorem actual {P : Suite} {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n m) (d : Nat)
    (ok : ∀ i ∈ maxima q (Phase.Private.Window.Last.front d
      (Public.visible ((D.derived f).game.run A k w ω))),
      Hops (Phase.Private.Window.Last.front d
        (Public.visible ((D.derived f).game.run A k w ω))) i) :
    Common.clear q (Common.all m) d (Phase.Private.Window.Last.front d
      (Public.visible ((D.derived f).game.run A k w ω))) = true := by
  have log := (Cross.actual D f k ω w A d).toEntryLog
  exact clear (maxima_roots _ _) log.toActual (Phase.Private.Window.Last.front_safe _ _)
    fun i mem ↦ (ok i mem).local log

end Observe.Windows.Cross.Projection.Forward

end Proofs.BeeKEM.Security.Live.Agreement
