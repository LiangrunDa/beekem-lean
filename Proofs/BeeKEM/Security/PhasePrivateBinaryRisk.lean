module

public import Proofs.BeeKEM.Security.PhasePrivateBinaryBuild
public import Proofs.BeeKEM.Security.PhasePrivateBinaryExtra

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Binary

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}

open scoped ENNReal
open Residual (Amount Lower deficit magnitude)
open Window (UpTo Book RawReady FlexReady)
open Lottery.Retry (mean mean_const)
variable {L W s : Nat → Nat}

open Window.Extra (join unpack width)
open Training.Panel
open Training.Meter (Bounded records)
open Learning.Meter (TraceCode)
open Cost (Tick ViewBound)
open HeldOut (Trace)

variable {w t : Nat → Nat}

open Lottery.AddressSampler (finite)

section Local

variable {m q t B W n w h : Nat} {P : Suite}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem test_le (a : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (lim : ∀ t, Game.QueryBound (A t) (q+1))
    (C : BatchFit.Plan m q B W) {S : Sources P Unit} {X : Fin w → Draw P m q h}
    (src : MeasurePreserving X (finite (Fin w)) (Wide.draws S m q h))
    (s : Fin ((w*2^(n*(q+1)))^t)) :
    let Y := fun i : Seed n w (q+1) ↦ select (Joint.run a G f A (sample X i) false)
    let D := Training.union C a (list Y s)
    (law (Wide.draws S m q h) (uniform n)).real {ω |
      let t := Joint.run a G f A ω false
      Game.Accept a true t ∧ ¬ Book.registered C.field a D t} ≤ Training.risk C a Y s := by
  intro Y D
  let bad := {y : Joint.Pair m | ¬∃ i, Between C.field a (decode (encode W D)) i (select (y false))}
  have sub : {ω |
      let t := Joint.run a G f A ω false
      Game.Accept a true t ∧ ¬ Book.registered C.field a D t} ⊆ Joint.run a G f A ⁻¹' bad := by
    rintro ω ⟨hit,no⟩ ⟨i,yes⟩
    apply no
    have eq : select (Joint.run a G f A ω false) = Joint.run a G f A ω false :=
      ite_eq_left hit.2
    rw [eq] at yes
    exact Book.register (Replayed.derived _ _ _ _ _ _ _) ⟨i,(Prune.between_iff a).mp yes⟩
  refine le_trans (measureReal_mono sub) ?_
  rw [Joint.joint_law a G f A src lim bad]
  exact le_rfl

theorem mean_cast {u v : Nat} (eq : u = v) (g : Fin v → ℝ) :
    mean (fun j ↦ g (finCongr eq j)) = mean g := by
  subst v
  rfl

end Local

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (Y : Training.Panel.Players P bits m q)

def samples (a j : Nat) := Ordinary.runs hh S.K S.e f (Y a j) (S.T.draws m q h)

def coins (m q h : Nat → Nat) (S : Setup P bits) (i d : Nat) :=
  extra bits q (S.T.width m q h) (Diagonal.length m q i d)

theorem coins_poly (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (i d : Nat) : PolyBound (coins m q h S i d) :=
  extra_poly ok.bits pq ((S.fast ok).short pm pq ph) (Diagonal.length_poly pm pq i d)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

def read (z k j : Nat) := select ∘ Contact.reader hh S.K S.e f Y z k j

noncomputable def failure (i d j : Nat) : Amount :=
  Cap.amount q fun z k ↦ Diagonal.chance (Contact.draw (S.S z) (bits z) (m z) (q z) (h z))
    (read hh S f Y z k j) (q z) k (Filtered.VCD.budget i z) (Diagonal.length m q i d z)

noncomputable def miss (i d : Nat) : Amount :=
  Randomize.avg (count r) (failure hh S f Y i d)

def Adequate : Prop := ∀ d, ∃ i, Accuracy (d+2) (magnitude (miss hh S f r Y i d))

variable (D : Nat → DrawCode r σ)
    (V : ∀ a j, TraceCode (records (samples hh S f Y a j)))

def built (i d : Nat) :=
  book D V (S.T.positive m q h) i d (seeded S m q h (Diagonal.length m q i d))

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem join_pass (i d z a : Nat) (j : Fin (count r z))
    (s : Fin (count (coins m q h S i d) z)) (x : Trace (m z)) :
    let eq := seeded S m q h (Diagonal.length m q i d)
    let Y₀ := Training.logs (filter (samples hh S f Y a j.val)) z a
    let C := Training.plans m q i d z a
    (built hh S f r Y D V i d).Pass (join r (coins m q h S i d) z (j,s)).val z a x =
      Book.registered C.field a (Training.union C a (list Y₀ (finCongr (eq z) s))) x := by
  intro eq Y₀ C
  let g := join r (coins m q h S i d) z (j,s)
  change Book.registered C.field a (Training.union C a
    (data (Y := samples hh S f Y) i d z a (index r eq z g.val).1 (index r eq z g.val).2)) x = _
  rw [show index r eq z g.val = (j,finCongr (eq z) s) from index_join r eq z j s]
  rfl

noncomputable def lossAt (i d : Nat) : Amount :=
  loss (coins m q h S i d) (built hh S f r Y D V i d) hh S f r Y

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh S f r Y}
    (lim : ∀ a j z u, Game.QueryBound (Y a j z u) (q z+1))

include lim

theorem individual (i d z k : Nat) (j : Fin (count r z)) :
    mean (failed (coins m q h S i d) (built hh S f r Y D V i d) hh S f r Y z k j) ≤
      failure hh S f Y i d j.val z k + 1 / (2:ℝ)^(z+1) + 1 / (scale d z:ℝ) := by
  let a := clipped q z k
  let X := S.T.draws m q h
  let logs := Training.logs (filter (samples hh S f Y a j.val)) z a
  let φ := Prod.map (X z) id ∘ ticket (bits z) (S.T.width m q h z) (q z+1)
  have src := S.law.exact m q h S.independent z
  have law : MeasurePreserving φ (finite (Fin (widthOf bits q (S.T.width m q h) z)))
      (Contact.draw (S.S z) (bits z) (m z) (q z) (h z)) :=
    (src.prod (MeasurePreserving.id _)).comp (finite_ticket _ _ _)
  let eq := seeded S m q h (Diagonal.length m q i d)
  rw [failure,Cap.amount,Diagonal.chance_eq law]
  have step := Diagonal.trained (width_pos bits q (S.T.positive m q h) z) m q i d z a logs
  rw [← mean_cast (eq z) (Training.risk _ _ _)] at step
  refine le_trans ?_ step
  apply Common.Sample.mean_le
  intro s
  have sub := test_le a (protocol S hh m q z) (f z) (Y a j.val z) (lim a j.val z)
    (Training.plans m q i d z a) src (finCongr (eq z) s)
  simp only [failed,join_pass]
  exact sub

theorem estimate (i d : Nat) (cheap : Accuracy (d+2) (magnitude (miss hh S f r Y i d))) :
    Accuracy d (magnitude (lossAt hh S f r Y D V i d)) := by
  refine ((cheap.add (BatchFit.tail.accuracy _)).add (inverse d)).mono ?_
  intro z k _
  have nn : 0 ≤ lossAt hh S f r Y D V i d z k := loss_nn _ _ _ _ _ _ _ _ _
  have le := Common.Sample.mean_le (individual D V lim i d z k)
  rw [Common.Sample.mean_add,Common.Sample.mean_add,mean_const (Private.positive r z),
    mean_const (Private.positive r z)] at le
  simp only [magnitude]
  rw [abs_of_nonneg nn]
  exact (ENNReal.ofReal_le_ofReal le).trans (ENNReal.ofReal_add_le.trans
    (add_le_add (ENNReal.ofReal_add_le.trans
      (add_le_add (ENNReal.ofReal_le_ofReal (le_abs_self _)) le_rfl)) le_rfl))

theorem Adequate.accuracy (ok : Adequate hh S f r Y) :
    ∀ d, ∃ i, Accuracy d (magnitude (lossAt hh S f r Y D V i d)) := by
  intro d
  obtain ⟨i,good⟩ := ok d
  exact ⟨i,estimate D V lim i d good⟩

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary
