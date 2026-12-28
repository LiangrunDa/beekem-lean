module

public import Proofs.BeeKEM.Security.PhaseTrafficScanFilteredPresence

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

open Presence

variable {g : DAG} {x y : User m} {j u : Wide.Slot q} {d e : Nat}

def StableAt (t : Transcript (User m)) (c : Nat) (x : User m) (e : Nat) : Prop :=
  Stayed t.log (t.dag.past c) x ∧
    ∀ d ∈ t.dag.past c, ∀ a, Query.add a x d ∈ t.log → d < e

def RoundTrip (t : Transcript (User m)) (x : User m) (u j : Wide.Slot q) : Prop :=
  ∃ y, y ≠ x ∧ ∃ e ∈ t.dag.past (j.val+1), Query.update y e ∈ t.log ∧
    u.val+1 ∈ t.dag.past e ∧ StableAt t (j.val+1) y e ∧ StableAt t (j.val+1) x (u.val+1)

theorem RoundTrip.receipt (log : Recorded t) (adj : Adjacent t.log x u j)
    (trip : RoundTrip t x u j) : Receipt t x u j := by
  obtain ⟨y,ne,e,early,sent,previous,stY,stX⟩ := trip
  have up : IsUpdate t.log (j.val+1) := ⟨x,adj.2.1⟩
  have jpos := Nat.succ_pos j.val
  have pos := log.log.past _ jpos up e early
  refine ⟨y,ne,log.active _ jpos up e early y sent stY.1,⟨e,early,pos,sent,stY.2⟩,
    e,early,sent,previous,?_⟩
  intro d prior rot le
  have valid : IsUpdate t.log d := ⟨y,rot⟩
  have pd := log.log.past _ jpos up d prior
  have domain := log.log.toActual.event pd valid
  have past : u.val+1 ∈ t.dag.past d := by
    have old := log.log.prefix domain (Finset.mem_insert_self ..) rot pos sent le
    exact (Finset.mem_insert.mp old).elim (fun eq ↦ eq ▸ previous) (fun h ↦ t.dag.trans h previous)
  exact ⟨log.active d pd valid _ past x adj.1 (fun l h ↦ stX.1 _ (t.dag.trans prior h)),
    _,past,Nat.succ_pos _,adj.1,fun l h ↦ stX.2 _ (t.dag.trans prior h)⟩

def Delivered (q k r : Nat) (t : Transcript (User m)) : Prop :=
  ∃ E : Finset (User m × Wide.Slot q), (users t.log).card + E.card ≤ r ∧
    ∀ x u j, Adjacent t.log x u j → EarlierLeak t.log k x u j →
      (x,j) ∈ E ∨ RoundTrip t x u j

theorem Delivered.routed (log : Recorded t) (ok : Delivered q k r t) : Routed q k r t := by
  obtain ⟨E,small,order⟩ := ok
  refine fun _ _ ↦ ⟨E,small,?_⟩
  intro x u j adj leak _
  exact (order x u j adj leak).imp_right fun trip ↦ .inr (.inr (trip.receipt log adj))

theorem Delivered.full (small : (users t.log).card ≤ r)
    (order : ∀ x (u j : Wide.Slot q), Adjacent t.log x u j → EarlierLeak t.log k x u j →
      RoundTrip t x u j) : Delivered q k r t := by
  refine ⟨∅,by simpa using small,?_⟩
  exact fun x u j adj leak ↦ .inr (order x u j adj leak)

theorem Delivered.late (small : (users t.log).card ≤ r)
    (closed : ∀ x s, Query.compromise x s ∈ t.log → ∀ j : Wide.Slot q,
      Query.update x (j.val+1) ∈ t.log → j.val+1 ∈ s) : Delivered q k r t := by
  apply Delivered.full small
  rintro x u j adj ⟨i,_,_,s,h,_,_,absent⟩
  exact (absent (closed x s h j adj.2.1)).elim

theorem Delivered.endpoints (small : (users t.log).card ≤ r)
    (endpoints : ∀ x s, Query.compromise x s ∈ t.log →
      (∀ j : Wide.Slot q, Query.update x (j.val+1) ∈ t.log → j.val+1 ∉ s) ∨
        (∀ j : Wide.Slot q, Query.update x (j.val+1) ∈ t.log → j.val+1 ∈ s)) :
    Delivered q k r t := by
  apply Delivered.full small
  rintro x u j adj ⟨i,_,up,s,h,seen,_,absent⟩
  exact (absent ((endpoints x s h).resolve_left (fun no ↦ no i up seen) j adj.2.1)).elim

theorem Delivered.enrolled (small : (users t.log).card ≤ r)
    (fixed : ∀ x e, 0 < e → Query.update x e ∈ t.log →
      ∀ a d, 0 < d → Query.add a x d ∈ t.log → d < e)
    (keep : ∀ x a d, 0 < d → Query.remove a x d ∉ t.log)
    (log : Actual t.dag t.log)
    (rounds : ∀ x (u j : Wide.Slot q), Adjacent t.log x u j → EarlierLeak t.log k x u j →
      ∃ e ∈ t.dag.past (j.val+1), IsUpdate t.log e ∧ u.val+1 ∈ t.dag.past e) :
    Delivered q k r t := by
  apply Delivered.full small
  intro x u j adj leak
  obtain ⟨e,he,⟨y,up⟩,old⟩ := rounds x u j adj leak
  have pos := log.past _ (Nat.succ_pos j.val) ⟨x,adj.2.1⟩
  have pe := pos e he
  have ne : y ≠ x := by
    intro eq
    subst y
    have lt := t.dag.ranked he
    have bound := j.isLt
    let l : Wide.Slot q := ⟨e-1,by omega⟩
    have ev : l.val+1 = e := Nat.sub_add_cancel pe
    have le := adj.2.2.2 l (by rwa [ev]) (by show l.val < j.val; omega)
    have prior := t.dag.ranked old
    change l.val ≤ u.val at le
    omega
  have stay (b : User m) : Stayed t.log (t.dag.past (j.val+1)) b :=
    fun d hd a ↦ keep b a d (pos d hd)
  exact ⟨y,ne,e,he,up,old,⟨stay y,fun d hd a ↦ fixed y e pe up a d (pos _ hd)⟩,stay x,
    fun d hd a ↦ fixed x _ (Nat.succ_pos _) adj.1 a d (pos _ hd)⟩

end Breaks

end Intervals

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows
