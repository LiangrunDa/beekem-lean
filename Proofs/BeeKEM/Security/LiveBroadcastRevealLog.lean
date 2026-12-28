module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealTail

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Warm (Outcome End)
open Common.Route.Adaptive.Prefix (actual required)
open Common.Route.Adaptive.Prefix.Auto (follow)

variable {m n q h k j d : Nat} {a : User m}

structure Extends (t w : Transcript U) : Prop where
  graph : t.dag = w.dag
  guess : t.guess = w.guess
  record : ∀ q, (∀ u c, q ≠ .reveal u c) → (q ∈ t.log ↔ q ∈ w.log)

namespace Extends

variable {t w : Transcript U} {u v : U} {c i : Nat} {s : View} {S R : Type}

theorem refl (t : Transcript U) : Extends t t := ⟨rfl, rfl, fun _ _ ↦ Iff.rfl⟩

variable (e : Extends t w)
include e

theorem pair (r : Request U) (x y : Answer S R) (same : r.record x = r.record y) :
    Extends (t.record r x) (w.record r y) := by
  refine ⟨e.graph, e.guess, fun q ne ↦ ?_⟩
  simp only [Transcript.record, List.mem_cons, same, e.record q ne]

theorem reveal (u : U) (c : Nat) (x : Answer S R) : Extends (t.record (.reveal u c) x) w := by
  refine ⟨e.graph, e.guess, fun q ne ↦ ?_⟩
  simp only [Transcript.record, Request.record, List.mem_cons, ne u c, false_or, e.record q ne]

theorem update : Query.update u i ∈ t.log ↔ Query.update u i ∈ w.log :=
  e.record _ (by simp)

theorem add : Query.add u v i ∈ t.log ↔ Query.add u v i ∈ w.log :=
  e.record _ (by simp)

theorem compromise : Query.compromise u s ∈ t.log ↔ Query.compromise u s ∈ w.log :=
  e.record _ (by simp)

theorem challenge : Query.challenge u c i ∈ t.log ↔ Query.challenge u c i ∈ w.log :=
  e.record _ (by simp)

theorem latest (g : DAG) : ctou g t.log s = ctou g w.log s := by
  ext i
  simp only [ctou, Set.mem_ofPred_eq, LatestAt, IsUpdate, e.update]

theorem chain (g : DAG) {f : Fin k → Nat} :
    UpdateChain g t.log u f ↔ UpdateChain g w.log u f :=
  ⟨fun h ↦ ⟨fun j ↦ e.update.mp (h.present j), h.ordered⟩,
   fun h ↦ ⟨fun j ↦ e.update.mpr (h.present j), h.ordered⟩⟩

theorem accepted (b : Bool) :
    Game.Accept k b t ↔ Game.Accept k b w := by
  simp only [Game.Accept, BeePred, e.graph, e.guess, e.challenge, e.compromise, e.latest,
    FSU, PCS, CFS, e.update, e.chain]

omit e

variable {t w : Transcript (User m)} {a : User m} {p more : Nat}

theorem recovery (eq : Extends t w) {lo r : Wide.Slot q} (ok : Interval.Recovery w.dag w.log lo r a) :
    Interval.Recovery t.dag t.log lo r a := by
  rw [eq.graph]
  refine ⟨ok.ordered, eq.update.mpr ok.rotated, ?_, ?_, ?_, ?_⟩
  · exact fun j lt x up ↦ ok.earlier j lt x (eq.update.mp up)
  · exact fun j l r x up ↦ ok.sent j l r x (eq.update.mp up)
  · exact fun j l r x up ne p seen b add ↦
      ok.joins j l r x (eq.update.mp up) ne p seen b (eq.add.mp add)
  · intro b seen leak
    rcases ok.snapshots b seen (eq.compromise.mp leak) with delivered | ⟨who, earlier⟩
    · exact .inl ⟨delivered.1, fun x i j hi hj add up ↦
        delivered.2 x i j hi hj (eq.add.mp add) (eq.update.mp up)⟩
    · exact .inr ⟨who, fun j mem up ↦ earlier j mem (eq.update.mp up)⟩

theorem range (eq : Extends t w) (ok : Range a p more w) : Range a p more t := by
  refine ⟨?_, fun u c i ask ↦ ok.between u c i (eq.challenge.mp ask), ?_⟩
  · obtain ⟨u,c,ask,up⟩ := ok.active
    exact ⟨u,c,eq.challenge.mpr ask,eq.update.mpr up⟩
  · intro q i num
    obtain ⟨lo,num,good⟩ := ok.recover i num
    exact ⟨lo,num,eq.recovery good⟩

end Extends

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
