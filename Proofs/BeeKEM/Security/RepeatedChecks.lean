module

public import Proofs.BeeKEM.Security.RepeatedReduction

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

def GoodAt (x : Draw P q) (u : Bool) (i : Slot q) : Prop :=
  ∀ pk ∈ List.ofFn (peers x u i), (generated x u i pk).Ok

def Good (x : Draw P q) : Prop := ∀ i u, GoodAt x u i

theorem good_at {i : Slot q} {x : Sample P i} (K : Keys P) (u : Bool) (ok : Reliable x) :
    GoodAt (overlay K u i x) u i := by
  intro pk h
  rw [peer_table] at h
  intro c hc
  simp only [generated, peer_table, self_book, refreshSelf, Function.update_self,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ok 1 0
  · let r := Batch.Pool.first (x.2 0).1.2 pk h
    have eq : (x.2 0).1.2 r = pk := Batch.Pool.first_eq _ _ h
    have trial := ok 0 r
    change (Trial.mk (P := P) (P.share ((x.2 0).1.2 r) (x.2 0).1.1.2)
      (x.2 1).1.1.2 ((x.2 0).2 r)).ok at trial
    rw [eq] at trial
    simp only [lower, Batch.Pool.byKey_mem _ _ h]
    exact trial

variable {K : Keys P} {e : P.SK ↪ Bits n}
    {A : Game.Player Bool (Pair.Response P n)} {k : Nat}

theorem good_root {x : Draw P q} (v : Valid K x) (good : Good x)
    (p : Public.Root Bool P) (ok : Root x p) :
    (p.tree.plan K p.author (tape x p.author (slot q p.op))).Ok := by
  obtain ⟨_, _, shape, a, key, h⟩ := ok
  rw [plan_eq v shape key]
  exact good _ _ _ h

theorem correct {ω : Coins (Draw P q) (Bits n)} (w : Nat → Bool)
    (v : Valid K ω.1) (scope : Allowed K e k A ω.1) (good : Good ω.1) :
    ((generate q K e).controller.final A k w ω).Correct ∧
      ((generate q K e).controller.source.game.run A k w ω).autoWin = false :=
  (generate q K e).multi_correct k ω w scope (good_root v good)

end Proofs.BeeKEM.Security.Live.Repeated
