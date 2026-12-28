module

public import Proofs.BeeKEM.Security.CommonPackSyntaxBroadcast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax.Triple

open IdealSecret Live.Growing.RepeatedRecovery

def orders (i : Fin 4) : BatchCase 2 :=
  if i = 0 then ⟨0,1,[2],by decide,0,2,fun _ ↦ true⟩
  else if i = 1 then ⟨1,0,[2],by decide,0,2,fun _ ↦ true⟩
  else if i = 2 then ⟨0,2,[1],by decide,0,2,fun _ ↦ true⟩
  else ⟨1,2,[0],by decide,0,2,fun _ ↦ true⟩

def spec := BatchCase.form orders

theorem groups : BatchCase.width orders = 2 := by decide

theorem capacity : ∀ i, (orders i).capacity ≤ 30 := by decide

theorem limit : spec.limit ≤ 31 := BatchCase.bound orders capacity

theorem check {W : Nat} (F : Feature 2 30 W) : spec.checkAll F (all 2) 2 = true :=
  BatchCase.check orders F (by decide) groups.le capacity

variable {P : Suite} {Ω : Type} {n k : Nat}

def choose (pick : Response (User 2) P n → Fin 4)
    (judge : Fin 4 → Live.Wave.Round.Judge (User 2) P n) :
    Game.Player (User 2) (Response (User 2) P n) :=
  fun y ↦ Growing.play (orders (pick y)).steps (judge (pick y)) y

theorem allowed (pick : Response (User 2) P n → Fin 4)
    (judge : Fin 4 → Live.Wave.Round.Judge (User 2) P n) :
    spec.Allows (choose pick judge) := BatchCase.allows orders pick judge

theorem generated {W : Nat} (F : Feature 2 30 W) (pos : 1 ≤ k) :
    ∃ T, spec.build F (all 2) k 2 = some T ∧
      ∀ t ∈ spec.scored k, F.Accepts (all 2) k T t := by
  obtain ⟨T,ok⟩ := Option.isSome_iff_exists.mp
    ((spec.checkAll_iff F (all 2) 2 (by decide)).mp (check F) k pos)
  exact ⟨T,ok,fun _ hit ↦ spec.build_ok _ _ _ _ (by decide) ok hit⟩

private theorem properties : ∀ i,
    (orders i).early = 0 ∧ (orders i).turns = 2 ∧
    (orders i).guests.length = 1 ∧
    ∀ u : User 2, u ∈ (orders i).first :: (orders i).second :: (orders i).guests := by decide

theorem concurrent (i : Fin 4) (D : Data (User 2) Ω P n) (f : Transform Ω n)
    (x : Ω) (y : Nat → Bits n) (w : Nat → Bool) (pos : 1 ≤ k) (le : k ≤ 2) :
    let t := (D.derived f).game.run (choose (fun _ ↦ i) (fun _ _ ↦ true)) k w (x,y)
    Public.visible t ∈ spec.scored k ∧ challengeCount t.log = 3 ∧
    Query.compromise (orders i).first {1} ∈ t.log ∧
    (∀ e, 5 ≤ e → e ≤ 7 → Screen.Accept k (e-1) t ∧ PCS t.dag t.log e (orders i).first 1) ∧
    (∀ e j, 5 ≤ e → e ≤ 7 → 5 ≤ j → j ≤ 7 → e ≠ j → Concurrent t.dag e j) ∧
    ∀ u, ∃ s, Query.compromise u s ∈ t.log ∧ ∀ e, 5 ≤ e → e ≤ 7 → e ∈ s := by
  intro t
  let C := orders i
  let us := C.first :: C.second :: C.guests
  obtain ⟨early,turns,more,each⟩ := properties i
  let beginAt := Growing.RepeatedRecovery.target C.early C.guests.length
  have start : beginAt = 5 := by simp [beginAt,C,early,more,Growing.RepeatedRecovery.target]
  have length : us.length = 3 := by simp [us,C,more]
  have event (e : Nat) (lo : 5 ≤ e) (hi : e ≤ 7) :
      ∃ u, (u,e) ∈ us.zipIdx (beginAt) := by
    have lt : e-5 < us.length := by omega
    have a := Broadcast.item (beginAt) lt
    rw [show beginAt + (e-5) = e by omega] at a
    exact ⟨_,a⟩
  have h : Broadcast.Reached P C.first C.second C.guests C.early C.turns C.watch t.dag t.log :=
    Broadcast.derived D f k _ _ _ C.distinct w (x,y) (fun _ ↦ true)
  have scores := Broadcast.scored D f k C.early C.turns C.watch C.distinct w (x,y) pos
    (le.trans_eq turns.symm)
  have score (e : Nat) (lo : 5 ≤ e) (hi : e ≤ 7) : Screen.Accept k (e-1) t := by
    have got := scores (e-5) (show e-5 < us.length by omega)
    rw [show beginAt + (e-5) = e by omega] at got
    exact got
  refine ⟨(allowed _ _).scored k D f x y w (score 5 le_rfl (by decide)).1,
    h.count.trans length,?_,?_,?_,?_⟩
  · have first := (h.early 1 (by decide) (Nat.succ_pos _) (by
      simp [Growing.RepeatedRecovery.observe,C,early])).2.1
    have one : earlyView 1 = {1} := by
      ext e
      rw [earlyView,Finset.mem_Ico,Finset.mem_singleton]
      omega
    rw [one] at first
    exact first
  · intro e lo hi
    obtain ⟨_,mem⟩ := event e lo hi
    exact ⟨score e lo hi,h.healed (by decide) (Nat.succ_pos _) mem⟩
  · intro e j elo ehi jlo jhi ne
    obtain ⟨_,left⟩ := event e elo ehi
    obtain ⟨_,right⟩ := event j jlo jhi
    exact h.parallel left right ne
  · intro u
    obtain ⟨s,got,all⟩ := h.compromised (each u)
    refine ⟨s,got,?_⟩
    intro e lo hi
    obtain ⟨_,mem⟩ := event e lo hi
    exact all _ _ mem

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax.Triple
