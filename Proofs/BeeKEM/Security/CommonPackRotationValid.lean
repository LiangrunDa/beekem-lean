module

public import Proofs.BeeKEM.Security.CommonPackRotationMark

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation

open IdealSecret Live.Growing Live.Wave
variable {m q k : Nat} {a : User m} {xs : List (User m)} {jobs : List (Turn (User m))}
  {t : Transcript (User m)} {g : DAG} {use : Access m}
local notation "qs" => trace a xs jobs
local notation "startId" => xs.length+1
local notation "limit" => startId + List.length (rows a jobs)

theorem replaced (order : SerialAt g limit) (serial : Serial 1 qs) :
    Phase.Relay.Replaced (selected q qs) g qs := by
  intro i mark u up x ne _ j off old rot
  obtain ⟨r,left,rfl⟩ := updated up
  obtain ⟨z,right,rfl⟩ := updated rot
  have on := (selected_eq serial left).symm.trans mark
  have no := (selected_eq serial right).symm.trans off
  obtain ⟨l,gt,lt,hit⟩ := right.future no left on (g.ranked old) ne
  exact ⟨l,order.before (by omega) lt left.bounds.2, hit.update,gt⟩

theorem reached (serial : Serial 1 qs) : Phase.Relay.Reached (selected q qs) qs := by
  intro u s leak
  obtain ⟨e,h,rfl⟩ := compromised leak
  obtain ⟨p,d,_,span,rfl⟩ := h.span
  obtain ⟨r,prev,on⟩ := span.start
  have low := prev.bounds.1
  obtain ⟨c,ask⟩ := prev.challenge on
  refine ⟨p,⟨⟨_,_,ask⟩,by omega,_,prev.update⟩,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_,?_⟩
  · intro j _ v add
    have := invite_bound add
    omega
  · intro j marked mem rot
    obtain ⟨z,hit,_⟩ := updated rot
    exact span.separate hit ((selected_eq serial hit).symm.trans marked) (Finset.mem_Ico.mp mem).2

theorem Reached.valid (run : Reached a xs jobs t) (serial : Serial 1 t.log)
    (real : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log) :
    ValidMask use k t (((online m q).planWith throughRow).selected 0 t) := by
  change ValidMask use k t (Phase.Relay.mask m (selected q t.log))
  have step : Phase.Relay.Replaced (selected q t.log) t.dag t.log := by
    rw [run.log] at serial ⊢
    exact replaced run.order serial
  have delivered : Phase.Relay.Reached (selected q t.log) t.log := by
    rw [run.log] at serial ⊢
    exact reached serial
  refine ⟨?_,Phase.Relay.usable_of_suffix real safe step (delivered.suffix real)⟩
  rintro i ⟨⟨u,c,_,ask⟩,_⟩
  change selected q t.log i = true
  rw [run.log] at serial ask ⊢
  obtain ⟨r,hit,on⟩ := challenged ask
  exact (selected_eq serial hit).trans on

variable {Ω : Type} {P : Suite} {n : Nat}

theorem accepts (q k : Nat) (D : Data (User m) Ω P n) (f : Transform Ω n) (x : Ω)
    (y : Nat → Bits n) (w : Nat → Bool) (good : (a :: xs).Nodup)
    (ok : Listed (a :: xs) jobs) (judge : Round.Judge (User m) P n) :
    let t := (D.derived f).game.run (player a xs jobs judge) k w (x,y)
    Game.Accept k true t → (feature m q).Accepts use k (table m q) (Public.visible t) := by
  intro t win
  have run := (derived k D f x y w good ok judge).1
  refine ⟨0,?_⟩
  rw [compiled]
  exact run.valid (serial_derived D f _ k w (x,y)) (Timing.actual_derived D k (x,y) w _ f) win.1

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation
