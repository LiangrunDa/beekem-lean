module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoFill

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

structure State where
  free : Nat
  member : Prop
  near : Prop

namespace State

variable {a c : State}

def drop (a : State) : State := ⟨a.free,False,False⟩

noncomputable def join (a : State) : State := by
  classical
  exact if a.member then a else ⟨a.free-1,True,0 < a.free⟩

def consume (a : State) : State := ⟨a.free-1,a.member,a.near⟩

structure Before (a c : State) : Prop where
  free : a.free ≤ c.free
  present : a.member → c.member
  near : a.near → c.near
  returnNear : ¬ a.member → 0 < a.free → c.member → c.near

theorem Before.refl (a : State) : Before a a :=
  ⟨le_rfl,id,id,fun no _ yes ↦ (no yes).elim⟩

theorem Before.trans {b : State} (ab : Before a b) (bc : Before b c) : Before a c := by
  refine ⟨ab.free.trans bc.free,bc.present ∘ ab.present,bc.near ∘ ab.near,?_⟩
  intro no room yes
  by_cases hb : b.member
  · exact bc.near (ab.returnNear no room hb)
  exact bc.returnNear hb (room.trans_le ab.free) yes

theorem Before.join (h : Before a c) : Before a.join c.join := by
  classical
  unfold State.join
  by_cases ha : a.member
  · rw [ite_eq_left ha,ite_eq_left (h.present ha)]
    exact h
  rw [ite_eq_right ha]
  split
  · rename_i hc
    exact ⟨(Nat.sub_le _ _).trans h.free,fun _ ↦ hc,fun pos ↦ h.returnNear ha pos hc,
      fun no ↦ (no trivial).elim⟩
  · exact ⟨Nat.sub_le_sub_right h.free _,id,fun pos ↦ lt_of_lt_of_le pos h.free,
      fun no ↦ (no trivial).elim⟩

theorem Before.consume (h : Before a c) : Before a.consume c.consume :=
  ⟨Nat.sub_le_sub_right h.free _,h.present,h.near,
    fun no pos ↦ h.returnNear no (lt_of_lt_of_le pos (Nat.sub_le _ _))⟩

theorem Before.consume_left (h : Before a c) : Before a.consume c :=
  ⟨(Nat.sub_le _ _).trans h.free,h.present,h.near,
    fun no pos ↦ h.returnNear no (lt_of_lt_of_le pos (Nat.sub_le _ _))⟩

def Recent (a : State) := 0 < a.free → a.member → a.near

theorem Recent.join (h : Recent a) : Recent a.join := by
  classical
  rw [State.join]
  split
  · exact h
  exact fun pos _ ↦ lt_of_lt_of_le pos (Nat.sub_le _ _)

theorem Recent.consume (h : Recent a) : Recent a.consume :=
  fun pos ↦ h (lt_of_lt_of_le pos (Nat.sub_le _ _))

theorem Recent.drop_le (h : Recent a) : Before a.drop a :=
  ⟨le_rfl,False.elim,False.elim,fun _ ↦ h⟩

end State

end Proofs.BeeKEM.Security.Proximity
