module

public import Proofs.BeeKEM.Security.CommonPackFeature

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature

open Cost (Tick ViewBound)
open Pack.Meter (Routine)

variable {m q B W p : Nat}

structure Program (F : Feature m q W) where
  run : Slot q → List (Query (User m)) → Tick (Fin W)
  value : ∀ s xs, (run s xs).value = F.get s xs

variable {F : Feature m q W} (D : Program F)

def Program.Within (p : Nat) : Prop :=
  ∀ s xs, xs.length ≤ q+1 → ViewBound xs (q+1) → (D.run s xs).steps ≤ p

variable (T : Table m q B W)

def Table.routine : Routine (T.online F) where
  initial i u := ⟨T.initial[i.val][u.val],4⟩
  read i s xs :=
    let n := D.run s xs
    ⟨T.bits[i.val][s.val][n.value.val],n.steps+6⟩
  initial_value _ _ := rfl
  read_value i s xs := by simp only [Table.online,D.value]

theorem Table.within (cheap : D.Within p) : (T.routine D).Within (p+6) := by
  constructor
  · exact fun _ _ ↦ (show 4 ≤ 6 from by decide).trans (Nat.le_add_left _ _)
  exact fun s i xs len views ↦ Nat.add_le_add_right (cheap i xs len views) 6

def storage (m q B W : Nat) := B*(m+1) + B*(q+1)*W

theorem storage_poly {m q B W : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pb : PolyBound B) (pw : PolyBound W) :
    PolyBound (fun z ↦ storage (m z) (q z) (B z) (W z)) :=
  let one := PolyBound.const 1
  (pb.mul (pm.add one)).add ((pb.mul (pq.add one)).mul pw)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature
