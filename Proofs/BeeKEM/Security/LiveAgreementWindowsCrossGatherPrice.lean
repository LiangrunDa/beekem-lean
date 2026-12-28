module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open SingleChallenge IdealSecret Live.Wave Live.Growing
open Live.Growing.RepeatedRecovery

variable {U Ω : Type} {P : Suite} {n m q k r : Nat} {a x : U} {xs : List U}
    {i j : Nat} {v : View} {g d : Public.Group U P}

open Wide
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Phase.Traffic.Checkpoints.Check.Paths (Path)

namespace Adaptive

variable {σ : Type} {a : User m} {xs : List (User m)} {d u : Nat}

def firstCount (s : Nat) := 1+s+s*(s+1)/2 + (s*2+s*s) + (2+s)

def laterCount (s r : Nat) := (s+1)*r+(s+1)

def capacity (s r : Nat) := firstCount s + laterCount s r

theorem first_count (a : User m) (xs : List (User m)) :
    (start a xs).length = firstCount xs.length := by
  have sub : xs ⊆ a :: xs := fun {_} h ↦ List.mem_cons_of_mem _ h
  simp only [start,wave,pivot,List.length_append,Wave.setup_length,Broadcast.send_length,
    Broadcast.relay_length _ _ _ sub,List.length_cons,Nat.add_sub_cancel,request,List.length_nil,
    sendTo,List.length_map,firstCount]

theorem later_count (a : User m) (xs : List (User m)) (r : Nat) :
    (finish a xs r).length = laterCount xs.length r := by
  simp only [finish,List.length_append,Broadcast.moves_length,Broadcast.expose,
    List.length_map,List.length_cons,laterCount]

theorem count (a : User m) (xs : List (User m)) (r : Nat) :
    (requests a xs r).length = capacity xs.length r := by
  rw [requests,List.append_assoc]
  change (start a xs ++ finish a xs r).length = _
  rw [List.length_append,first_count,later_count]
  rfl

theorem poly {s r : Nat → Nat} (ps : PolyBound s) (pr : PolyBound r) :
    PolyBound (fun z ↦ capacity (s z) (r z)) := by
  have plus := ps.add (PolyBound.const 1)
  have first := (((PolyBound.const 1).add ps).add (ps.mul plus)).add
    ((ps.mul (PolyBound.const 2)).add (ps.mul ps))
  have all := (first.add ((PolyBound.const 2).add ps)).add ((plus.mul pr).add plus)
  obtain ⟨c,z,le⟩ := all
  refine ⟨c,z,fun y hy ↦ le_trans ?_ (le y hy)⟩
  dsimp only [capacity,firstCount,laterCount]
  have := Nat.div_le_self (s y * (s y+1)) 2
  omega

theorem bound_both (room : capacity xs.length (r+1) ≤ d) (b : Bool) :
    (start a xs).length + (finish a xs (rounds r b)).length ≤ d := by
  rw [first_count,later_count]
  unfold capacity laterCount at *
  rw [Nat.mul_succ] at room
  cases b <;> simp only [rounds,ite_true,Bool.false_eq_true,ite_false,Nat.mul_succ] <;> omega

theorem available (a : User m) (xs : List (User m)) : start a xs ≠ [] := by
  intro eq
  have := first_count a xs
  rw [eq,List.length_nil] at this
  unfold firstCount at this
  omega

def loadBound (d : Nat) := 12*d+9

theorem load_steps (D : Decisions P n m σ) (a : User m)
    (room : capacity xs.length (r+1) ≤ d) :
    (load D (text a xs r)).steps ≤ loadBound d := by
  have small := bound_both (a := a) room false
  have large := bound_both (a := a) room true
  change (start a xs).length + (finish a xs r).length ≤ d at small
  change (start a xs).length + (finish a xs (r+1)).length ≤ d at large
  simp only [load,text,(copied _).2,loadBound]
  omega

theorem load_poly {q : Nat → Nat} (pq : PolyBound q) :
    PolyBound (fun z ↦ loadBound (q z+1)) :=
  ((PolyBound.const 12).mul (pq.add (PolyBound.const 1))).add (PolyBound.const 9)

theorem price_poly {u : Nat → Nat} (pu : PolyBound u) :
    PolyBound (fun z ↦ price (u z)) := (pu.add pu).add (PolyBound.const 12)

end Adaptive

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
