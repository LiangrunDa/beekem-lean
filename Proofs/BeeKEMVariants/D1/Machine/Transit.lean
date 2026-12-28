module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackSend

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

def schedule (visible : Bool) (req : Word) :=
  if visible then
    if Inspect.qTag req = 7 then pair (left (right req)) (right (right (right req))) else []
  else []

def ack (visible : Bool) (reply : Word) : Word :=
  if visible then [decide (Inspect.qTag reply = 4)] else []

def packet (visible : Bool) (pub reply : Word) := pair pub (ack visible reply)

variable {z M : ℕ}

theorem scheduled (req : Request (Fin (M+1))) :
    schedule true (requestCode req) =
      match req with
      | .deliver u _ x => pair (encUnary u.val) (encUnary x.val)
      | _ => [] := by
  cases req <;> simp only [schedule,requestCode,Inspect.qTag,ite_true,left_pair,right_pair,
    size_unary] <;> rfl

theorem schedule_length (visible : Bool) (req : Request (Fin (M+1))) :
    (schedule visible (requestCode req)).length ≤ 3*M+1 := by
  cases visible
  · exact Nat.zero_le _
  rw [scheduled]
  cases req <;> simp only [List.length_nil,size_pair,size_unary] <;> omega

theorem acknowledged (S : Setup P bits) (W : Wire P) (z : ℕ)
    (a : Stage.Reply M (P z).PK (P z).SK (Bits (bits z))) :
    ack true (D1Port.replyCode S W z a) =
      match a with
      | .delivered _ => [true]
      | _ => [false] := by
  cases a <;>
    simp only [ack,D1Port.replyCode,D1Port.ready,D1Port.denied,D1Port.created,
      D1Port.published,D1Port.delivered,D1Port.snapshot,D1Port.read,D1Port.item,
      Inspect.qTag,unaryWord,left_pair,size_unary,ite_true] <;> rfl

theorem packet_length (visible : Bool) (pub reply : Word) :
    (packet visible pub reply).length ≤ 2*pub.length+2 := by
  rw [packet,size_pair]
  cases visible <;> simp [ack]

def combine (a b : Word × Word) : Word × Word :=
  (pair a.1 b.1,pair a.2 b.2)

def cascade (visible : Bool) (s : ℕ → ℕ) (f g : Side.Feed) : Side.Feed where
  start x :=
    let a := f.start (x.1,x.2.take (s x.1))
    let b := g.start (x.1,x.2.drop (s x.1))
    combine a b
  tick x :=
    let a := f.tick (left x.1,x.2.1,x.2.2)
    let b := g.tick (right x.1,schedule visible x.2.1,packet visible a.2 x.2.2)
    combine a b

variable (visible : Bool) (s : ℕ → ℕ) (f g : Side.Feed)

theorem start (z : ℕ) (x : Bits (s z)) (y : Bits (t z)) :
    (cascade visible s f g).start (z,List.ofFn x ++ List.ofFn y) =
      combine (f.start (z,List.ofFn x)) (g.start (z,List.ofFn y)) := by
  have take : (List.ofFn x ++ List.ofFn y).take (s z) = List.ofFn x := by
    simpa only [List.length_ofFn] using List.take_left (l₁ := List.ofFn x) (l₂ := List.ofFn y)
  have drop : (List.ofFn x ++ List.ofFn y).drop (s z) = List.ofFn y := by
    simpa only [List.length_ofFn] using List.drop_left (l₁ := List.ofFn x) (l₂ := List.ofFn y)
  simp only [cascade,take,drop]

theorem tick (a b req reply : Word) :
    let out := f.tick (a,req,reply)
    (cascade visible s f g).tick (pair a b,req,reply) =
      combine out (g.tick (b,schedule visible req,packet visible out.2 reply)) := by
  simp only [cascade,left_pair,right_pair]

open Finset
open scoped BigOperators

theorem independent (z : ℕ) (score : Word × Word → ℝ) :
    (𝔼 v : Bits (s z+t z), score ((cascade visible s f g).start (z,List.ofFn v))) =
      𝔼 x : Bits (s z), 𝔼 y : Bits (t z),
        score (combine (f.start (z,List.ofFn x)) (g.start (z,List.ofFn y))) := by
  refine Eq.trans ?_ (Fintype.expect_prod_type (fun v : Bits (s z) × Bits (t z) ↦
    score (combine (f.start (z,List.ofFn v.1)) (g.start (z,List.ofFn v.2)))))
  apply Fintype.expect_equiv (Product.cut (s z) (t z))
  intro v
  obtain ⟨⟨x,y⟩,rfl⟩ := (Product.cut (s z) (t z)).symm.surjective v
  rw [KeyLaw.pack_cut,Equiv.apply_symm_apply,start]

end BeeKEMVariants.Dynamic.D1Transit
