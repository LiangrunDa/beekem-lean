module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackObserve

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

open TreeStack (size_pair size_unary)

abbrev Args := Word × Word × Word

def args := encProd encBits (encProd encBits encBits)

structure Channel where
  room : ℕ → ℕ
  initial : ℕ → Word
  update : Args → Word
  notify : Args → Word

structure Channel.Time (c : Channel) : Prop where
  room : ComputableInPolyTime c.room encUnary encUnary
  initial : ComputableInPolyTime c.initial encUnary encBits
  update : ComputableInPolyTime c.update args encBits
  notify : ComputableInPolyTime c.notify args encBits

namespace Channel

variable (c : Channel)

def memo (z : ℕ) (seed state : Word) := pair (encUnary z) (pair seed state)

def store (z : ℕ) (seed state : Word) := memo z seed (state.take (c.room z))

def next (x : Args) :=
  c.store (Inspect.qTag x.1) (left (right x.1)) (c.update x)

def feed : Side.Feed where
  start x := (c.store x.1 x.2 (c.initial x.1),[])
  tick x := (c.next x,c.notify (x.1,c.next x,x.2.2))

theorem start_eq {z : ℕ} {seed : Word} (h : (c.initial z).length ≤ c.room z) :
    c.feed.start (z,seed) = (memo z seed (c.initial z),[]) := by
  simp only [feed,store,List.take_of_length_le h]

theorem next_eq {z : ℕ} {seed state req reply : Word}
    (h : (c.update (memo z seed state,req,reply)).length ≤ c.room z) :
    c.next (memo z seed state,req,reply) =
      memo z seed (c.update (memo z seed state,req,reply)) := by
  simp only [next,store,Inspect.qTag,memo,left_pair,right_pair,size_unary]
  unfold memo at h
  rw [List.take_of_length_le h]

theorem tick_eq {z : ℕ} {seed state req reply new : Word}
    (ok : c.update (memo z seed state,req,reply) = new) (h : new.length ≤ c.room z) :
    c.feed.tick (memo z seed state,req,reply) =
      (memo z seed new,c.notify (memo z seed state,memo z seed new,reply)) := by
  simp only [feed,c.next_eq (ok ▸ h : (c.update (memo z seed state,req,reply)).length ≤ c.room z),ok]

variable {X : Type} {e : X ↪ Word} {a : X → ℕ} {u v : X → Word}

@[fun_prop] theorem store_time (h : c.Time) (ha : ComputableInPolyTime a e encUnary)
    (hu : ComputableInPolyTime u e encBits) (hv : ComputableInPolyTime v e encBits) :
    ComputableInPolyTime (fun x ↦ c.store (a x) (u x) (v x)) e encBits :=
  pair_time (TreeStack.unary_time ha) (pair_time hu (take_time hv (h.room.comp ha)))

theorem time (h : c.Time) : c.feed.Time := by
  have boot := ComputableInPolyTime.id' (encIn := encProd encUnary encBits)
  have step := ComputableInPolyTime.id' (encIn := encProd encBits (encProd encBits encBits))
  have n : ComputableInPolyTime c.next args encBits :=
    c.store_time h (Inspect.qTag_time step.fst') (left_time (right_time step.fst')) h.update
  exact ⟨(c.store_time h boot.fst' boot.snd' (h.initial.comp boot.fst')).prod (.const []),
    n.prod (h.notify.comp (step.fst'.prod (n.prod step.snd'.snd')))⟩

def limit (a b n : ℕ) := 4*n+2+a*(n+1)^b

theorem small {z n a b : ℕ} {seed state : Word} (hz : z ≤ n) (hs : seed.length ≤ n)
    (room : c.room z ≤ a*(z+1)^b) :
    (c.store z seed state).length ≤ limit a b n := by
  have mono : a*(z+1)^b ≤ a*(n+1)^b := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.succ_le_succ hz) b)
  simp only [store,memo,size_pair,size_unary,List.length_take,limit]
  omega

theorem fast (s q : ℕ → ℕ) (time : c.Time) : c.feed.Fast s q := by
  obtain ⟨a,b,room⟩ := time.room.polyBounded_length.exists_le
  obtain ⟨u,v,notify⟩ := time.notify.polyBounded_length.exists_le
  let frame := fun n ↦ 4*limit a b n + n + 3
  refine ⟨c.time time,fun n ↦ limit a b n + u*(frame n)^v,?_,?_⟩
  · unfold frame limit
    fun_prop
  intro z seed n hz hs i hi out seen
  have bound := room z
  simp only [size_unary] at bound
  have len : (List.ofFn seed).length ≤ n := by simpa only [List.length_ofFn] using hs
  have small := fun w ↦ c.small (state := w) hz len bound
  suffices full : (∃ w, out.1 = c.store z (List.ofFn seed) w) ∧
      out.2.length ≤ u*(frame n)^v by
    obtain ⟨⟨w,e⟩,h⟩ := full
    exact ⟨e ▸ (small w).trans (Nat.le_add_right _ _),h.trans (Nat.le_add_left _ _)⟩
  clear hi
  induction seen with
  | first => exact ⟨⟨_,rfl⟩,Nat.zero_le _⟩
  | @next i y _ req reply le ih =>
    obtain ⟨⟨w,hw⟩,_⟩ := ih
    let new := c.next (y.1,req,reply)
    have he : new = c.store z (List.ofFn seed) (c.update (y.1,req,reply)) := by
      simp only [new,next,hw,Inspect.qTag,store,memo,left_pair,right_pair,size_unary]
    refine ⟨⟨_,he⟩,?_⟩
    have old := small w
    rw [← hw] at old
    have fresh := small (c.update (y.1,req,reply))
    rw [← he] at fresh
    have size := notify (y.1,new,reply)
    simp only [args,length_encProd,encBits_apply] at size
    refine size.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    unfold frame
    omega

end Channel

end BeeKEMVariants.Dynamic.Feedback
