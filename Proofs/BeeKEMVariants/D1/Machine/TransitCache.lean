module

public import Proofs.BeeKEMVariants.D1.Machine.TransitFast

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

structure Program where
  read : Word → Word
  time : ComputableInPolyTime read encBits encBits

def state (z : ℕ) (seed cache : Word) := pair (pair (encUnary z) seed) cache

def entry (plan body cache : Word) := pair (pair plan body) cache

def limit (m : ℕ → ℕ) (z : ℕ) := 3*m z+1

def save (m : ℕ → ℕ) (x : Word × Word × Word) :=
  let header := left x.1
  let z := Inspect.qTag header
  pair header (entry (x.2.1.take (limit m z)) x.2.2 (right x.1))

def emit (a : Program) (mem : Word) := (mem,a.read mem)

def archive (m : ℕ → ℕ) (a : Program) : Side.Feed where
  start x := emit a (state x.1 x.2 [])
  tick x := emit a (save m x)

theorem save_eq (m : ℕ → ℕ) (z : ℕ) (seed cache plan body : Word) :
    save m (state z seed cache,plan,body) =
      state z seed (entry (plan.take (limit m z)) body cache) := by
  simp only [save,state,Inspect.qTag,left_pair,right_pair,size_unary]

theorem save_request (m : ℕ → ℕ) (z : ℕ) (seed cache body : Word) (visible : Bool)
    (req : Request (Fin (m z+1))) :
    save m (state z seed cache,schedule visible (requestCode req),body) =
      state z seed (entry (schedule visible (requestCode req)) body cache) := by
  rw [save_eq,limit,List.take_of_length_le (schedule_length visible req)]

theorem archive_time (hm : ComputableInPolyTime m encUnary encUnary)
    (a : Program) : (archive m a).Time := by
  constructor
  · have b := ComputableInPolyTime.id' (encIn := encProd encUnary encBits)
    have mem := pair_time (pair_time (TreeStack.unary_time b.fst') b.snd')
      (ComputableInPolyTime.const ([] : Word))
    exact mem.prod (a.time.comp mem)
  have x := ComputableInPolyTime.id' (encIn := encProd encBits (encProd encBits encBits))
  have tag := left_time x.fst'
  have z := Inspect.qTag_time tag
  have n := unary_add' (unary_mul' (.const 3) (hm.comp z)) (.const 1)
  have body := pair_time (take_time x.snd'.fst' n) x.snd'.snd'
  have mem := pair_time tag (pair_time body (right_time x.fst'))
  exact mem.prod (a.time.comp mem)

def line (m : ℕ → ℕ) (z n : ℕ) := 2*(2*limit m z+1+n)+1

theorem archive_seen (m : ℕ → ℕ) (a : Program) {z n i : ℕ} {seed : Word}
    {out : Word × Word} (seen : Side.Seen (archive m a) z seed n i out) :
    ∃ cache, out = emit a (state z seed cache) ∧ cache.length ≤ i*line m z n := by
  induction seen with
  | first => exact ⟨[],rfl,Nat.zero_le _⟩
  | @next i y _ req reply le ih =>
    obtain ⟨cache,rfl,bound⟩ := ih
    refine ⟨entry (req.take (limit m z)) reply cache,?_,?_⟩
    · simp only [archive,emit,save_eq]
    simp only [entry,size_pair,List.length_take,Nat.succ_mul]
    unfold line at *
    omega

def budget (c d h l n : ℕ) :=
  2*(2*n+1+n)+1 + (h*(n+1)^l+1)*line (fun x ↦ c*(x+1)^d) n n

theorem state_length {z n c d h l : ℕ} {seed cache : Word}
    (hz : z ≤ n) (hs : seed.length ≤ n)
    (hm : m z ≤ c*(z+1)^d)
    (hq : q z ≤ h*(z+1)^l)
    (bound : cache.length ≤ (q z+1)*line m z n) :
    (state z seed cache).length ≤ budget c d h l n := by
  have h1 : m z ≤ c*(n+1)^d :=
    hm.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hz) d))
  have h2 : q z ≤ h*(n+1)^l :=
    hq.trans (Nat.mul_le_mul_left h (Nat.pow_le_pow_left (Nat.succ_le_succ hz) l))
  have hl : line m z n ≤ line (fun x ↦ c*(x+1)^d) n n := by
    dsimp only [line,limit]
    omega
  have h3 := bound.trans (Nat.mul_le_mul (Nat.succ_le_succ h2) hl)
  simp only [state,size_pair,size_unary,budget]
  exact Nat.add_le_add (by omega) h3

theorem archive_fast (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary) (a : Program) (t : ℕ → ℕ) :
    (archive m a).Fast t q := by
  obtain ⟨c,d,cm⟩ := hm.polyBounded_length.exists_le
  obtain ⟨h,l,hq'⟩ := hq.polyBounded_length.exists_le
  obtain ⟨u,v,read⟩ := a.time.polyBounded_length.exists_le
  refine ⟨archive_time hm a,fun n ↦ budget c d h l n + u*(budget c d h l n+1)^v,?_,?_⟩
  · unfold budget line limit
    fun_prop
  intro z seed n hz hs i hi out seen
  obtain ⟨cache,rfl,cacheLen⟩ := archive_seen m a seen
  have cm' := cm z
  have hq'' := hq' z
  simp only [size_unary] at cm' hq''
  have len : (List.ofFn seed).length ≤ n := by simpa only [List.length_ofFn] using hs
  have mem := state_length hz len cm' hq'' (cacheLen.trans (Nat.mul_le_mul_right _ hi))
  have note := read (state z (List.ofFn seed) cache)
  simp only [encBits_apply] at note
  exact ⟨mem.trans (Nat.le_add_right ..),
    (note.trans (Nat.mul_le_mul_left u (Nat.pow_le_pow_left (Nat.succ_le_succ mem) v))).trans
      (Nat.le_add_left ..)⟩

end BeeKEMVariants.Dynamic.D1Transit
