module

public import Proofs.BeeKEMVariants.D1.Machine.TransitRelay

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Routing

open Stage Feedback Head.LocalName

def counter (req reply : Word) : Word :=
  if Inspect.qTag req = 7 then
    if Inspect.qTag reply = 4 then (left (right (right req))).take reply.length else []
  else []

@[fun_prop] theorem counter_time {X : Type} {e : X ↪ Word} {req reply : X → Word}
    (hr : ComputableInPolyTime req e encBits) (hp : ComputableInPolyTime reply e encBits) :
    ComputableInPolyTime (fun x ↦ counter (req x) (reply x)) e encBits := by
  exact ((Inspect.qTag_time hr).decide_eq' (.const 7)).ite_decide
    (((Inspect.qTag_time hp).decide_eq' (.const 4)).ite_decide
      (take_time (left_time (right_time (right_time hr))) (length_bits.comp hp)) (.const []))
    (.const [])

theorem length (req reply : Word) : (counter req reply).length ≤ reply.length := by
  unfold counter
  split
  · split
    · rw [List.length_take]
      exact min_le_left ..
    exact Nat.zero_le _
  exact Nat.zero_le _

theorem name_bound {U : Type} [DecidableEq U] {st : Ledger.State U} {u : U} {c j : ℕ}
    (found : st.index u c = some j) : 0 < c ∧ c ≤ j+2 := by
  obtain ⟨v,_,atV⟩ := Option.bind_eq_some_iff.mp found
  have equal := congrArg Prod.snd (index_iff_key.mp atV).2
  simp only [Head.LocalName.key,History.countOf,History.sentOf,List.length_reverse,
    Finset.length_sort] at equal
  have sub : st.hist.dag.past j ⊆ Finset.range j := fun _ h ↦ Finset.mem_range.mpr
    (st.hist.dag.ranked h)
  have h := Finset.card_le_card sub
  rw [Finset.card_range] at h
  have l : (History.authoredOf st.hist.event (st.hist.dag.past j) (st.hist.event j).author).card ≤
      (st.hist.dag.past j).card := Finset.card_filter_le _ _
  unfold History.base at equal
  split at equal <;> omega

theorem counter_eq {M c j : ℕ} {u x : Fin (M+1)} (hc : c ≤ j+2) :
    counter (requestCode (.deliver u c x)) (D1Port.delivered j) = encNat c := by
  have len : (encNat c).length ≤ j+2 := by
    rw [encNat_apply,Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (lt_of_le_of_lt hc Nat.lt_two_pow_self)
  simp only [counter,Inspect.qTag,requestCode,D1Port.delivered,D1Port.item,unaryWord,
    left_pair,right_pair,size_unary,↓reduceIte]
  exact List.take_of_length_le (by rw [size_pair,size_unary,size_unary]; omega)

theorem counter_declined {M : ℕ} (req : Request (Fin (M+1))) (reply : Word)
    (no : ack true reply = [false]) :
    counter (requestCode req) reply = [] := by
  have bad : Inspect.qTag reply ≠ 4 := by simpa [ack] using no
  simp [counter,bad]

def stamp (f : Side.Feed) : Side.Feed where
  start := f.start
  tick x :=
    let a := f.tick x
    (a.1,pair a.2 (counter x.2.1 x.2.2))

variable {f : Side.Feed}

theorem stamp_time (hf : f.Time) : (stamp f).Time := by
  have b := ComputableInPolyTime.id' (encIn := encProd encBits (encProd encBits encBits))
  exact ⟨hf.start,hf.tick.fst'.prod
    (pair_time hf.tick.snd' (counter_time b.snd'.fst' b.snd'.snd'))⟩

theorem original {z n i : ℕ} {x : Word} {out : Word × Word}
    (seen : Side.Seen (stamp f) z x n i out) :
    ∃ a, a.1 = out.1 ∧ out.2.length ≤ 2*a.2.length+1+n ∧ Side.Seen f z x n i a := by
  induction seen with
  | first =>
    refine ⟨f.start (z,x),rfl,?_,.first⟩
    dsimp only [stamp]
    omega
  | @next i prior _ req reply le ih =>
    obtain ⟨a,eq,_,before⟩ := ih
    refine ⟨_,?_,?_,before.next req reply le⟩
    · rw [eq]; rfl
    rw [eq,stamp]
    simp only [size_pair]
    have := length req reply
    omega

theorem stamp_fast (hf : f.Fast s q) : (stamp f).Fast s q := by
  obtain ⟨tf,b,pb,bf⟩ := hf
  refine ⟨stamp_time tf,fun n ↦ 2*b n+1+n,by fun_prop,?_⟩
  intro z x n hz hs i hi out seen
  obtain ⟨a,eq,le,prior⟩ := original seen
  obtain ⟨l,r⟩ := bf z x n hz hs i hi a prior
  rw [←eq]
  dsimp only
  constructor <;> omega

def network (s m q p : ℕ → ℕ) (g : Labels) (a : Program) :=
  cascade true s (stamp (Send.machine g m q p).feed) (archive m a)

theorem network_fast {p : ℕ → ℕ} (g : Labels) (a : Program)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hp : ComputableInPolyTime p encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary) (t : ℕ → ℕ) :
    (network s m q p g a).Fast (Side.total s t) q :=
  cascade_fast true hs (stamp_fast (Send.fast g hm hq hp _)) (archive_fast hm hq a t)

end Routing
end BeeKEMVariants.Dynamic.D1Transit
