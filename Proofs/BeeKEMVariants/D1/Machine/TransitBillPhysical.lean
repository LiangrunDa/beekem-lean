module

public import Proofs.BeeKEMVariants.D1.Stream.Coupled
public import Proofs.BeeKEMVariants.D1.Machine.TransitBillCalls

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Bill
open Stage Feedback D1Wire

variable {z M Q : ℕ} {A : Type} {p : ℕ → ℕ}
    {i : Fin (q z+1)} {req : Request (Fin (m z+1))}
    {I : Inputs S W m q r} {g : Labels} {a : Program}
    {x : Bits (s z)} {y : Bits (t z)}
    {v : Live.Wide.Select.Meter.Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A}
    {X : Side.Supply S q m z}
    {tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A)}

variable {d : Fin (m z+1)} {j : ℕ}

variable {B : ℕ → Type} {V : Side.Family P bits m r B}
    {k : ℕ} {w : ℕ → Bool} {u : Bits (r z)} {clock : Side.Clock bits q z}
    {J : Birth.Addr (q z+1) (m z+1) → Bits (bits z)}

variable {tag : Labels}

variable {n l : ℕ} {stream : Fin (q z+1) → ℕ → Bool}
    {device : Client (m z+1) Word Word Word (Side.Memo (B z))}

theorem total (h : Routing.Match I g a V k w u x y clock X p J) (fit : Send.fits S W p)
    (ph : Stream.Physical I (Stage.anchorAt m z)
      (Routing.client S W g a x y (V z u) q p) device k w clock stream X J (p z))
    (sim : Stream.Simulates S W z (Routing.client S W g a x y (V z u) q p) device)
    (le : n ≤ q z+1) (cover : n ≤ l) :
    let tr := Routing.witness (W:=W) g a V k u x y X p J
    Stream.total I device (Stage.anchorAt m z) k w clock stream (padded id (p z)) n (g.group z)
        (mainTags g (p z) (List.ofFn x) W tr l) (auxTags g (List.ofFn x) tr l) =
      partSum (fun i ↦ (packet I g a V k w u x y clock X p J i).length) n := by
  intro tr
  exact (ph.toAccount.toWitness.total_eq sim (g.group z) _ n le _
    (key:=padded id (p z)) (fit z)).trans (packet_total h fit le cover)

theorem posted_raw (h : Routing.Aligned I g a x y v X tr p)
    {e : Variants.C1.Event (Fin (m z+1))} (pub : tr.Posted i e) (before : i.val < l) :
    raw tr i = (Meta.submit I tr X i e (padded id (p z)) (g.group z)
      (Meta.tagAt tr (mainTags g (p z) (List.ofFn x) W tr l) i e)).value := by
  obtain ⟨req,_,cmd,_⟩ := Stage.Index.origin pub
  rw [raw,cmd]
  exact from_post h pub before

theorem issued_raw (h : Routing.Aligned I g a x y v X tr p)
    {rs : List Head.Link} (issue : Send.Issued tr i d rs) (before : i.val < l) :
    raw tr i = Meta.encode tr.anchor (Meta.letter (tr.idx i).state (g.group z)
      (auxTags g (List.ofFn x) tr l) (Meta.issued tr i d rs)) := by
  obtain ⟨j,got⟩ := issued_received tr issue
  rw [raw]
  cases cmd : tr.cmd i with
  | inl _ => simp [Send.received,cmd,Stage.Index.plan] at got
  | inr _ => exact from_issue h issue before

theorem primary_eq (h : Routing.Match I g a V k w u x y clock X p J) (fit : Send.fits S W p)
    (ph : Stream.Physical I (Stage.anchorAt m z)
      (Routing.client S W g a x y (V z u) q p) device k w clock stream X J (p z))
    (sim : Stream.Simulates S W z (Routing.client S W g a x y (V z u) q p) device)
    {e : Variants.C1.Event (Fin (m z+1))}
    (pub : (Routing.witness (W:=W) g a V k u x y X p J).Posted i e)
    (before : i.val < l) :
    let tr := Routing.witness (W:=W) g a V k u x y X p J
    let tags := mainTags g (p z) (List.ofFn x) W tr l
    (Stream.primary I device (Stage.anchorAt m z) k w clock stream (padded id (p z))
      (g.group z) tags i).map (fun o ↦ o.value) =
        some (packet I g a V k w u x y clock X p J i) := by
  intro tr tags
  have eq := ph.toAccount.toWitness.primary sim (g.group z) tags
    (key:=padded id (p z)) pub (fit z)
  erw [eq,Option.map_some,packet_eq h]
  exact congrArg some (posted_raw (h.aligned fit) pub before).symm

end Bill
end BeeKEMVariants.Dynamic.D1Transit
