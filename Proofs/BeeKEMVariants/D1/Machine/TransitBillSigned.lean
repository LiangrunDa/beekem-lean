module

public import Proofs.BeeKEMVariants.D1.Machine.TransitBillArchive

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

structure Signed (I : Inputs S W m q r) (g : Labels) (cap : ℕ) (seed : Word)
    (tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A))
    (device : Client (m z+1) Word Word Word (Side.Memo A))
    (k : ℕ) (w : ℕ → Bool) (clock : Side.Clock bits q z) (stream : Fin (q z+1) → ℕ → Bool)
    (out : Fin (q z+1) → Word) (main aux : Meta.Tags (m z+1)) (n : ℕ) : Prop where
  mainLabel : ∀ i : Fin (q z+1), i.val < n → ∀ e, tr.Posted i e →
    Meta.tagAt tr main i e = Send.mainTag g cap seed W tr i e
  auxiliaryLabel : ∀ i : Fin (q z+1), i.val < n → ∀ d rs, Send.Issued tr i d rs →
    aux d (Meta.station tr i d).files.length = Send.auxTag tr g z seed i (Meta.issued tr i d rs)
  publication : ∀ i : Fin (q z+1), i.val < n → ∀ e, tr.Posted i e →
    (Stream.primary I device (Stage.anchorAt m z) k w clock stream (padded id cap)
      (g.group z) main i).map (fun o ↦ o.value) = some (out i)
  letter :
    let notes := (Stream.tracking I device (Stage.anchorAt m z) k w clock stream n).2
    ∀ i : Fin (q z+1), i.val < n → ∀ d rs, Send.Issued tr i d rs →
      Meta.issued tr i d rs ∈ (notes.site d).files ∧
        Meta.encode (Stage.anchorAt m z) (Meta.letter notes.idx.state (g.group z) aux
          (Meta.issued tr i d rs)) = out i
  source :
    let notes := (Stream.tracking I device (Stage.anchorAt m z) k w clock stream n).2
    ∀ d note, note ∈ (notes.site d).files ↔
      ∃ i, i.val < n ∧ ∃ rs, Send.Issued tr i d rs ∧ note = Meta.issued tr i d rs ∧
        Meta.encode (Stage.anchorAt m z) (Meta.letter notes.idx.state (g.group z) aux note) = out i
  quiet : ∀ i : Fin (q z+1), i.val < n → (∀ e, ¬tr.Posted i e) →
    (∀ d rs, ¬Send.Issued tr i d rs) → out i = []
  produced : ∀ f, Meta.Produced tr W n (padded id cap) (g.group z) main aux f ↔
    ∃ i, i.val < n ∧ f.fits ∧ Meta.encode tr.anchor f = out i
  bits_eq :
    Stream.total I device (Stage.anchorAt m z) k w clock stream (padded id cap)
      n (g.group z) main aux = partSum (fun i ↦ (out i).length) n

theorem linked (h : Routing.Match I g a V k w u x y clock X p J) (fit : Send.fits S W p)
    (ph : Stream.Physical I (Stage.anchorAt m z)
      (Routing.client S W g a x y (V z u) q p) device k w clock stream X J (p z))
    (sim : Stream.Simulates S W z (Routing.client S W g a x y (V z u) q p) device)
    (le : n ≤ q z+1) (cover : n ≤ l) :
    let tr := Routing.witness (W:=W) g a V k u x y X p J
    Signed I g (p z) (List.ofFn x) tr device k w clock stream
      (packet I g a V k w u x y clock X p J)
      (mainTags g (p z) (List.ofFn x) W tr l) (auxTags g (List.ofFn x) tr l) n := by
  intro tr
  refine ⟨?_,?_,?_,?_,archived_iff h fit ph sim le cover,?_,
    packet_iff h fit cover,total h fit ph sim le cover⟩
  · intro i lt e pub
    exact main_ok g _ _ _ tr pub (lt.trans_le cover)
  · intro i lt d rs issued
    exact aux_ok g _ tr issued (lt.trans_le cover)
  · intro i lt e pub
    exact primary_eq h fit ph sim pub (lt.trans_le cover)
  · intro notes i lt d rs issued
    exact auxiliary_eq h fit ph sim issued lt le cover
  intro i _ no empty
  exact (packet_eq h i).trans (empty_raw (h.aligned fit) no empty)

theorem coupled {alg : Machine.Program}
    (h : Routing.Match I g a (Side.machine S W m r alg) k w u x y clock X p J)
    (fit : Send.fits S W p)
    (ph : Stream.Physical I (Stage.anchorAt m z)
      (Routing.client S W g a x y (Side.machine S W m r alg z u) q p)
      (Stream.Augmented.observe (Routing.network s m q p g a) z (m z)
        (List.ofFn x ++ List.ofFn y) (List.ofFn u) alg) k w clock stream X J (p z)) :
    let V := Side.machine S W m r alg
    let tr := Routing.witness (W:=W) g a V k u x y X p J
    let machine := Stream.Augmented.observe (Routing.network s m q p g a) z (m z)
        (List.ofFn x ++ List.ofFn y) (List.ofFn u) alg
    ∀ n l, n ≤ q z+1 → n ≤ l →
      Signed I g (p z) (List.ofFn x) tr machine k w clock stream
        (packet I g a V k w u x y clock X p J)
        (mainTags g (p z) (List.ofFn x) W tr l) (auxTags g (List.ofFn x) tr l) n := by
  intro V tr machine n l le cover
  exact linked h fit ph (Stream.Augmented.observes S W (Routing.network s m q p g a) z m r
    (List.ofFn x ++ List.ofFn y) u alg) le cover

theorem all_prefixes {alg : Machine.Program}
    (h : Routing.Match I g a (Side.machine S W m r alg) k w u x y clock X p J)
    (fit : Send.fits S W p)
    (ph : Stream.Physical I (Stage.anchorAt m z)
      (Routing.client S W g a x y (Side.machine S W m r alg z u) q p)
      (Stream.Augmented.observe (Routing.network s m q p g a) z (m z)
        (List.ofFn x ++ List.ofFn y) (List.ofFn u) alg) k w clock stream X J (p z)) :
    let V := Side.machine S W m r alg
    let tr := Routing.witness (W:=W) g a V k u x y X p J
    let machine := Stream.Augmented.observe (Routing.network s m q p g a) z (m z)
        (List.ofFn x ++ List.ofFn y) (List.ofFn u) alg
    ∃ main aux, ∀ n, n ≤ q z+1 →
      Signed I g (p z) (List.ofFn x) tr machine k w clock stream
        (packet I g a V k w u x y clock X p J) main aux n := by
  intro V tr machine
  exact ⟨mainTags g (p z) (List.ofFn x) W tr (q z+1),auxTags g (List.ofFn x) tr (q z+1),
    fun n le ↦ coupled h fit ph n (q z+1) le le⟩

end Bill
end BeeKEMVariants.Dynamic.D1Transit
