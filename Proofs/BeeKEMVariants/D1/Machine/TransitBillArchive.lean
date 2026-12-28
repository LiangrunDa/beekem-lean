module

public import Proofs.BeeKEMVariants.D1.Machine.TransitBillPhysical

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
    {rs : List Head.Link}

theorem retained (h : Routing.Aligned I g a x y v X tr p)
    (issue : Send.Issued tr i d rs) (before : i.val < n) (le : n ≤ q z+1) (cover : n ≤ l) :
    Meta.issued tr i d rs ∈ Meta.papers tr n d ∧
    Meta.encode tr.anchor (Meta.letter (tr.base n).state (g.group z)
      (auxTags g (List.ofFn x) tr l) (Meta.issued tr i d rs)) = raw tr i := by
  obtain ⟨j,got⟩ := issued_received tr issue
  have mem : Meta.issued tr i d rs ∈ (Meta.afterStation tr i d).files := by
    unfold Send.Issued at issue
    rw [issue]
    exact List.mem_cons_self
  have earlier : i.val+1 ≤ n := before
  refine ⟨Meta.retain tr earlier le d mem,?_⟩
  rw [issued_raw h issue (before.trans_le cover)]
  unfold Meta.letter
  erw [Meta.stored_stable tr earlier le (y:=d) mem,Meta.received_stable tr got mem]

theorem auxiliary_eq (h : Routing.Match I g a V k w u x y clock X p J) (fit : Send.fits S W p)
    (ph : Stream.Physical I (Stage.anchorAt m z)
      (Routing.client S W g a x y (V z u) q p) device k w clock stream X J (p z))
    (sim : Stream.Simulates S W z (Routing.client S W g a x y (V z u) q p) device)
    (issue : Send.Issued (Routing.witness (W:=W) g a V k u x y X p J) i d rs)
    (before : i.val < n) (le : n ≤ q z+1) (cover : n ≤ l) :
    let tr := Routing.witness (W:=W) g a V k u x y X p J
    let notes := (Stream.tracking I device (Stage.anchorAt m z) k w clock stream n).2
    let tags := auxTags g (List.ofFn x) tr l
    Meta.issued tr i d rs ∈ (notes.site d).files ∧
      Meta.encode (Stage.anchorAt m z) (Meta.letter notes.idx.state (g.group z) tags
        (Meta.issued tr i d rs)) = packet I g a V k w u x y clock X p J i := by
  dsimp only
  erw [ph.toAccount.toWitness.tracks sim n le,packet_eq h]
  exact retained (h.aligned fit) issue before le cover

theorem empty_raw (h : Routing.Aligned I g a x y v X tr p)
    (no : ∀ e, ¬tr.Posted i e) (empty : ∀ d rs, ¬Send.Issued tr i d rs) :
    raw tr i = [] := by
  rw [raw]
  cases cmd : tr.cmd i with
  | inl _ => rfl
  | inr r =>
    by_cases got : ∃ d j, Send.received tr i d j
    · obtain ⟨d,j,recv⟩ := got
      rcases (h.steps i r cmd).delivery d j recv with ⟨_,silent⟩ | ⟨rs,_,_,issued,_⟩
      · exact silent
      exact (empty d rs issued).elim
    exact (h.steps i r cmd).silent no (fun d ↦ not_exists.mp (not_exists.mp got d))

theorem archived_iff (h : Routing.Match I g a V k w u x y clock X p J) (fit : Send.fits S W p)
    (ph : Stream.Physical I (Stage.anchorAt m z)
      (Routing.client S W g a x y (V z u) q p) device k w clock stream X J (p z))
    (sim : Stream.Simulates S W z (Routing.client S W g a x y (V z u) q p) device)
    (le : n ≤ q z+1) (cover : n ≤ l) (d : Fin (m z+1))
    (note : Head.Note (Fin (m z+1)) Unit) :
    let tr := Routing.witness (W:=W) g a V k u x y X p J
    let notes := (Stream.tracking I device (Stage.anchorAt m z) k w clock stream n).2
    let tags := auxTags g (List.ofFn x) tr l
    note ∈ (notes.site d).files ↔
      ∃ i, i.val < n ∧ ∃ rs, Send.Issued tr i d rs ∧ note = Meta.issued tr i d rs ∧
        Meta.encode (Stage.anchorAt m z) (Meta.letter notes.idx.state (g.group z) tags note) =
          packet I g a V k w u x y clock X p J i := by
  intro tr notes tags
  constructor
  · intro mem
    have old : note ∈ Meta.papers tr n d := by
      unfold notes at mem
      erw [ph.toAccount.toWitness.tracks sim n le] at mem
      exact mem
    obtain ⟨i,lt,j,rs,_,issued,rfl⟩ := Meta.inserted tr (y:=d) le note old
    exact ⟨i,lt,rs,issued,rfl,(auxiliary_eq h fit ph sim (rs:=rs) issued lt le cover).2⟩
  rintro ⟨i,lt,rs,issued,rfl,_⟩
  exact (auxiliary_eq h fit ph sim issued lt le cover).1

end Bill
end BeeKEMVariants.Dynamic.D1Transit
