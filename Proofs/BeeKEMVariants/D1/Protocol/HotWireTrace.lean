module

public import Proofs.BeeKEMVariants.D1.Protocol.HotWireSupplyRows

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.HotWire

open BeeKEMVariants Security Head.LocalName
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M z : ℕ} {q b : Fin Q} {a x : Fin M} {e : Event (Fin M)} {i n : ℕ}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}

structure Published (X : Embedding.Draws S z (Q*(M+1))) (k : Code Word)
    (group : Word) (main : Meta.Tags M) (b : Fin Q) (e : Event (Fin M)) : Prop where
  sent : Stamp.Broadcast (S := S) tr W b e k group (Meta.tagAt tr main b e)
    (Meta.submit p tr X b e k group (Meta.tagAt tr main b e))
  localStep : Stamp.LocalUpdate tr b e.author (Stamp.fields tr b e)
  count : committed tr b e.author = 1

variable (real : tr.π = Embedding.primitive S z) (honest : tr.lane = Recover.lane S z X)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
include real honest raw ok

theorem published (pub : tr.Posted b e) (group : Word) (main : Meta.Tags M) :
    Published p tr X k group main b e :=
  ⟨Stamp.submit p tr real honest pub raw ok group (Meta.tagAt tr main b e),
    Stamp.posted tr pub,sent_committed tr pub⟩

def Handled (X : Embedding.Draws S z (Q*(M+1))) (k : Code Word)
    (group : Word) (main aux : Meta.Tags M) (q : Fin Q) (a : Fin M) (j : ℕ) (x : Fin M) : Prop :=
  match (tr.idx q).state.index a j with
  | none => Refused tr q ∧ committed tr q x = 0
  | some i => ∃ b u ev xs db,
      Home.Origin tr q.val i b u ev ∧ (a,j) = (ev.author,Home.address tr b ev) ∧
      Published p tr X k group main b ev ∧
      Material tr W q.val b ev k group main aux xs db ∧ Positions tr q.val xs ∧
      let auth := Meta.tagAt tr main b ev
      let out := Meta.submit p tr X b ev k group auth
      Decoded tr W q b ev x k group auth out (a,j) xs db ∧
      Verdict (S := S) tr W q b ev x i k group auth out xs db

theorem handled {j : ℕ} (cmd : tr.cmd q = .inr (.deliver a j x))
    (group : Word) (main aux : Meta.Tags M) :
    Handled p tr X k group main aux q a j x := by
  unfold Handled
  cases idx : (tr.idx q).state.index a j with
  | none =>
    have no := unknown tr cmd idx
    exact ⟨no,none_added tr no x⟩
  | some i =>
    obtain ⟨b,u,ev,src,eq⟩ := Home.at_index tr idx
    have pub : tr.Posted b ev := Index.event_iff.mpr src.actual
    obtain ⟨xs,db,sup⟩ := material tr honest ok pub src.before q.isLt.le group main aux
    have emit := published p tr real honest raw ok pub group main
    exact ⟨b,u,ev,xs,db,src,eq,emit,sup,positions tr pub src.before q.isLt.le sup.supply,
      decoded tr pub src.before sup.supply emit.sent.frame eq,
      verdict tr cmd idx src eq sup.supply emit.sent.frame⟩

omit real honest raw ok in
theorem stopped {bit : Bool} (stop : tr.cmd b = .inl bit) (le : b.val ≤ n) (bound : n ≤ Q) :
    Meta.requests tr n = Meta.requests tr b.val ∧
    Meta.archiveHeaders tr n = Meta.archiveHeaders tr b.val ∧
    Meta.papers tr n = Meta.papers tr b.val ∧
    ∀ q : Fin Q, b.val ≤ q.val → q.val < n →
      (tr.idx q).event (tr.cmd q) = none ∧ ∀ x, committed tr q x = 0 := by
  have eq : Meta.requests tr n = Meta.requests tr b.val := by
    rw [Stamp.requests tr n bound,Stamp.requests tr b.val b.isLt.le]
    exact (Home.stopped tr stop le bound).2.1
  refine ⟨eq,by rw [Meta.archiveHeaders,Meta.archiveHeaders,eq],
    by rw [Meta.papers,Meta.papers,eq],?_⟩
  intro q lower _
  have cmd : tr.cmd q = .inl bit :=
    (congrArg tr.client.move (tr.same q).2.1).trans (Home.stopped tr stop lower q.isLt.le).1
  have no : Refused tr q := refused tr (by rw [cmd]; rfl)
  exact ⟨by rw [cmd]; rfl,none_added tr no⟩

structure Prefix (X : Embedding.Draws S z (Q*(M+1))) (k : Code Word) (n : ℕ)
    (group : Word) (main aux : Meta.Tags M) : Prop where
  state : Home.Prefix tr n
  same : Meta.requests tr n = Home.requests tr n
  names : Head.LocalName.Public (Meta.token M) (tr.base n).state
    (Meta.archiveHeaders tr n) (Meta.papers tr n)
  located : D1Paid.Located (tr.base n).state.hist
  archiveAt : ∀ j, j ≤ n → ∀ y,
    Frames tr W j k group main aux ((archive tr j y).map Packet.aux)
  early : ∀ b : Fin Q, b.val ≤ n → ∀ bit, tr.cmd b = .inl bit →
    Meta.requests tr n = Meta.requests tr b.val ∧
    Meta.archiveHeaders tr n = Meta.archiveHeaders tr b.val ∧
    Meta.papers tr n = Meta.papers tr b.val ∧
    ∀ q : Fin Q, b.val ≤ q.val → q.val < n →
      (tr.idx q).event (tr.cmd q) = none ∧ ∀ x, committed tr q x = 0
  send : ∀ b : Fin Q, b.val < n → ∀ e, tr.Posted b e → Published p tr X k group main b e
  deliver : ∀ q : Fin Q, q.val < n → ∀ a j x, tr.cmd q = .inr (.deliver a j x) →
    Handled p tr X k group main aux q a j x

theorem prefix_at (n : ℕ) (bound : n ≤ Q) (group : Word) (main aux : Meta.Tags M) :
    Prefix p tr X k n group main aux :=
  ⟨Home.prefix_at tr n bound,Stamp.requests tr n bound,D1Paid.material tr bound,
    D1Paid.located_trace tr bound,fun j le y ↦ frames tr honest ok (le.trans bound) group main aux _
      (papers tr j y),
    fun _ le _ stop ↦ stopped tr stop le bound,
    fun _ _ _ pub ↦ published p tr real honest raw ok pub group main,
    fun _ _ _ _ _ cmd ↦ handled p tr real honest raw ok cmd group main aux⟩

omit real honest raw ok

open Cslib Turing.MultiTapeTM

theorem uniform :
    ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧
    ∀ {Q M z : ℕ} {A : Type} (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
      {X : Embedding.Draws S z (Q*(M+1))},
      tr.π = Embedding.primitive S z → tr.lane = Recover.lane S z X →
      ∀ n, n ≤ Q → ∀ group main aux, Prefix p tr X (padded id (cap z)) n group main aux := by
  obtain ⟨cap,time,pub⟩ := D1Wire.public_width p
  refine ⟨cap,time,?_⟩
  intro Q M z A tr X real honest n bound group main aux
  exact prefix_at p tr real honest rfl (pub z) n bound group main aux
end Proofs.BeeKEM.Variants.C1.HotWire
