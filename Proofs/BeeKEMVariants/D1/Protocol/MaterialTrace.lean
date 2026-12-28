module

public import Proofs.BeeKEMVariants.D1.Protocol.MaterialTotal

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Material

open BeeKEMVariants Security Head.LocalName
open Head.Relay
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M z : ℕ} {q b : Fin Q} {a x : Fin M} {e : Event (Fin M)} {i n : ℕ}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}

variable {B : ℕ}

def Handled (X : Embedding.Draws S z (Q*(M+1))) (k : Code Word) (B : ℕ)
    (group : Word) (main aux : Meta.Tags M) (q : Fin Q) (a : Fin M) (j : ℕ) (x : Fin M) : Prop :=
  match (tr.idx q).state.index a j with
  | none =>
      HotWire.Refused tr q ∧ Writes tr B q x [] ∧ log tr (q.val+1) x = log tr q.val x
  | some i => ∃ b u ev xs db,
      Home.Origin tr q.val i b u ev ∧ (a,j) = (ev.author,Home.address tr b ev) ∧
      HotWire.Published p tr X k group main b ev ∧
      HotWire.Material tr W q.val b ev k group main aux xs db ∧
      HotWire.Positions tr q.val xs ∧
      Bill tr B q b ev x xs db ∧ Flow tr B q b ev x i xs db ∧
      Budget tr W q.val k group main aux xs ∧
      let ps := response tr q.val b ev
      Depot.get (Depot.keep ps) (HotWire.refs tr b ev) = (some ps,ps.length) ∧
      ps.length + (names ps).length ≤ Directory.Archive.charged (ps.map Packet.aux) ∧
      Budget tr W q.val k group main aux (ps.map Packet.aux) ∧
      let auth := Meta.tagAt tr main b ev
      let out := Meta.submit p tr X b ev k group auth
      Decoded tr W B q b ev x k group auth out (a,j) xs db ∧
      HotWire.Verdict (S := S) tr W q b ev x i k group auth out xs db
theorem handled {j : ℕ} {group : Word} {main aux : Meta.Tags M}
    (wide : 0 < B) (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (cmd : tr.cmd q = .inr (.deliver a j x))
    (old : HotWire.Handled p tr X k group main aux q a j x) :
    Handled p tr X k B group main aux q a j x := by
  unfold Handled
  unfold HotWire.Handled at old
  cases idx : (tr.idx q).state.index a j with
  | none =>
    have deny := HotWire.unknown tr cmd idx
    exact ⟨deny,writes_of tr wide (put_none tr deny x),by
      rw [next,miss tr cmd idx]
      exact List.append_nil _⟩
  | some i =>
    rw [idx] at old
    obtain ⟨b,u,e,xs,db,src,eq,emit,mat,positions,_,verdict⟩ := old
    have pub : tr.Posted b e := Stage.Index.event_iff.mpr src.actual
    have cost := bill tr wide cmd idx src mat.supply
    have one := verified_slice tr pub src.before q.isLt.le
    refine ⟨b,u,e,xs,db,src,eq,emit,mat,positions,cost,
      flow tr wide cmd idx src eq mat.supply,budget tr mat.frames,
      one.1,one.2,budget tr (HotWire.frames tr honest ok q.isLt.le group main aux _ ?_),
      decoded tr pub cost emit.sent.frame eq,verdict⟩
    intro p hp
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hp
    exact current tr src.before.le q.isLt.le e v mem
structure Station (W : Wire P) (B n : ℕ) (x : Fin M) (k : Code Word)
    (group : Word) (main aux : Meta.Tags M) : Prop where
  received : Budget tr W n k group main aux (packets (log tr n x))
  installed : Confirmed tr n (front tr n x).state (packets (log tr n x))
  census : Directory.Archive.Census (Directory.Archive.empty M Unit)
    (packets (log tr n x)) (front tr n x)
  entries : (rows (log tr n x)).length = total_rows tr n x
  space : (packets (log tr n x)).length + total_rows tr n x ≤
    Directory.Archive.charged (packets (log tr n x))
  registry : (machine tr B n x).t.bank.count = total_rows tr n x
  valid : (machine tr B n x).Good B
  work : let zt := machine tr B n x
         let c := zt.t.bank.cap
         (∀ i, (zt.t.watch i).card ≤ c) ∧
         (∀ g, blocks B zt g ≤ min (zt.t.slow g).card (2*c-1)) ∧
         (c = 1 ∨ B*c*c < 4*total_rows tr n x)
  totalBound : total tr B n x ≤ ((tr.base n).state.hist.inbox x).card *
    (2 + (machine tr B n x).t.bank.cap)
theorem station (wide : 0 < B) (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1)) (bound : n ≤ Q)
    (x : Fin M) (group : Word) (main aux : Meta.Tags M) :
    Station tr W B n x k group main aux := by
  have source : ∀ v ∈ packets (log tr n x), Meta.pool tr n v := by
    intro v hv
    obtain ⟨d,mem,attach⟩ := List.mem_flatMap.mp hv
    obtain ⟨c,u,_,lt,rfl⟩ := past tr bound mem
    obtain ⟨f,old,rfl⟩ := List.mem_map.mp attach
    exact current tr lt.le bound u f old
  have cost := Device.work wide (rows (log tr n x))
  have valid := Device.scan wide (rows (log tr n x))
  have eq := exact_rows tr bound x
  exact ⟨budget tr (HotWire.frames tr honest ok bound group main aux _ source),
    confirmed tr bound _ source,
    Directory.Archive.census (Directory.Archive.valid_empty _ _) _,
    eq,mass tr n x,valid.2.1.trans eq,valid.1,
    ⟨cost.1,cost.2.1,by rw [← eq]; exact cost.2.2⟩,prefix_bound tr B bound x⟩
structure Prefix (X : Embedding.Draws S z (Q*(M+1))) (k : Code Word) (B n : ℕ)
    (group : Word) (main aux : Meta.Tags M) : Prop where
  base : HotWire.Prefix p tr X k n group main aux
  sites : ∀ j, j ≤ n → ∀ x, Station tr W B j x k group main aux
  early : ∀ b : Fin Q, b.val ≤ n → ∀ bit, tr.cmd b = .inl bit → ∀ x,
    log tr n x = log tr b.val x ∧ total tr B n x = total tr B b.val x
  posted : ∀ b : Fin Q, b.val < n → ∀ ev, tr.Posted b ev →
    Writes tr B b ev.author [number (Meta.causal tr b ev).name]
  deliver : ∀ q : Fin Q, q.val < n → ∀ a j x, tr.cmd q = .inr (.deliver a j x) →
    Handled p tr X k B group main aux q a j x

theorem prefix_at (wide : 0 < B) (real : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (raw : k.raw = id)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (n : ℕ) (bound : n ≤ Q) (group : Word) (main aux : Meta.Tags M) :
    Prefix p tr X k B n group main aux := by
  have base := HotWire.prefix_at p tr real honest raw ok n bound group main aux
  exact ⟨base,fun _ le x ↦ station tr wide honest ok (le.trans bound) x group main aux,
    fun _ le _ stop x ↦ early tr stop le bound x B,
    fun _ _ _ pub ↦ writes_of tr wide (published tr pub),
    fun _ lt _ _ _ cmd ↦ handled p tr wide honest ok cmd (base.deliver _ lt _ _ _ cmd)⟩
open Cslib Turing.MultiTapeTM

theorem uniform :
    ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧
    ∀ {Q M z : ℕ} {A : Type} (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
      {X : Embedding.Draws S z (Q*(M+1))},
      tr.π = Embedding.primitive S z → tr.lane = Recover.lane S z X →
      ∀ n, n ≤ Q → ∀ B, 0 < B → ∀ group main aux,
        Prefix p tr X (padded id (cap z)) B n group main aux := by
  obtain ⟨cap,time,pub⟩ := D1Wire.public_width p
  refine ⟨cap,time,?_⟩
  intro Q M z A tr X real honest n bound B wide group main aux
  exact prefix_at p tr wide real honest rfl (pub z) n bound group main aux
end Proofs.BeeKEM.Variants.C1.Material
