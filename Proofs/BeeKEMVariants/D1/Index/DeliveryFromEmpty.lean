module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryActual

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Wire

variable {Q M z n : ℕ} {q j : Fin Q} {a c : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}
    {group : Word} {main aux : Meta.Tags M} {v w : Meta.Frame (Fin M)}
variable {x y : Fin M} {auth : Meta.Auth M} {fee : Fee M} {i : ℕ} {rs : List Head.Link}
    {f : Codec.Field k} {s : IndexState M} {d : Store M} {us : List Word}
    {vs ws : List (Frame M)} {out : Result M}

structure Report (x : Fin M) (f : Codec.Field k) (b : ℕ) (auth : Meta.Auth M) (fee : Fee M)
    (group : Word) (pool : Frame M → Prop) (d : Store M) (us : List Word)
    (ws : List (Frame M)) (o : Result M) : Prop where
  batch : Batch x f b auth fee group pool [] (Directory.Archive.empty M Unit) d us ws o
  count : o.checks = us.length
  inside : o.inside = verifiedCost x fee ws
  time : o.total ≤ 8151*lengthBits us + 3 + verifiedCost x fee ws
  slots : (extend (Directory.Archive.empty M Unit) ws).book.bits ≤ lengthBits us
  loaded : ∀ v ∈ ws, ∃ h a,
    Located x k b ws (extend (Directory.Archive.empty M Unit) ws) o.state v h a
  query : ∀ p, Correct x k b ws p (o.state.seek p).content

theorem finish {b : ℕ} {pool : Frame M → Prop}
    (r : Batch x f b auth fee group pool [] (Directory.Archive.empty M Unit) d us ws out) :
    Report x f b auth fee group pool d us ws out := by
  refine ⟨r,r.checks,r.inside,r.total,?_,r.located,r.lookup⟩
  have bits := r.keys
  have empty : (Directory.Archive.empty M Unit).book.bits = 0 := by
    simp [Directory.Archive.empty,Directory.Book.empty,Directory.Book.bits,
      Directory.Index.empty,Directory.Index.bits]
  rwa [empty,Nat.zero_add] at bits

structure Network (x : Fin M) (f : Codec.Field k) (b : ℕ) (auth : Meta.Auth M) (fee : Fee M)
    (group : Word) (pool : Frame M → Prop) (d : Store M) (us : List Word) : Prop where
  received : ∃ ws, Report x f b auth fee group pool d us ws
    (run x f b auth fee group d us)
  prefixes : ∀ j : ℕ,
    let out := run x f b auth fee group d (us.take j)
    ∃ ws, Report x f b auth fee group pool d (us.take j) ws out ∧
      (run x f b auth fee group out.state (us.drop j)).state =
        (run x f b auth fee group d us).state

theorem network (p : Frontier.Inputs S W m t r)
    (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = Recover.lane S z X)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (pos : 0 < k.width + bits z) (f : Codec.Field k) (fee : Fee M)
    (m₀ : Directory.Memory) (folders : ℕ → Directory.Heap)
    (cells : Directory.Handle → Option (Directory.Record M Unit))
    (files : Directory.Handle → Option (Original M))
    (legit : ∀ u ∈ us, Authenticated (Meta.Produced tr W n k group main aux) x auth group u) :
    Network x f (bits z) auth fee group (Meta.Produced tr W n k group main aux)
      (Store.empty m₀ folders cells files) us := by
  let pool := Meta.Produced tr W n k group main aux
  have start := initial x k (bits z) pool m₀ folders cells files
  have unq : Unique pool := unique_produced tr
  have price : Priced pool x f (bits z) := prices tr f p ordinary honest raw ok pos x
  constructor
  · obtain ⟨ws,summary⟩ := batch start unq price fee legit
    exact ⟨ws,finish summary⟩
  intro j
  obtain ⟨ws,summary,rest⟩ := every_prefix start unq price fee legit j
  exact ⟨ws,finish summary,rest⟩

theorem combined (p : Frontier.Inputs S W m t r)
    (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = Recover.lane S z X)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (pos : 0 < k.width + bits z)
    (net : Network x f (bits z) auth fee group (Meta.Produced tr W n k group main aux) d us) :
    let result := run x f (bits z) auth fee group d us
    let sent := Codec.submittedTicks f p tr X n group main aux
    let L := Meta.submittedBits p tr X k n group main aux
    result.checks = us.length ∧
      sent+result.total ≤ 8000*L + 8151*lengthBits us + 3 + result.inside := by
  obtain ⟨ws,summary⟩ := net.received
  have send := Codec.submitted_bound f p tr ordinary honest raw ok pos n group main aux
  have received := summary.time
  rw [← summary.inside] at received
  exact ⟨summary.count,(Nat.add_le_add send received).trans (by omega)⟩

end BeeKEMVariants.Dynamic.Delivery
