module

public import Proofs.BeeKEM.Security.GeneralSeriesOpen
public import Proofs.BeeKEM.Security.GeneralSeriesGraph

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

variable {P : Suite} {U Ω : Type} {s : View} {n : Nat}

namespace Unchanged

variable [DecidableEq U] {A B : Network U P} (h : Unchanged A B s)
include h

theorem personal (x : U) (j : Nat) (hj : j ∈ insert 0 (s.image Nat.succ)) :
    B.personal x j = A.personal x j := by
  cases j with
  | zero => simp only [Network.personal, h.creator, h.initial]
  | succ i =>
    have hi : i ∈ s := by simpa using hj
    simp only [Network.personal, h.msg i hi]

theorem issued (x : U) : B.issued s x = A.issued s x :=
  Finset.filter_congr fun j hj ↦ by rw [h.personal x j hj]

theorem archive (x : U) (k : Nat) : B.archive s x (.last k) = A.archive s x (.last k) := by
  rw [Network.archive, Network.archive, h.issued]
  exact List.filterMap_congr rfl fun j hj ↦
    h.personal _ j (Finset.mem_filter.mp (issued_of_kept hj)).1

theorem wallet (x : U) (k : Nat) (K : Keys P) :
    B.wallet K s x (.last k) = A.wallet K s x (.last k) := by
  rw [Network.wallet, Network.wallet, h.archive]

end Unchanged

namespace Series

variable {initial : Bool → P.PK} {leaf : Bool → Nat → P.PK} {N : Network Bool P}
    {v : View} {i j : Nat} {x : Bool} {D : Data Bool Ω P n}
    {st later : State Bool Ω P} {y : Sample Bool P}

theorem Ledger.registered (h : Ledger initial leaf N s) (hv : 1 ∈ v) (x : Bool) :
    (N.issued v x).Nonempty := by
  cases x
  · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,
      by simp [Network.personal, h.creator]⟩⟩
  · exact ⟨1 + 1, issued_succ_iff.mpr ⟨hv, .inl (by rw [h.invitation]; rfl)⟩⟩

theorem Ledger.initBefore (h : Ledger initial leaf N s)
    (hi : i ∈ s) (hj : j ∈ s) (add : (N.msg i).Adds x) (rot : (N.msg j).Rotates x) :
    i < j := by
  have first : i = 1 := by
    by_contra ne
    obtain ⟨_, u, p, ds, up, _⟩ := h.updates i hi ne
    rw [up] at add
    contradiction
  have ne : j ≠ 1 := by
    rintro rfl
    rw [h.invitation] at rot
    contradiction
  exact first.trans_lt (N.dag.ranked (h.updates j hj ne).1)

theorem Active.private_ready (h : Active initial leaf st.project) :
    ∃ g, st.group = some g ∧ Ready initial leaf g.project := by
  obtain ⟨g, hg, current⟩ := h
  rcases st with ⟨_, _ | b⟩
  · contradiction
  · obtain rfl : b.project = g := Option.some.inj hg
    exact ⟨b, rfl, current⟩

theorem Active.ledger (h : Active initial leaf st.project) (D : Data Bool Ω P n) :
    Ledger initial leaf (D.sample st).net (D.sample st).seen := by
  obtain ⟨g, hg, current⟩ := h.private_ready
  simp only [Data.sample, hg]
  exact current.ledger

structure WalletAt (y : Sample Bool P) (k : Nat) (x : Bool) (z : Snapshot Bool P) : Prop where
  invited : 1 ∈ z.seen
  subset : z.seen ⊆ y.seen
  closed : y.net.dag.Closed z.seen
  held : z.held = y.net.wallet y.keys z.seen x (.last k)

theorem Active.wallet (h : Active initial leaf st.project)
    (post : D.Progress st later)
    (final : Ledger initial leaf (D.sample later).net (D.sample later).seen)
    (x : Bool) (k : Nat) :
    WalletAt (D.sample later) k x (D.snapshot st k x) := by
  obtain ⟨g, hg, current⟩ := h.private_ready
  have sample : D.sample st = g.whole := by simp [Data.sample, hg]
  have ext := post.extendsSample
  rw [sample] at ext
  have first : 1 ∈ g.inbox x := current.received x
  have sub := g.sub x
  have seen : (D.snapshot st k x).seen = g.inbox x := by simp [Data.snapshot, State.inbox, hg]
  have prev : Ledger initial leaf g.whole.net g.whole.seen := current.ledger
  have stable : Unchanged g.whole.net (D.sample later).net (g.inbox x) :=
    ⟨final.creator.trans prev.creator.symm, final.firstKey.trans prev.firstKey.symm,
      fun _ hi ↦ ext.past _ (sub hi), fun _ hi ↦ (ext.retained _ (sub hi)).2⟩
  constructor
  · exact seen.symm ▸ first
  · rw [seen]
    exact fun _ hi ↦ (ext.retained _ (sub hi)).1
  · rw [seen]
    exact stable.closed (g.closed x) (Finset.Subset.refl _)
  · rw [seen, ext.keys 1 (sub first), stable.wallet]
    exact D.snapshot_wallet st k x g hg (prev.registered first x)

theorem WalletAt.member {k : Nat} {z : Snapshot Bool P} (h : WalletAt y k x z)
    (p : P.PK) (secret : P.SK) :
    (p, secret) ∈ z.held ↔ p ∈ y.net.archive z.seen x (.last k) ∧ y.keys.sk p = secret := by
  rw [h.held, Network.wallet]
  simp

end Series
end Proofs.BeeKEM.Security.Live
