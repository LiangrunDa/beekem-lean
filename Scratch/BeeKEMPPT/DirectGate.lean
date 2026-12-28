module

public import Proofs.BeeKEM.Security.SelectLevelsRecentWallet
public import Proofs.BeeKEM.Security.GeneralSelectLatestLog
public import Proofs.BeeKEM.Security.GeneralRosterReturned

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open Origin

variable {P : Suite} {m q h k : Nat} {hh : 0 < h}
    {t : Transcript (User m)} {i j : Slot q} {v : BeeKEM.Sample (User m) P}
    {x : Draw P m q h} {u : User m} {τ : Tape P} {r : Nat} {d : Fin h}

private theorem recent_of_peer_last (bound : Bounded q v) (log : Roster.Aligned v t.dag t.log)
    (mem : i.val+1 ∈ v.seen) (sent : v.ops (i.val+1) = .update u τ)
    {b : User m} {e : Nat} (ne : b ≠ u)
    (last : LastUpdate v.net (v.net.dag.past (i.val+1)) b e) :
    Sum.inr (Repeated.slot q e) ∈ recent i t := by
  have old := v.closed _ mem last.1
  rw [row_recent, bound.number old]
  refine ⟨⟨b,(log.rotate_iff old).mpr last.2.1⟩, fun a up ↦ ?_⟩
  have own := (log.rotate_iff old).mp up
  have other := last.2.1
  have eq : a = b := by
    cases msg : v.net.msg e <;> simp [msg, Message.Rotates] at own other
    exact own.trans other.symm
  subst a
  exact log.publicLog.lastUpdate mem sent ne last

local notation "T" => v.net.materialize (v.net.dag.past (i.val+1))

theorem direct_recent (alloc : Allocated hh x v) (inj : Function.Injective (table x))
    (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)
    (sent : v.ops (i.val+1) = .update u τ) (lt : r < (T).depth)
    (peer : table x (focus j d) ∈ layerPeers (T) u τ r) :
    Sum.inr j ∈ recent i t := by
  obtain ⟨src,origin,latest⟩ := current_peer v.closed v.honest mem peer
  obtain ⟨dst,addr,eq⟩ := alloc.lookup (origin.issued v.closed mem sent lt)
  obtain rfl := inj eq
  cases src with
  | person b idx =>
    obtain ⟨ne,_,cur⟩ := origin
    simp only [place] at addr
    cases entry : Archive.entry v.net idx with
    | none => simp [entry,personal,init,focus] at addr
    | some e =>
      rw [entry,personal] at addr
      obtain rfl := (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj addr)))).1
      obtain rfl := Archive.entry_some entry
      obtain ⟨seen,add|up⟩ := issued_succ_iff.mp cur.issued
      · cases msg : v.net.msg e <;>
          simp [msg, Message.Adds, Archive.entry, Network.isUpdate] at entry add
      exact recent_of_peer_last alloc.bound log mem sent ne
        ⟨seen,up,fun a ha hrot ↦ Nat.le_of_succ_le_succ (cur.latest a ha hrot)⟩
  | layer e l =>
    obtain ⟨b,ne,_,last⟩ := latest
    simp only [place] at addr
    split at addr
    · obtain rfl := (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj addr)))).1
      exact recent_of_peer_last alloc.bound log mem sent ne last
    contradiction
  | spare e l =>
    simp only [place] at addr
    split at addr <;> simp [spare,focus] at addr

theorem recent_not_returned (actual : Timing.Actual t.dag t.log)
    (hit : Screen.Accept k i.val t) (new : Sum.inr j ∈ recent i t)
    {b : User m} {s : View} (leak : Query.compromise b s ∈ t.log) :
    focus j ⟨0,hh⟩ ∉ Scan.walletAddresses q hh t.log k b s := by
  intro on
  rcases Scan.mem_walletAddresses.mp on with ⟨_,impossible⟩ | ⟨l,⟨seen,up,small⟩,eq⟩
  · contradiction
  obtain rfl := (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj eq))).1
  exact small.not_ge (enough_row actual hit leak new seen up)

theorem direct_not_returned (alloc : Allocated hh x v) (inj : Function.Injective (table x))
    (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)
    (sent : v.ops (i.val+1) = .update u τ) (lt : r < (T).depth)
    (peer : table x (focus j d) ∈ layerPeers (T) u τ r)
    (actual : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t)
    {b : User m} {s : View} (leak : Query.compromise b s ∈ t.log) :
    focus j ⟨0,hh⟩ ∉ Scan.walletAddresses q hh t.log k b s :=
  recent_not_returned actual hit (direct_recent alloc inj log mem sent lt peer) leak

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
