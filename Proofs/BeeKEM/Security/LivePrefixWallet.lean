module

public import Proofs.BeeKEM.Security.LivePrefixSafe
public import Proofs.BeeKEM.Security.GeneralWalletRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement.StableLog

open Wide Wide.Select

variable {U : Type} {g d : DAG} {ys qs : List (Query U)} {s : View}
    {x y : U} {i : Nat} (h : StableLog g d ys qs)

include h

theorem adds (old : i ∈ generated ys) : Query.add y x i ∈ ys ↔ Query.add y x i ∈ qs :=
  ⟨fun h' ↦ h.prefix.subset h',
    fun hit ↦ Roster.add_log.mp (h.events _ old _ (Roster.add_log.mpr hit))⟩

theorem rotates (old : i ∈ generated ys) : Query.update x i ∈ ys ↔ Query.update x i ∈ qs :=
  ⟨fun h' ↦ h.prefix.subset h',h.update old⟩

variable [DecidableEq U]

theorem lastAdd (seen : s ⊆ generated ys) (u : U) :
    Scan.lastAdd ys s u = Scan.lastAdd qs s u := by
  have same : Scan.added ys s u = Scan.added qs s u := by
    ext j
    rw [Scan.mem_added,Scan.mem_added]
    exact and_congr_right fun old ↦ exists_congr fun _ ↦ h.adds (seen old)
  rw [Scan.lastAdd,Scan.lastAdd,same]

theorem personal (seen : s ⊆ generated ys) (u : U) :
    Scan.personalEvents ys s u = Scan.personalEvents qs s u := by
  ext j
  rw [Scan.mem_personalEvents,Scan.mem_personalEvents]
  exact and_congr_right fun old ↦ or_congr
    (exists_congr fun _ ↦ h.adds (seen old)) (h.rotates (seen old))

theorem issued (seen : s ⊆ generated ys) (u : U) (j : Nat) :
    Scan.issuedAfter ys s u j = Scan.issuedAfter qs s u j := by
  rw [Scan.issuedAfter,Scan.issuedAfter,h.personal seen]

theorem initial (seen : s ⊆ generated ys) (u : U) :
    Scan.later ys s u (Scan.lastAdd ys s u) = Scan.later qs s u (Scan.lastAdd qs s u) := by
  rw [← Scan.after_adds,← Scan.after_adds,h.lastAdd seen,h.issued seen]

omit h in
theorem wallet {m q k j : Nat} {ys qs : List (Query (User m))} {M : Mask m q}
    (same : StableLog g d ys qs) (le : j ≤ k) (ok : M.OutsideWallet qs k) :
    M.OutsideWallet ys j := by
  intro a v leak
  have seen := same.leak _ _ leak
  obtain ⟨first,rows⟩ := ok _ _ (same.prefix.subset leak)
  rw [same.initial seen]
  refine ⟨fun e ↦ le.trans (first e),?_⟩
  intro l lit past up
  rw [same.issued seen]
  exact le.trans (rows l lit past (same.prefix.subset up))

end Proofs.BeeKEM.Security.Live.Agreement.StableLog
