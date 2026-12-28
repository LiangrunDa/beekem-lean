module

public import Proofs.BeeKEMVariants.D1.Paths.AccessMember

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} {e : ℕ → Fin Q}
open D1Traverse

structure Entry (Q M : ℕ) where
  frame : D1Reset.Header Q M
  live : Bool
  owner : Fin M

structure Site (Q M : ℕ) (α β : Type) where
  packets : Arrays Q M α β
  entries : Array (Option (Entry Q M))

def Site.start (Q M : ℕ) (α β : Type) : Site Q M α β :=
  ⟨Arrays.blank Q M α β,Array.replicate Q none⟩

def Site.entry {α β : Type} (s : Site Q M α β) (id : Fin Q) := get s.entries id.val

def Site.commit {α β : Type} (s : Site Q M α β) (id : Fin Q)
    (xs : Patch α β) (cell : Entry Q M) : Site Q M α β :=
  ⟨s.packets.loadOne id.val id xs,s.entries.setIfInBounds id.val (some cell)⟩

def Site.openAt (s : Site Q M (P z).PK (Bits (bits z))) (W : Wire P)
    (C : Local) (encode : (P z).SK → Word) (id : Fin Q)
    (w : Wallet Q (P z).SK) (k : ℕ) : Option Run :=
  (s.entry id).bind fun cell ↦
    if cell.live then s.packets.read (z := z) C W id.val
      (w.read (min k Q) encode) cell.frame
    else none

def charged (out : Run) := out.cost ⟨4,3,1,1,1,1,1,1⟩

theorem charged_bound {out : Run} (ok : Exact out v n) :
    charged out = 11+6*Nat.log 2 v ∧ charged out ≤ 11+6*Nat.clog 2 n := by
  rw [charged,ok.weighted]
  dsimp only
  have depth := ok.depth
  omega

noncomputable section
variable {α β γ : Type} (tr : Trace Q M α β γ A)

structure Stored (e : ℕ → Fin Q) (n : ℕ) (x : Fin M) (ids : View)
    (s : Site Q M α γ) : Prop where
  headers : s.entries.size = Q
  valid : s.packets.valid
  covered : Covers (Address.project tr.flags e s.packets.cache) tr.flags
    (Recover.messages tr n) ids
  localAt : ∀ i ∈ ids, ∃ entry, s.entry (e i) = some entry ∧
    entry.live = ((tr.base n).state.hist.event i).row.isSome ∧
    Address.Same tr.flags e (D1Reset.OnTrace.history tr x n i).header entry.frame ∧
    entry.frame.size = (D1Reset.OnTrace.history tr x n i).header.size ∧
    entry.owner = ((tr.base n).state.hist.event i).author

theorem empty_site (e : ℕ → Fin Q) (n : ℕ) (x : Fin M) :
    Stored tr e n x ∅ (Site.start Q M α γ) :=
  ⟨Array.size_replicate,Arrays.valid_blank ..,Covers.empty _ _ _,
    fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩

end
end BeeKEMVariants.Dynamic.D1Access
