module

public import Proofs.BeeKEMVariants.D1.Paths.AccessTrace

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} {e : ℕ → Fin Q}
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {h : D1Traverse.Arrays Q M (P z).PK (Bits (bits z))}
  {hdr : D1Reset.Header Q M}
open D1Traverse

def held (e : ℕ → Fin Q) (k n : ℕ) (x : Fin M) := account tr e (min k Q) x n

theorem member_read (S : Setup P bits) (k : ℕ) (le : n ≤ Q)
    (unique : Address.Distinct e (tr.base n).state.hist.seen)
    (mem : i ∈ (tr.base n).state.hist.seen)
    (key : (D1Correct.historical (tr.base n).state.hist i).key x = some j) :
    let w := held tr e k n x
    (D1Traverse.get w.tags (e j).val).isSome ∧
      w.ring = strip ((D1Ring.machine tr (min k Q) n).privateState x) ∧
      w.read (min k Q) (message S z) (e j).val =
        WalletAt S z tr.lane (tr.step n).value.app.data x (.last k) j ∧
      (w.scan (min k Q) (e j).val).2 ≤ 3 := by
  have full := D1Correct.full_keeps mem key
  rw [Retention.keep,Finset.mem_sort] at full
  have marked := (D1Ring.stream_support tr (min k Q) le x j).mpr full
  have ok := steady tr (min k Q) x n le unique
  obtain ⟨hit,cost⟩ := ok.access marked (min k Q) (message S z)
  rw [D1Ring.encoded_clamp tr _ _ le,D1Ring.encoded_eq tr _ _ le] at hit
  exact ⟨by rw [held,ok.mark _ marked]; exact marked,
    (machine tr (min k Q) x n le unique).cells,hit,cost⟩

def refRead (p : Frontier.Inputs S W m t r) (k n i : ℕ) (x : Fin M) :=
  let w := (tr.step n).value.app.data
  (D1Ring.machine tr k n).localRead p z k (w.snapshot x []) x
      (Recover.snapshot_coherent w x []) i

theorem references (k : ℕ) (le : n ≤ Q) (i : ℕ) (x : Fin M) :
    let a := refRead tr p k n i x
    let b := refRead tr p (min k Q) n i x
    a.1 = Recover.actual p z k tr.lane (tr.step n).value.app.data i x ∧
      a.1 = b.1 ∧ a.2 ≤ 3 ∧ b.2 ≤ 3 := by
  obtain ⟨left,lc⟩ := D1Ring.machine_read p tr k le i x
  obtain ⟨right,rc⟩ := D1Ring.machine_clamped p tr k le i x
  exact ⟨left,left.trans right.symm,lc,rc⟩

end BeeKEMVariants.Dynamic.D1Access
