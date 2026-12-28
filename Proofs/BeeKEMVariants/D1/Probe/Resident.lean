module

public import Proofs.BeeKEMVariants.D1.Probe.Average
public import Proofs.BeeKEMVariants.D1.History.Resident

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

open Finset
variable {d k s q L : ℕ} {A V : Type}
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1Resident
open D1LocalShared (number population columns table code choicesOf choice_distinct)

variable {B c u w : ℕ} {X Z : Type}

def ActiveScript (y : Bits d) (f : Row d k) :=
  let p := population d k
  let qs := preparedInput d k ++ writes d k y ++ [ask d k f (labels y f)]
  Accepted (Ledger.init p.root) qs ∧ qs.length ≤ steps d k ∧
    (execute p qs).hist.seen.card = 1+8*d+7*columns d k ∧
    ∀ init, List.IsPrefix init qs →
      let h := (execute p init).hist
      Small h ∧ Clean h h.seen p.root ∧
        ∀ j ∈ h.seen,
          ((∃ l, (directory d k).old l = j) ∨ (∃ i : Fin (columns d k), number (w:=2*d) i = j)) →
          Resident h p.root ∧ Authorized h j p.root

theorem active_script (y : Bits d) (f : Row d k) : ActiveScript y f := by
  have count := total_cost d k y f (labels y f)
  refine ⟨(accepts_iff ..).mpr (positive y f),count.2.1,count.2.2.1,?_⟩
  intro init pre h
  refine ⟨(count.2.2.2 init pre).1,(count.2.2.2 init pre).2,?_⟩
  intro j seen named
  exact published (directory d k) (directory_ok ..) (table d k) (choicesOf y) (choice_distinct y)
    (code f (labels y f)) pre seen named

open Proofs.BeeKEM.Variants.C1.ProbeLimit

theorem resident_fraction [Fintype Z] [Nonempty Z] [Fintype A] [Fintype V] [DecidableEq A]
    (big : scale (q+1) u w c ≤ B)
    (size : Fintype.card A * Fintype.card V ≤ 2 ^ w * rows B (q+1) ^ c)
    (m : Z → Machine (B^4) (6*(q+1)+3) A V X)
    (all : ∀ z, (m z).Executes (fun _ ↦ True) (fun _ ↦ True)
      (query (B^4) (6*(q+1)+3))) :
    let d := B^4
    let k := 6*(q+1)+3
    (∀ (y : Bits d) (f : Row d k), ActiveScript y f) ∧
    (∑ z, ∑ y, (below (m z) (d*u) q y).card)*B^6 <
      Fintype.card Z * (2^d*d^k) :=
  ⟨active_script,random_fraction big size m (query_iff _ _) all⟩

end BeeKEMVariants.Dynamic.Probe
