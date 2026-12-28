module

public import Proofs.BeeKEMVariants.D1.Paths.AccessSite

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
variable {s : Site Q M (P z).PK (Bits (bits z))}
open D1Traverse

def evaluate (s : Site Q M (P z).PK (Bits (bits z))) (e : ℕ → Fin Q)
    (n i : ℕ) (x : Fin M) (k : ℕ) :=
  s.openAt (z := z) W p.program (message S z) (e i) (held tr e k n x) k

theorem session_read (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (le : n ≤ Q) (unique : Address.Distinct e (tr.base n).state.hist.seen)
    (stored : Stored tr e n x ((tr.base n).state.hist.inbox x) s)
    (got : i ∈ (tr.base n).state.hist.inbox x)
    (row : ((tr.base n).state.hist.event i).row.isSome)
    (member : Active (tr.base n).state.hist.dag (tr.base n).state.hist.event
      ((tr.base n).state.hist.dag.atEvent i) x) :
    ∃ j b q v, Ready p tr (Address.project tr.flags e s.packets.cache) n i
      ((tr.base n).state.hist.sub x got) x j b q v ∧
      ∀ k : ℕ,
        let out := evaluate p tr s e n i x k
        let w := held tr e k n x
        (get w.tags (e j).val).isSome ∧
        (w.scan (min k Q) (e j).val).2 ≤ 3 ∧
        Answer v q out k n i x tr p ∧
        out.map Run.value = (refRead tr p k n i x).1 ∧
        out.map Run.value = (refRead tr p (min k Q) n i x).1 ∧
        (D1Recovery.age (tr.base n).state.hist i x < k →
          ∃ y, out = some y ∧ y.word = List.ofFn (tr.lane (session M q)).1.word ∧
            Exact y v ((tr.base n).book i).n ∧ charged y = 11+6*Nat.log 2 v ∧
              charged y ≤ 11+6*Nat.clog 2 ((tr.base n).book i).n) := by
  let g := (tr.base n).state.hist
  have mem := g.sub x got
  have covered := stored.covered.mono (g.dag.event_subset (g.localClosed x) got)
  obtain ⟨j,b,q,v,ok⟩ := prepared p tr ordinary honest le mem row
    (D1Correct.member_iff.mpr member) (stored.covered.mono (g.localClosed x i got))
  obtain ⟨cell,found,live,same,_⟩ := stored.localAt i got
  refine ⟨j,b,q,v,ok,?_⟩
  intro k
  obtain ⟨tag,_,resident,cost⟩ := member_read tr S k le unique mem ok.result.key
  have eq : Answer v q (evaluate p tr s e n i x k) k n i x tr p := by
    rw [evaluate,Site.openAt,found,Option.bind_some,live,ite_eq_left row]
    exact ok.local_read (h := s.packets) le same covered resident
  obtain ⟨ref,sameRef,_,_⟩ := references p tr k le i x
  have joined := (eq.received got).trans ref.symm
  refine ⟨tag,cost,eq,joined,joined.trans sameRef,?_⟩
  intro young
  obtain ⟨y,res,word,count⟩ := eq.1 young
  exact ⟨y,res,word,count,charged_bound count⟩

end BeeKEMVariants.Dynamic.D1Access
