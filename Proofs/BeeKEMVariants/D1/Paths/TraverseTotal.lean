module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseStable

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ}
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {cache : Cache Q M (P z).PK (Bits (bits z))}
  {wallet : ℕ → Option Word}
  {prior : D1Reset.Header Q M} {e : ℕ → Fin Q} {c : Change}
  {out : Run}

variable {p tr} {mem : i ∈ (tr.base n).state.hist.seen}

theorem Ready.hot_total (ok : Ready p tr cache n i mem x j b q v)
    (le : n ≤ Q) (opened : Exact out v ((tr.base n).book i).n)
    {prev : ℕ} (old : (Address.args tr q ((tr.base n).state.hist.event i)).source = some prev)
    (known : c = action (tr.idx q).state.hist ((tr.idx q).book prev)
      ((tr.base n).state.hist.event i))
    (same : Address.Same tr.flags e (D1Reset.OnTrace.history tr x q.val prev).header prior)
    (size : prior.size = (D1Reset.OnTrace.history tr x q.val prev).header.size) :
    let upd := Address.advance (e i) ((tr.base n).state.hist.event i) x prior c
    Address.Same tr.flags e (D1Reset.OnTrace.history tr x n i).header upd.header ∧
      upd.header.size = ((tr.base n).book i).n ∧
      upd.steps + out.first M (Recover.messages tr n i) + 1 ≤ 27 + 12*Nat.log 2 v := by
  have reg := ok.registered
  have rank := lookup_unique (tr.birth reg.published) reg.birth
  obtain ⟨matchNew,_,cost,width⟩ := Address.actual_hot tr x reg.published old known same size
  rw [rank] at matchNew cost
  rw [← reg.version] at width
  refine ⟨?_,width,?_⟩
  · rw [Address.retained tr x n le mem reg.birth]
    exact matchNew
  exact (ok.charge opened).hot (id := e i) (a := (tr.base n).state.hist.event i)
    (x := x) (Address.single tr old) width cost

theorem Ready.reset_total (ok : Ready p tr cache n i mem x j b q v)
    (le : n ≤ Q) (opened : Exact out v ((tr.base n).book i).n)
    {K : Type}
    (off : (Address.args tr q ((tr.base n).state.hist.event i)).source = none)
    (zero : (e 0).val = 0) (rd : D1Reset.Reader M K)
    (owners : ∀ j ∈ (Address.args tr q ((tr.base n).state.hist.event i)).births,
      (rd (e j).val).1 = ((Address.args tr q ((tr.base n).state.hist.event i)).read j).1) :
    let ids := Address.list e (Address.args tr q ((tr.base n).state.hist.event i)).births
    let z' := D1Reset.make (e i) rd ids
    Address.Same tr.flags e (D1Reset.OnTrace.history tr x n i).header
        (Address.resetHeader (e i) x rd ids) ∧
      z'.steps x + out.first M (Recover.messages tr n i) + 1 ≤
        14+6*Nat.log 2 v+14*((tr.base n).book i).n := by
  have reg := ok.registered
  have rank := lookup_unique (tr.birth reg.published) reg.birth
  obtain ⟨matchNew,_,cost⟩ := Address.actual_rebuild tr x reg.published off zero rd owners
  rw [rank] at matchNew cost
  refine ⟨?_,?_⟩
  · rw [Address.retained tr x n le mem reg.birth]
    exact matchNew
  have first := (ok.charge opened).first
  have full := (D1Wire.frame_cost tr reg.published).2.1
  rw [← reg.version] at cost full
  omega

end BeeKEMVariants.Dynamic.D1Traverse
