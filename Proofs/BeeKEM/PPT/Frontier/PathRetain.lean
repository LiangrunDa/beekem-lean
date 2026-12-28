module

public import Proofs.BeeKEM.PPT.Frontier.PathFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open VisibleRoute.Secret (reply player adapt)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Paths

variable {U R Ω S : Type} {m n j k q : Nat} {P : Suite}

variable {r a d : Nat} {fill : P.SK} {A X Y : Forest m P n r} {s t : Finset (Fin r)}
    {D : Data (User m) Ω P n} {f : Transform Ω n} {ω : Coins Ω (Bits n)}
    {w : Nat → Bool} {st : Backend (User m) Ω P}

local notation "G" => Source.game (D.derived f)

def Retains (fill : P.SK) (A : Forest m P n r) : Prop :=
  ∀ t b, Admissible fill 0 0 t → (∃ i, Follows (A i) (edit fill 0 0 t) b) →
    ∃ i, Follows (A i) t b

theorem Balanced.retains (ok : Balanced fill A) : Retains fill A := by
  classical
  intro t b good found
  have eq := ok.edit_count good [] b
  simp only [List.nil_append] at eq
  have pos : 0 < count A (edit fill 0 0 t) b := by
    obtain ⟨i,hit⟩ := found
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩⟩
  rw [← eq] at pos
  obtain ⟨i,mem⟩ := Finset.card_pos.mp pos
  exact ⟨i,(Finset.mem_filter.mp mem).2⟩

theorem Retains.execute (ok : Retains fill A) (src : D.Sourced st.1.1) (pos : 0 < k)
    (i : Fin r) :
    ∃ l, (G).execute k ω w j st (adapt fill 0 0 (A i)) = (G).execute k ω w j st (A l) := by
  let s := adapt fill 0 0 (A i)
  let t := trace (G) k ω w j st s
  have good : Admissible fill 0 0 t.1 := trace_admissible src pos s
  obtain ⟨l,h⟩ := ok t.1 t.2 good
    ⟨i,(follows_edit ..).mp (follows_trace (G) k ω w j st s)⟩
  exact ⟨l,(trace_agree (G) k ω w j st s (A l) h).2.symm⟩

theorem Retains.project (D : Data (User m) Ω P n) (f : Transform Ω n) (pos : 0 < k)
    (B : Fin r → Ω → Player P n m)
    (ok : ∀ x y, Retains fill (fun i ↦ B i x y)) (i : Fin r) (x : Ω)
    (u : ReadTree.Policy (Bits n)) :
    ∃ l : Fin r, ∃ y : Nat → Bits n,
      Screen.view D f k (VisibleRoute.run (Redact.overlay fill k (B i x))) x u =
        VisibleRoute.project (Endpoint.run D f (B l) k false (x,y)) := by
  obtain ⟨y,eq,_⟩ := Screen.simulate (fun _ ↦ true) D f k
    (VisibleRoute.run (Redact.overlay fill k (B i x))) x u
  let st := (D.derived f).game.init k (x,y)
  obtain ⟨l,same⟩ := (ok x st.2).execute (D := D) (f := f) (ω := (x,y))
    (w := fun _ ↦ false) (j := 0) (st := st.1) (D.empty_sourced _) pos i
  have before : Endpoint.run D f (fun z ↦ player fill 0 (B i z)) k false (x,y) =
      Endpoint.run D f (B l) k false (x,y) := congrArg Public.visible same
  refine ⟨l,y,?_⟩
  rw [← before,← VisibleRoute.Secret.endpoint]
  exact eq

end Paths

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
