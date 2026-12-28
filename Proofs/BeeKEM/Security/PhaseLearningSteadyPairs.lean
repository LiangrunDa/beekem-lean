module

public import Proofs.BeeKEM.Security.PhaseLearningSteadyWords
public import Proofs.BeeKEM.Security.PhaseLearningTeachPairs

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open IdealSecret Wide Wide.Select Wide.Select.Common

namespace Teach

section AtStage

variable {m q B W k : Nat} {pool : Set (Transcript (User m))}

namespace Plan

variable {C : Plan m q B W}

def SafePool (C : Plan m q B W) (k : Nat) (pool : Set (Transcript (User m))) : Prop :=
  C.Stable ∧ ∀ v ∈ pool, Game.Accept k true v → C.keep v = true ∧
    C.Linked v (C.group v) pool ∧ C.Wallets v (C.group v) pool k

theorem SafePool.pairs (ok : C.SafePool k pool) :
    C.Stable ∧ ∀ v ∈ pool, Game.Accept k true v → C.keep v = true ∧
      C.Compatible v (C.group v) pool k := by
  refine ⟨ok.1,fun v hv win ↦ ?_⟩
  obtain ⟨kept,links,safe⟩ := ok.2 v hv win
  exact ⟨kept,(compatible_iff_wallets hv kept links).mpr safe⟩

theorem SafePool.of_words {C : Plan m q B (W+1)}
    (actual : ∀ u ∈ pool, Replayed u)
    (stable : C.Stable) (D : Journal.Words m q W) (field : C.field = D.field)
    (listed : ∀ u ∈ pool, C.keep u = true → D.Listed u)
    (safe : ∀ v ∈ pool, Game.Accept k true v →
      C.keep v = true ∧ C.Wallets v (C.group v) pool k) :
    C.SafePool k pool := by
  refine ⟨stable,fun v hv win ↦ ?_⟩
  obtain ⟨yes,wallet⟩ := safe v hv win
  exact ⟨yes,D.linked field (actual v hv)
    (fun u hu kept _ ↦ ⟨actual u hu,listed u hu kept⟩),wallet⟩

end Plan

end AtStage

variable {P : Nat → Suite} {bits m q h N B W : Nat → Nat}
    {J : Phase.Auto.Cuts q N} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

theorem Pairs.of_wallets {C : Plans bits m q N B W}
    (ok : ∀ z k, 1 ≤ k → ∀ d,
      (C z k d).SafePool k (Set.range (Pack.Block.ideal k (generate (m z) (q z) (h z) (hh z) (K z) (e z))
        (f z) (fun u ↦ stage (J z) k d (A z u))))) :
    Pairs J hh K e f A C :=
  fun z k hk d ↦ (ok z k hk d).pairs

theorem Pairs.of_words {C : Plans bits m q N B (fun z ↦ W z+1)}
    (ok : ∀ z k, 1 ≤ k → ∀ d,
      let pool := Set.range (Pack.Block.ideal k (generate (m z) (q z) (h z) (hh z) (K z) (e z))
        (f z) (fun u ↦ stage (J z) k d (A z u)))
      let c := C z k d
      c.Stable ∧ (∃ D : Journal.Words (m z) (q z) (W z), c.field = D.field ∧
         ∀ u ∈ pool, c.keep u = true → D.Listed u) ∧
        ∀ v ∈ pool, Game.Accept k true v → c.keep v = true ∧ c.Wallets v (c.group v) pool k) :
    Pairs J hh K e f A C := by
  apply Pairs.of_wallets
  intro z k hk d
  obtain ⟨stable,⟨D,field,listed⟩,safe⟩ := ok z k hk d
  refine Plan.SafePool.of_words ?_ stable D field listed safe
  rintro _ ⟨⟨x,y⟩,rfl⟩
  exact Replayed.derived _ _ _ _ _ x y

end Teach

end Proofs.BeeKEM.Security.Live.Phase.Learning
