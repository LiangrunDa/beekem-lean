module

public import Proofs.BeeKEM.Security.CommonPackSyntaxPath
public import Proofs.BeeKEM.Security.CommonPackFeatureSmall

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax.Form

open IdealSecret

variable {m q W : Nat} (S : Form (User m)) (F : Feature m q W)
    (use : Access m) (k B : Nat)

def build : Option (Feature.Table m q B W) :=
  (Labeling.fit B (S.scored k).get F.cut use k).map fun C ↦ Feature.tabulate W C.online

theorem build_iff (pos : 0 < B) :
    (S.build F use k B).isSome = true ↔
      ∃ T : Feature.Table m q B W, ∀ t ∈ S.scored k, F.Accepts use k T t := by
  rw [build,Option.isSome_map]
  refine (F.fit_iff use k id pos (S.scored k).get).trans ?_
  refine exists_congr fun T ↦ ⟨?_,fun all i ↦ all _ (List.get_mem _ i)⟩
  intro all t mem
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  exact all i

theorem build_ok (pos : 0 < B) {T : Feature.Table m q B W}
    (ok : S.build F use k B = some T) {t : Transcript (User m)} (hit : t ∈ S.scored k) :
    F.Accepts use k T t := by
  obtain ⟨C,chosen,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hit
  rw [Feature.accepts_earliest _ _ _ _ _ pos,F.plan_eq]
  exact Labeling.fit_covers _ _ _ _ _ pos chosen i

variable {Ω : Type} {P : Suite} {n : Nat} (D : Data (User m) Ω P n)
    (f : Transform Ω n) (x : Ω) (y : Nat → Bits n) (world : Nat → Bool)

theorem build_iff_class (pos : 0 < B) :
    (S.build F use k B).isSome = true ↔
      ∃ T : Feature.Table m q B W, ∀ A, S.Allows A →
        let t := (D.derived f).game.run A k world (x,y)
        Game.Accept k true t → F.Accepts use k T (Public.visible t) := by
  rw [S.build_iff F use k B pos]
  refine exists_congr fun T ↦ ⟨fun ok _ h win ↦
    ok _ (h.scored k D f x y world win),?_⟩
  intro ok t hit
  obtain ⟨A,h,win,rfl⟩ := (scored_iff k D f x y world).mp hit
  exact ok A h win

theorem accepts (pos : 0 < B) {T : Feature.Table m q B W}
    (ok : S.build F use k B = some T)
    {A : Game.Player (User m) (Response (User m) P n)} (actor : S.Allows A)
    (win : Game.Accept k true ((D.derived f).game.run A k world (x,y))) :
    F.Accepts use k T (Public.visible ((D.derived f).game.run A k world (x,y))) :=
  S.build_ok F use k B pos ok (actor.scored k D f x y world win)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax.Form
