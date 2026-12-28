module

public import Proofs.BeeKEM.Security.PlainRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Plain

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Later (book expose known lists agrees)

theorem positive {U : Type} [DecidableEq U] {I : Public.Inputs U P} {k : Nat}
    {B : Game.Player U (Archive.Response U P n)} {roots : Public.Root U P → Prop}
    {give : U → P.PK → Prop} (many : I.OpenMulti k B roots give) :
    I.OpenMulti k B (fun p ↦ roots p ∧ 0 < p.op) give :=
  Public.Inputs.FollowsOpen.later many (Nat.zero_lt_succ 0)

variable (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat) (A : Player P n m)
    (pad : Bits n) (i : Slot q)

def firstTree (x : Draw P m q h) : ReadTree (Bits n) (Transcript (User m)) :=
  let bk := book hh i x
  let I := expose fill bk (clip q h (stage hh fill x 0))
  (I.tree (monitor A i bk) k).fill (read hh pad (raw e x))

variable {K : Keys P} {x : Draw P m q h}
    (queries : Game.QueryBound A (q+1)) (room : Nat.clog 2 (q+2) < h)

theorem root_eq (v : Valid K x) (p : Public.Root (User m) P)
    (lt : p.tree.depth < h) (ok : 0 < p.op ∧ p.op ≤ q+1) :
    (generate m q h hh K e).rootOutput x p = read hh pad (raw e x) p := by
  simp only [Data.rootOutput, generate, tape, dite_eq_left lt, table, v.1, read,
    ite_eq_left ok, FlexEnd.level, raw]

include queries room

theorem tree_eq (v : Valid K x) :
    let B := monitor A i (book hh i x)
    let I := (generate m q h hh K e).publicInputs x
    let J := expose fill (book hh i x) (clip q h (stage hh fill x 0))
    I.tree B k = J.tree B k := by
  intro B I J
  have many := positive (open_range hh K e x k queries room)
  let t := known (book hh i x)
  have ls : Screen.Lists I := by
    intro u ps
    simp [I, Data.publicInputs, Function.comp_def]
  refine Screen.guard_script t many (J := J) rfl ?_ ls (lists _ _ _) (agrees hh fill i v e _) 0 id
  intro p ok
  have good : 0 < p.op ∧ p.op ≤ q+1 ∧ p.tree.depth < h :=
    ⟨ok.2, ok.1.2.2.1, ok.1.2.1⟩
  have eq := (Varying.patch_eq hh fill p.author p.op p.tree v ok.1.1 ok.1.2.1.le ok.1.2.2.2).symm
  simp only [J, expose, clip, width, ite_eq_left good]
  exact eq

theorem firstTree_eq (v : Valid K x) :
    let B := monitor A i (book hh i x)
    (generate m q h hh K e).derivedView Data.unchanged (fun _ ↦ B) k x =
      firstTree hh e fill k A pad i x := by
  intro B
  have bound : Game.QueryBound B (q+1) := Screen.queries _ queries
  have many := positive (open_range hh K e x k bound room)
  have eq := tree_eq hh e fill k A i queries room v
  dsimp only at eq
  unfold Data.derivedView firstTree
  dsimp only
  rw [← eq]
  exact many.tree_roots.fill_eq fun p ok ↦ root_eq hh e pad v p ok.1.2.1 ⟨ok.2,ok.1.2.2.1⟩

end Proofs.BeeKEM.Security.Live.Wide.Plain
