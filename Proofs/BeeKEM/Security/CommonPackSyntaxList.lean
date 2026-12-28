module

public import Proofs.BeeKEM.Security.CommonPackSyntaxActor
public import Proofs.BeeKEM.Security.LiveGrowingRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax

open IdealSecret Live.Wave

variable {U R Ω : Type} {P : Suite} {n B : Nat}

def line : List (Request U) → Branch U
  | [] => .stop true
  | [r] => .ask r 2 fun i ↦ .stop (decide (i.val = 0))
  | r :: s :: rs => .ask r 1 fun _ ↦ line (s :: rs)

def lines (rs : Fin B → List (Request U)) : Form U := ⟨B,fun i ↦ line (rs i)⟩

theorem line_limit (rs : List (Request U)) : (line rs).limit = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil => rfl
    | cons s rs => simp only [line,Branch.limit,ih,Finset.univ_unique,
        Finset.sup_singleton,List.length_cons]

theorem lines_limit {q : Nat} {rs : Fin B → List (Request U)}
    (short : ∀ i, (rs i).length ≤ q) : (lines rs).limit ≤ q :=
  Finset.sup_le fun i _ ↦ (line_limit (rs i)).le.trans (short i)

theorem allows_perform (guess : Round.Judge U P n) (rs : List (Request U))
    (h : List (Response U P n)) (nonempty : rs ≠ []) :
    (line rs).Allows (perform (fun ys ↦ .stop (guess ys)) rs h) := by
  induction rs generalizing h with
  | nil => contradiction
  | cons r rs ih =>
    cases rs with
    | nil =>
      refine ⟨rfl,fun y ↦ ?_⟩
      rw [perform]
      cases eq : guess (h ++ [y]) with
      | true => exact ⟨0,eq.symm⟩
      | false => exact ⟨1,eq.symm⟩
    | cons s rs => exact ⟨rfl,fun y ↦ ⟨0,ih _ (List.cons_ne_nil _ _)⟩⟩

theorem lines_allows {rs : Fin B → List (Request U)} (nonempty : ∀ i, rs i ≠ [])
    (pick : Response U P n → Fin B) (guess : Fin B → Round.Judge U P n) :
    (lines rs).Allows (fun y ↦ Growing.play (rs (pick y)) (guess (pick y)) y) :=
  fun y ↦ ⟨pick y,allows_perform _ _ _ (nonempty _)⟩

theorem line_eq [Nonempty R] {rs ys : List (Request U)} {b : Bool}
    (ok : (line rs).Allows (linear (R := R) b ys)) : ys = rs := by
  obtain ⟨y⟩ := ‹Nonempty R›
  induction rs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => contradiction
  | cons r rs ih =>
    cases ys with
    | nil => cases rs <;> contradiction
    | cons z ys =>
      cases rs with
      | nil =>
        obtain ⟨_,last⟩ := ok.2 y
        cases ys with
        | nil => exact congrArg (fun a ↦ [a]) ok.1.symm
        | cons => contradiction
      | cons s rs =>
        obtain ⟨_,tail⟩ := ok.2 y
        exact congrArg₂ List.cons ok.1.symm (ih tail)

theorem linear_eq (b : Bool) (rs : List (Request U)) :
    (fun _ ↦ linear (R := Response U P n) b rs) = Growing.play rs (fun _ ↦ b) := by
  have fixed (h : List (Response U P n)) :
      linear b rs = perform (fun _ ↦ .stop b) rs h := by
    induction rs generalizing h with
    | nil => rfl
    | cons r rs ih =>
      rw [linear,perform]
      exact congrArg (Strategy.ask r) (funext fun _ ↦ ih _)
  exact funext fun y ↦ fixed [y]

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n)
    (k : Nat) (x : Ω) (y : Nat → Bits n) (world : Nat → Bool)

theorem line_derived {rs : List (Request U)} {t : Transcript U}
    (hit : t ∈ (line rs).records none) :
    Public.visible ((D.derived f).game.run (Growing.play rs (fun _ ↦ t.guess)) k world (x,y)) = t := by
  obtain ⟨ys,ok,ev⟩ := Branch.path (P := P) (n := n) hit
  let : Nonempty (Response U P n) := ⟨.inr none⟩
  obtain rfl := line_eq ok
  rw [← linear_eq,D.derived_tree]
  exact ev (none,∅) rfl _ _ 0 id _ _

theorem lines_scored {rs : Fin B → List (Request U)} {t : Transcript U}
    (hit : t ∈ (lines rs).scored k) :
    ∃ i, Public.visible ((D.derived f).game.run
      (Growing.play (rs i) (fun _ ↦ true)) k world (x,y)) = t := by
  obtain ⟨mem,_,yes⟩ := (Form.mem_scored k _).mp hit
  obtain ⟨i,_,branch⟩ := List.mem_flatMap.mp mem
  refine ⟨i,?_⟩
  rw [← yes]
  exact line_derived D f k x y world branch

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax
