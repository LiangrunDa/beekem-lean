module

public import Proofs.BeeKEM.Security.SelectLevelsOnlineTables

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Tables

variable {a : Nat} {M N : Profile m q} {T U : Table P m q h}
    (eq : Tables a M N T U) (hh : 0 < h) (lt : i.val < a) (x : Draw P m q h)

include eq lt

theorem box_eq (l : Fin h) (v : Version P) (p : P.PK) :
    projectBox M hh i T x l v p = projectBox N hh i U x l v p := by
  have dst := (routed N hh i U l p).1
  unfold projectBox
  rw [eq.route_eq hh lt,eq.profile.keep _ lt]
  dsimp only
  rw [eq.profile.marks lt.le dst,eq.local_eq lt]

theorem supplied_eq (l : Fin h) (ps : List P.PK) (v : Version P) :
    project M hh i T x l ps v = project N hh i U x l ps v := by
  rw [project,project,show projectBox M hh i T x l v = projectBox N hh i U x l v from
    funext (eq.box_eq hh lt x l v)]

theorem payload_eq (fill : P.SK) (cut : Nat) (l : Fin h) (p : P.PK) :
    payload M hh fill i T x (root x i) (allKeys T) (cells T x i) cut l p =
      payload N hh fill i U x (root x i) (allKeys U) (cells U x i) cut l p := by
  have dst := (routed N hh i U l p).1
  have reg : allKeys T (route N hh i U l p) = allKeys U (route N hh i U l p) :=
    eq.earlier lt.le dst
  unfold payload
  rw [eq.route_eq hh lt,eq.profile.keep _ lt]
  dsimp only
  rw [eq.profile.marks lt.le dst,eq.local_eq lt,eq.cells_eq lt,reg]

theorem internal_eq (fill : P.SK) (b : Nat) (l : Fin h) (ps : List P.PK) :
    project M hh i T x l ps (Levels.rest M fill b T x i l) =
      project N hh i U x l ps (Levels.rest N fill b U x i l) := by
  rw [Levels.rest,Levels.rest,eq.profile.keep _ lt,project_emit,project_emit]
  have f := funext (eq.payload_eq hh lt x fill
    (if i.val < b then min h (N.keep i) else 0) l)
  rw [f,eq.cells_eq lt]

theorem layer_eq (fill : P.SK) (j : Slot q) (l : Fin h) (u : User m)
    (b : Tree (User m) P) (vs : Fin h → Version P) :
    project M hh i T x l (targets T i u b l)
      (if i = j ∧ l.val < M.keep j then vs l else Levels.rest M fill j.val T x i l) =
    project N hh i U x l (targets U i u b l)
      (if i = j ∧ l.val < N.keep j then vs l else Levels.rest N fill j.val U x i l) := by
  have trg : targets T i u b l = targets U i u b l := by rw [targets,targets,eq.spare]
  rw [trg]
  by_cases same : i = j
  · subst j
    rw [eq.profile.keep _ lt]
    split
    · exact eq.supplied_eq hh lt x _ _ _
    exact eq.internal_eq hh lt x _ _ _ _
  simp only [same,false_and,ite_false]
  exact eq.internal_eq hh lt x _ _ _ _

theorem packet_eq (fill : P.SK) (j : Slot q) (u : User m)
    (b : Tree (User m) P) (vs : Fin h → Version P) :
    packet M hh T x i (fun l ↦
      if i = j ∧ l.val < M.keep j then vs l else Levels.rest M fill j.val T x i l) u b =
    packet N hh U x i (fun l ↦
      if i = j ∧ l.val < N.keep j then vs l else Levels.rest N fill j.val U x i l) u b := by
  unfold packet
  rw [eq.focus _ lt]
  exact congrArg (fun f ↦ Patch.mk _ (List.ofFn f).reverse)
    (funext fun l ↦ eq.layer_eq hh lt x fill j l u b vs)

end Tables

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
