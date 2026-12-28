module

public import Proofs.BeeKEM.Security.SelectLevelsOnlineCompare
public import Proofs.BeeKEM.Security.SelectLevelsEngine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

variable {a : Nat} {M N : Profile m q} {T U : Table P m q h}

structure Tables (a : Nat) (M N : Profile m q) (T U : Table P m q h) : Prop where
  profile : Agree a M N
  init : ∀ x, T (Wide.init x) = U (Wide.init x)
  spare : ∀ i l, T (Wide.spare i l) = U (Wide.spare i l)
  focus : ∀ i, i.val < a → ∀ l, T (Wide.focus i l) = U (Wide.focus i l)

theorem Agree.tables (eq : Agree a M N) (j : Slot q)
    (x : Draw P m q h) (pool : Index m q h → P.PK) (vs : Fin h → Version P) :
    Tables a M N (rebuild M j x pool vs) (rebuild N j x pool vs) := by
  refine ⟨eq,?_,fun _ _ ↦ rfl,?_⟩
  · intro y
    have mark : M.mark (Wide.init (q := q) (h := h) y) = N.mark (Wide.init (h := h) y) :=
      congrFun eq.init y
    unfold rebuild fromSlot
    rw [mark]
  intro i lt l
  have mark : M.mark (focus i l) = N.mark (focus i l) := by
    change decide (l.val < M.keep i) = decide (l.val < N.keep i)
    rw [eq.keep _ lt]
  unfold rebuild fromSlot
  rw [mark]

namespace Tables

theorem earlier (eq : Tables a M N T U) (le : i.val ≤ a)
    {c : Address m q h} (past : old i c) : T c = U c := by
  rcases c with x | ⟨j,l⟩ | ⟨j,l⟩
  · exact eq.init x
  · exact eq.spare j l
  exact eq.focus j ((show j.val < i.val from past).trans_le le) l

theorem find (eq : Tables a M N T U) (le : i.val ≤ a) {f g : Address m q h → Bool}
    (agree : ∀ c, old i c → f c = g c) (p : P.PK) :
    search i f T p = search i g U p := by
  unfold search
  congr 1
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [usable_iff,usable_iff]
  exact and_congr_right fun past ↦ by rw [agree _ past,eq.earlier le past]

theorem check_eq (eq : Tables a M N T U) (op : Nat) (lt : (Repeated.slot q op).val < a) :
    check M T op = check N U op := by
  funext l p
  unfold check
  rw [eq.find lt.le _ p]
  intro c prior
  rw [Profile.allow,Profile.allow,eq.profile.keep _ lt,eq.profile.marks lt.le prior]

theorem recipient_eq (eq : Tables a M N T U) (le : i.val ≤ a) (p : P.PK) :
    recipient i T p = recipient i U p := by
  have same : prior i T = prior i U := funext fun _ ↦ eq.earlier le (limit_old _ _)
  unfold recipient Wide.lookup
  rw [same]

theorem route_eq (eq : Tables a M N T U) (hh : 0 < h) (lt : i.val < a)
    (l : Fin h) (p : P.PK) : route M hh i T l p = route N hh i U l p := by
  have same := eq.find lt.le (f := M.mark) (g := N.mark)
    (fun _ old ↦ eq.profile.marks lt.le old) p
  simp only [route,address,eq.profile.keep i lt,same,eq.recipient_eq lt.le p]

theorem cells_eq (eq : Tables a M N T U) (lt : i.val < a) (x : Draw P m q h) :
    cells T x i = cells U x i := by
  funext l
  rw [cells,cells,eq.focus i lt]

theorem local_eq (eq : Tables a M N T U) (lt : i.val < a) (x : Draw P m q h)
    (l : Fin h) (r : Index m q h) : localBox T x i l r = localBox U x i l r := by
  simp only [localBox,eq.focus i lt,eq.cells_eq lt]

end Tables

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
