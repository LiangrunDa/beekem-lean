module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesLog
public import Proofs.BeeKEM.Security.GeneralSelectEntries

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles

open Growing Live.Wave Wide Wide.Select Wide.Select.Common.Pack

variable {m n k r e j o c d : Nat} {P : Suite}
    {a b x y u : User m} {xs work : List (User m)}
    {t w : Row (User m)} {rows : List (Row (User m))}
    {g : DAG} {s : View} {qs pre post : List (Query (User m))}

def Isolated (g : DAG) (qs : List (Query (User m))) (c : Nat) : Prop :=
  ∀ x e, c < e → Query.update x e ∈ qs →
    ∀ j ∈ g.past e, c < j → Query.update x j ∈ qs

theorem isolated {h : Public.Group (User m) P} (single : Private h (base xs) (records r rows)) :
    Isolated h.net.dag (history a b xs r rows) (base xs) := by
  intro x e late rot j seen old
  have mem := (single x e late).mpr (after late rot)
  exact List.mem_append_right _ ((single x j old).mp (h.localClosed x _ mem seen))

structure Ordered (a b : User m) (xs : List (User m)) (r : Nat) (g : DAG)
    (rows : List (Row (User m))) : Prop where
  good : (a :: b :: xs).Nodup
  valid : ∀ t ∈ rows, t.Valid g (base xs) r
  single : Isolated g (history a b xs r rows) (base xs)
  serial : Serial 1 (history a b xs r rows)
  actual : Timing.EntryLog g (history a b xs r rows)

local notation "Y" => history a b xs r rows

namespace Ordered

variable (track : Ordered a b xs r g rows)
include track

theorem owner (old : base xs < j) (l : j ∈ g.past e)
    (up : Query.update x e ∈ Y) (rot : Query.update y j ∈ Y) : x = y := by
  have late := old.trans (g.ranked l)
  exact track.actual.unique j (Nat.zero_lt_of_lt old) _ _ (track.single x e late up j l old) rot

theorem split (first : base xs < e) (second : base xs < j)
    (up : Query.update x e ∈ Y) (rot : Query.update y j ∈ Y) (ne : x ≠ y) :
    Concurrent g e j := by
  refine ⟨?_,fun past ↦ ne (track.owner first past rot up).symm,
    fun past ↦ ne (track.owner second past up rot)⟩
  rintro rfl
  exact ne (track.actual.unique _ (Nat.zero_lt_of_lt first) _ _ up rot)

theorem independent (ht : t ∈ rows) (hw : w ∈ rows) (ne : t.who ≠ w.who)
    (i j : Nat) (li : i ≤ r) (lj : j ≤ r) : Concurrent g (t.op+i) (w.op+j) :=
  track.split ((track.valid _ ht).late.trans_le (Nat.le_add_right _ _))
    ((track.valid _ hw).late.trans_le (Nat.le_add_right _ _))
    (turned ht li) (turned hw lj) ne

theorem ordered (up : Query.update x e ∈ Y) (rot : Query.update x j ∈ Y)
    (first : 0 < e) (lt : e < j) : e ∈ g.past j := by
  rcases track.actual.ordered x e j first (first.trans lt) up rot with old | bad
  · exact (Finset.mem_insert.mp old).resolve_left lt.ne
  rcases Finset.mem_insert.mp bad with eq | later
  · exact (lt.ne eq.symm).elim
  exact (lt.asymm (g.ranked later)).elim

theorem before (ht : t ∈ rows) (hw : w ∈ rows) (same : t.who = w.who)
    (lt : t.op + r < w.op) : t.op + r ∈ w.prior := by
  have first := turned (a := a) (b := b) (xs := xs) ht (Nat.le_refl r)
  rw [same] at first
  have late := (track.valid _ ht).late
  have mem := track.ordered first (turned hw (Nat.zero_le r)) (by omega) lt
  rw [(track.valid _ hw).past 0 (Nat.zero_le _)] at mem
  simpa [Row.snapshot] using mem

theorem restored (ht : t ∈ rows) (hw : w ∈ rows) (same : t.who = w.who)
    (le : w.op + r ≤ t.op + r) : w.op + r ∈ g.atEvent (t.op + r) := by
  rcases le.eq_or_lt with eq | lt
  · exact Finset.mem_insert.mpr (.inl eq)
  have first := turned (a := a) (b := b) (xs := xs) hw (Nat.le_refl r)
  rw [←same] at first
  have late := (track.valid _ hw).late
  exact Finset.mem_insert_of_mem (track.ordered first (turned ht le_rfl) (by omega) lt)

end Ordered

end LocalCycles
end Proofs.BeeKEM.Security.Live.Phase
