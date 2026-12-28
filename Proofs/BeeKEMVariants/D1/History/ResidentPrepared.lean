module

public import Proofs.BeeKEMVariants.D1.History.ResidentSchedule

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Resident

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

theorem safe_updates (kept : Resident s.hist p.root)
    (steps : ∀ l i rest, order = l ++ i :: rest →
      Ledger.plan (Ledger.run s (announcements p l)) (.update (p.a i)) = .publish (.update (p.a i))) :
    Resident (Ledger.run s (announcements p order)).hist p.root := by
  induction order generalizing s with
  | nil => exact kept
  | cons i order ih =>
    have yes : Ledger.plan s (.update (p.a i)) = .publish (.update (p.a i)) := steps [] _ _ rfl
    apply ih (s := Ledger.step s (.update (p.a i)))
    · rw [Ledger.history_publish yes]
      exact kept.publish _ (by simpa [Event.row] using p.aa i) (by nofun)
    exact fun l j rest eq ↦ steps (i::l) j rest (by rw [eq,List.cons_append])

variable (d : Schedule p) (X : Input r w)

theorem main_stock : Stock (execute p d.initial).hist (common d) d.old :=
  ⟨fun j ↦ (d.prepared.old j).known,fun j ↦ ⟨_,(d.prepared.old j).event⟩,
    fun j ↦ (d.prepared.old j).skip,fun j ↦ (d.prepared.old j).past⟩

theorem root_frozen : (formed d X).hist.inbox p.root = common d := by
  rw [formed_eq,(prepared d X).untouched _ (fun i _ ↦ (p.aa i).symm)]
  exact (first_phase d.indexed (List.nodup_finRange r) (fun i _ ↦ d.waiting i)
    X (fun _ ↦ ∅)).2.2 p.root (fun j _ ↦ (p.aa j).symm) (fun j _ ↦ (p.ba j).symm)

theorem root_stable (ok : Certified d) : Resident (formed d X).hist p.root := by
  rw [formed_eq]
  apply safe_updates
  · exact ok.resident.quiet (Ledger.run_extends _ _) (d.loading_ok X (fun _ ↦ ∅)).1.same
  exact fun l i rest split ↦ ((prepared d X).atRow l i rest split).1

theorem old_exact (ok : Certified d) (j : ℕ) :
    j ∈ (execute p d.initial).hist.seen ↔ j ∈ common d ∨ ∃ l, d.old l = j := by
  refine ⟨ok.exact j,?_⟩
  rintro (mem|⟨l,rfl⟩)
  · exact (execute p d.initial).hist.sub _ mem
  exact (main_stock d).known l

theorem fresh_row (i : Fin r) (Z : Finset (Fin w)) :
    number (w := w) i ∉ common d ∪ Z.map d.old := by
  have seen := (d.prepared.main.toScene.select (main_stock d) Z).sub
  intro h
  have lt := (execute p d.initial).hist.before (seen h)
  rw [d.count] at lt
  unfold number at lt
  omega

theorem old_scene (j : Fin w) :
    let g := (formed d X).hist
    Scene g (g.dag.atEvent (d.old j)) {p.former j,p.root} := by
  have le := (prepared_later d X).hist
  have before := d.prepared.old j
  dsimp only
  rw [le.atEvent before.known]
  exact before.pair.later le

theorem new_scene (i : Fin r) :
    let g := (formed d X).hist
    Scene g (g.dag.atEvent (number (w := w) i)) (team p i) := by
  have pre := d.waiting i
  have scene := pre.couple.roster.select pre.stock (X i)
  have actual := (prepared_row d X i).2
  dsimp only
  rw [DAG.atEvent]
  have hit := (Ledger.index_sound actual.index).1
  have fresh := D1LocalShared.not_included d i i (X i)
  have live := (scene.later (prepared_later d X).hist).rotate hit fresh actual.past.le actual.event
  rw [actual.past]
  exact live

structure Authorized (g : History U) (i : ℕ) (o : U) : Prop where
  seen : i ∈ g.seen
  session : (g.event i).row.isSome
  member : In g (g.dag.atEvent i) o
  age : D1Recovery.age g i o = 0

theorem Authorized.later (a : Authorized g i o) (le : g.Extends h) (fixed : Resident h o) :
    Authorized h i o := by
  have mem := (le.active_event a.seen).mpr a.member
  exact ⟨le.seen a.seen,by rw [le.event _ a.seen]; exact a.session,mem,
    fixed.age (le.seen a.seen) mem⟩

theorem old_auth (ok : Certified d) (j : Fin w) :
    Authorized (formed d X).hist (d.old j) p.root := by
  have le := (prepared_later d X).hist
  have old := d.prepared.old j
  have live := (old_scene d X j).inside p.root (by simp)
  refine ⟨le.seen old.known,?_,live,(root_stable d X ok).age (le.seen old.known) live⟩
  rw [le.event _ old.known,old.event]
  rfl

theorem new_auth (ok : Certified d) (i : Fin r) :
    Authorized (formed d X).hist (number (w := w) i) p.root := by
  have hit := (Ledger.index_sound (prepared_row d X i).2.index).1
  have live := (new_scene d X i).inside p.root (by simp [team])
  refine ⟨hit,?_,live,(root_stable d X ok).age hit live⟩
  rw [(prepared_row d X i).2.event]
  rfl

end BeeKEMVariants.Dynamic.D1Resident
