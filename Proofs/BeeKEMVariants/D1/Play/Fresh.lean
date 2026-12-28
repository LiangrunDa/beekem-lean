module

public import Proofs.BeeKEMVariants.D1.Play.Diagram

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Play
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster Stage Controller Replay
open Live.Wide.Select.Meter (Actor)

variable {Q M : ℕ} {P S W A : Type}
    {q : Fin Q} {s : Public Q M P W} {r : Request (Fin M)}

open Preload

def Valid (s : Public Q M P W) :=
  s.idx.Sound s.idx.sent s.idx.state.log.length

theorem refresh (q : Fin Q) (u : Command M) (ok : Valid s)
    (time : s.idx.state.log.length = q.val) :
    s.idx.Sound (s.idx.amend q u) q.val := by
  have old : s.idx.Sound s.idx.sent q.val := time ▸ ok
  have eq : issued s.idx.sent q.val = issued (s.idx.amend q u) q.val := by
    refine List.filter_congr ?_
    intro b mem
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
    rw [List.getElem_take,List.getElem_finRange]
    have lt := (lt_min_iff.mp (show j < min q.val (List.finRange Q).length by
      simpa only [List.length_take] using hj)).1
    exact (Function.update_of_ne (fun h ↦ lt.ne (congrArg Fin.val h)) _ _).symm
  refine ⟨old.valid,old.cat,old.rank.trans (by rw [eq]),?_⟩
  exact fun _ h ↦ Function.update_of_ne (fun p ↦ h.ne (congrArg Fin.val p)) _ _

variable (e : Setup Q M P S W)

theorem valid_next (ok : Valid s) (time : s.idx.state.log.length = q.val) (v : Option W) :
    Valid (respond e s q r v).state := by
  unfold Valid
  rw [respond_length,time]
  exact (refresh q (.inr r) ok time).next (q := q) (u := .inr r) (by
    rw [Stage.Index.amend,Function.update_self])

def Marked (s : Public Q M P W) (a : Addr Q M) :=
  ∃ i ∈ s.idx.state.used, ∃ b, lookup s.idx.sent i = some b ∧ a = session M b

theorem stable_lookup (ok : Valid s) (time : s.idx.state.log.length = q.val)
    {i : ℕ} (mem : i ∈ s.idx.state.hist.seen) :
    ∃ b, lookup s.idx.sent i = some b ∧ lookup (s.idx.amend q (.inr r)) i = some b := by
  obtain ⟨b,_,next,old⟩ := (refresh q (.inr r) ok time).old mem
  exact ⟨b,old,next⟩

theorem marked_next (ok : Valid s) (time : s.idx.state.log.length = q.val)
    (v : Option W) {a : Addr Q M} (h : Marked s a) :
    Marked (respond e s q r v).state a := by
  obtain ⟨i,mem,b,old,rfl⟩ := h
  obtain ⟨b',old',now⟩ := stable_lookup (r := r) ok time (ok.valid.used mem)
  have eq := Option.some.inj (old'.symm.trans old)
  subst b'
  exact ⟨i,Ledger.used_mono s.idx.state r mem,b,now,rfl⟩

theorem loc_hit {a : Point Q M} (h : loc s q r = some a) :
    ∃ i, Ledger.plan s.idx.state r = .ask true i ∧ a = (sessionOf s.idx q i,counter s q) := by
  unfold loc demand at h
  split at h
  · rename_i i hit _
    exact ⟨i,hit,(Option.some.inj h).symm⟩
  contradiction

theorem consume (ok : Valid s) (time : s.idx.state.log.length = q.val)
    {a : Point Q M} (h : loc s q r = some a) :
    ¬Marked s a.1 ∧ (∀ v, Marked (respond e s q r v).state a.1) ∧
      a.2.val = challengeCount s.idx.state.log ∧ r.cost = 1 := by
  obtain ⟨i,ask,rfl⟩ := loc_hit h
  obtain ⟨b,old,now⟩ := stable_lookup (r := r) ok time (Ledger.ask_seen ask)
  dsimp only
  rw [sessionOf,old,Option.getD_some]
  refine ⟨?_,fun v ↦ ⟨i,Ledger.ask_mem ask,b,now,rfl⟩,counter_eq _ _ time,?_⟩
  · rintro ⟨j,mem,b',hit,eq⟩
    have same := (slot_inj.mp eq).1
    subst b'
    exact Ledger.ask_fresh ask ((lookup_unique hit old) ▸ mem)
  · obtain ⟨x,y,eq,_⟩ := Ledger.ask_origin ask
    rw [eq]
    rfl

end BeeKEMVariants.Dynamic.Play
