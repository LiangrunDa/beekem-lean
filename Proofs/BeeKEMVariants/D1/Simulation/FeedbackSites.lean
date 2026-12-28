module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackLocalTime

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

namespace Sites
open Head.LocalName D1Wire

def single (M Q : ℕ) (old new d site : Word) (y : ℕ) :=
  let u := Fields.get site y
  if Signal.hit d y then Local.advance M u (Signal.message M Q old new d y) else u

def step (M Q : ℕ) (old new d site : Word) :=
  tab M (single M Q old new d site)

def width (M Q : ℕ) := 2*M + Q + 7

def size (M Q : ℕ) :=
  listBudget M (pairBudget (listBudget M (width M Q)) (pairBudget (listBudget 2 (width M Q)) Q))

def engine : Core.Front := ⟨fun M ↦ tab M (fun _ ↦ Local.empty M),step,size⟩

theorem time : engine.Time where
  start := tab_time id' (Local.empty_time (ComputableInPolyTime.fst encUnary encUnary))
  limit := by
    intro X e m q hm hq
    unfold engine size listBudget pairBudget width
    fun_prop
  step := by
    intro X e m q old new d site hm hq hold hnew hd hs
    apply tab_time hm
    have p := ComputableInPolyTime.fst e encUnary
    have i := ComputableInPolyTime.snd e encUnary
    have u := get_time (hs.comp p) i
    have sig := Signal.message_time (hm.comp p) (hq.comp p) (hold.comp p) (hnew.comp p) (hd.comp p) i
    exact (Signal.hit_time (hd.comp p) i).ite (Local.advance_time (hm.comp p) u sig) u

noncomputable section
variable {α β γ : Type} (tr : Stage.Trace Q M α β γ A)

def current (n : ℕ) (y : Fin M) :=
  Hot.project (address (tr.base n).state) ((publicLog tr n).site y)

def cache (n : ℕ) := arr (fun y : Fin M ↦ Local.code (current tr n y))

theorem pre (q : Fin Q) (y : Fin M) :
    current tr q.val y = Hot.project (address (tr.idx q).state) (Meta.station tr q y) := by
  rw [current,← tr.old]
  rfl

theorem stable (q : Fin Q) (y : Fin M) :
    current tr q.val y =
      Hot.project (address (tr.base (q.val+1)).state) (Meta.station tr q y) := by
  rw [pre]
  exact Hot.project_stable (Meta.tracked tr q y).valid (fun i hi ↦
    (address_stable (tr.certified q).valid (tr.log_inc q) ((tr.idx q).state.hist.sub y hi)).symm)

theorem post {q : Fin Q} {req : Request (Fin M)} (cmd : tr.cmd q = .inr req) :
    (tr.base (q.val+1)).state = Ledger.step (tr.idx q).state req := by
  rw [tr.ending,Stage.Trace.after,cmd]
  rfl

theorem changed {q : Fin Q} {req : Request (Fin M)} (cmd : tr.cmd q = .inr req) (y : Fin M) :
    single M Q (Core.recorded Q (tr.idx q).state) (Core.recorded Q (tr.base (q.val+1)).state)
      (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q))) (cache tr q.val) y.val =
        Local.code (current tr (q.val+1) y) := by
  have h := Flat.room (tr.sound (q.val+1) q.isLt)
  rw [post tr cmd] at h
  have eq := stable tr q y
  rw [post tr cmd] at eq
  have lhs : current tr (q.val+1) y =
      Hot.project (address (Ledger.step (tr.idx q).state req))
        (Head.Trace.advance (Meta.token M) y (tr.idx q).state req (Meta.station tr q y)) := by
    rw [current,post tr cmd,← Meta.step_station tr cmd]
    rfl
  simp only [single,cache,get_arr,cmd,Stage.Index.plan,post tr cmd,Signal.hit_eq,eq,lhs]
  unfold Head.Trace.advance
  cases touch : Head.Trace.touch (tr.idx q).state req y with
  | none => rfl
  | some i =>
    dsimp only [Option.isSome_some,↓reduceIte]
    rw [Signal.message_eq touch h.le,Local.advance_eq _ _ y]
    exact congrArg Local.code
      (Hot.step_eq Local.token y (Meta.station tr q y) (address_author _ i)
        ((tr.idx q).state.hist.inbox y)).1

theorem first : engine.start M = cache tr 0 := by
  apply tab_eq
  intro y
  rw [Local.empty_eq,current,public_start]
  exact congrArg Local.code (Hot.project_empty _).symm

theorem valid {n : ℕ} (le : n ≤ Q) (y : Fin M) :
    Head.State.Valid (Meta.token M) y (tr.base n).state.hist
      ((tr.base n).state.hist.inbox y) ((publicLog tr n).site y) := by
  rw [← Meta.requests_run tr n le]
  exact (Head.Trace.tracked ..).valid

private theorem real_bound {n i : ℕ} (le : n ≤ Q) (known : i ∈ (tr.base n).state.hist.seen) :
    (Local.real (Counts.name (address (tr.base n).state i))).length ≤ width M Q := by
  have := Meta.address_seq (tr.sound n le).valid known
  have := Meta.seen_limit tr le
  simp only [Local.real,Counts.name,Counts.label,TreeStack.size_pair,unaryWord_length,
    List.length_cons,List.length_nil,width]
  omega

theorem room (n : ℕ) (le : n ≤ Q) : (cache tr n).length ≤ engine.limit M Q := by
  apply arrBudget_le
  intro y
  let q := (publicLog tr n).site y
  have auth := valid tr le y
  have limit : 2*q.files.length ≤ n := (Meta.papers_limit tr n y).1
  have serial : q.files.length ≤ Q := by omega
  let f := address (tr.base n).state
  apply pairBudget_le (arrBudget_le _) (pairBudget_le (listBudget_le _ _) _)
  · intro x
    change (Local.entry ((q.top.pick x).map f)).length ≤ width M Q
    by_cases hit : x ∈ q.top.keys
    · have inside : q.top.slot x ∈ (tr.base n).state.hist.inbox y := by
        rw [← auth.exactView]
        exact Head.Frame.slot_mem hit
      rw [Head.Frame.pick,ite_eq_left hit,Option.map_some,Local.entry]
      exact real_bound tr le ((tr.base n).state.hist.sub _ inside)
    rw [Head.Frame.pick,ite_eq_right hit,Option.map_none,Local.entry]
    exact Nat.zero_le _
  · change ((Head.LocalName.links f q.top.z).map Local.ref).length ≤ _
    rw [List.length_map,Head.LocalName.length_links]
    exact auth.short
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    cases j with
    | real i =>
      have inBox : i ∈ (tr.base n).state.hist.inbox y :=
        auth.earlier.scope auth.exactView _ hj
      exact real_bound tr le ((tr.base n).state.hist.sub _ inBox)
    | note i =>
      have bound : i < q.files.length := auth.earlier _ hj
      change (Local.note i).length ≤ width M Q
      simp only [Local.note,TreeStack.size_pair,unaryWord_length,List.length_nil,width]
      omega
  · change (unaryWord q.files.length).length ≤ _
    rw [unaryWord_length]
    exact serial

theorem tracks (run : Stage.Trace Q (M+1) α β γ A) :
    Core.Shadow run engine (cache run) where
  first := first run
  room := room run
  step := fun _ _ cmd ↦ tab_eq (changed run cmd)

end
end Sites

end BeeKEMVariants.Dynamic.Feedback
