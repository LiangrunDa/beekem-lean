module

public import Proofs.BeeKEM.Security.LiveAgreementObservePolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe

open Cost (Tick)
open IdealSecret SingleChallenge Wide.Select.Common.Pack

variable {U Ω R : Type} {P : Suite} {n k j q : Nat}

variable [DecidableEq U]

open Phase.Traffic.Bands (truncate)

theorem run_sized (v : State U) {i : Nat} (h : Sized v i) (rs : List (Request U)) :
    Sized (run v rs).value (i + rs.length) := by
  induction rs generalizing v i with
  | nil => exact h
  | cons r rs ih =>
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
    exact ih _ (h.step r)

def monitor (F : Live.Monitor.Policy U R (State U)) (hello : R)
    (rs : List (Request U × R)) : State U :=
  rs.foldl (fun x e ↦ (F.step x e.1 e.2).value) (F.boot hello).value

structure Tracks (F : Live.Monitor.Policy U R (State U)) : Prop where
  init : ∀ y, (F.boot y).value = start
  step : ∀ v r y, (F.step v r y).value = (Observe.step v r).value

theorem policy_tracks (R : Type) (test : Test U) : Tracks (policy (R := R) test) :=
  ⟨fun _ ↦ rfl,fun _ _ _ ↦ rfl⟩

theorem Tracks.monitors {F : Live.Monitor.Policy U R (State U)} (ok : Tracks F)
    (hello : R) (rs : List (Request U × R)) :
    monitor F hello rs = (run start (rs.map Prod.fst)).value := by
  rw [monitor,ok.init]
  generalize start = v
  induction rs generalizing v with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons,ok.step,ih]
    rfl

variable {D : Data U Ω P n} {f : Transform Ω n} {G : Machine U Ω P n}
  {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Game.Player U (Response U P n)}
  {st : Backend U Ω P} {a : Strategy U (Response U P n)} {v : State U}
  {pre tail : List (Frame U Ω P n)}

theorem truncate_frames (l : Nat) :
    frames G k ω w j st (truncate a l) = (frames G k ω w j st a).take l := by
  induction l generalizing j st a with
  | zero => simp only [truncate,frames,List.take_zero]
  | succ l ih =>
    cases a with
    | stop => rfl
    | ask r next =>
      simp only [truncate,frames,List.take_succ_cons,ih]

theorem truncate_journal (part : journal G k ω w A = pre ++ tail) :
    journal G k ω w (fun y ↦ truncate (A y) pre.length) = pre := by
  have eq : journal G k ω w (fun y ↦ truncate (A y) pre.length) =
      (journal G k ω w A).take pre.length := truncate_frames _
  rw [eq,part,List.take_left]

def publicPair (p : Frame U Ω P n) : Request U × Response U P n :=
  (p.request,p.answer.reply)

theorem replay_prefix (part : journal (D.derived f).game k ω w A = pre ++ tail) :
    let v := (run start (pre.map Frame.request)).value
    v.log = pre.map Frame.log ∧ v.dag = replay (pre.map Frame.log) := by
  let B := fun y ↦ truncate (A y) pre.length
  have eq : journal (D.derived f).game k ω w B = pre := truncate_journal part
  have pair := observes D f k ω w B
  dsimp only at pair
  rw [eq] at pair
  have logged : pre.map Frame.log = ((D.derived f).game.run B k w ω).log :=
    eq ▸ journal_log (G := (D.derived f).game) (k := k) (ω := ω) (w := w) (A := B)
  exact ⟨(fits_prefix part).log,pair.2.trans
    ((replay_derived D k ω w B f).trans (congrArg replay logged.symm))⟩

theorem actual {F : Live.Monitor.Policy U (Response U P n) (State U)} (ok : Tracks F)
    (part : journal (D.derived f).game k ω w A = pre ++ tail) :
    let G := (D.derived f).game
    let v := monitor F (G.init k ω).2 (pre.map publicPair)
    let t := G.run A k w ω
    Sized v pre.length ∧ v.log = pre.map Frame.log ∧
      v.dag = (D.sample (point G k ω w A tail)).net.dag ∧
      v.dag = replay v.log ∧ StableLog v.dag t.dag v.log t.log := by
  dsimp only
  rw [ok.monitors,List.map_map]
  change Sized (run start (pre.map Frame.request)).value pre.length ∧ _
  obtain ⟨logEq,graphEq⟩ := replay_prefix part
  refine ⟨?_,logEq,(fits_prefix part).dag,?_,?_⟩
  · simpa only [List.length_map,Nat.zero_add] using run_sized start sized_start
      (pre.map Frame.request)
  · exact graphEq.trans (congrArg replay logEq.symm)
  change StableLog (run start (pre.map Frame.request)).value.dag _
    (run start (pre.map Frame.request)).value.log _
  rw [graphEq,logEq]
  apply stable_log_derived
  rw [← journal_log,part,List.map_append]
  exact List.prefix_append _ _

end Observe

end Proofs.BeeKEM.Security.Live.Agreement
