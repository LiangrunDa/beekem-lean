module

public import Mathlib.Data.List.GetD
public import Proofs.BeeKEMVariants.D1.Simulation.LoopTime

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Loop

open Replay Trials
open Proofs.BeeKEM.Security.PPT (Word)

variable {X α β τ : Type} {B R : ℕ}

theorem scan_find {A Y : Type} (f : A → Option Y) (n : ℕ) (w : Fin n → A)
    (test : ℕ → Bool) (value : ℕ → Y)
    (spec : ∀ i : Fin n, f (w i) = if test i then some (value i) else none) :
    scan f n w = ((List.range n).find? test).map value := by
  induction n generalizing test value with
  | zero => rfl
  | succ n ih =>
    rw [scan, spec, List.range_succ_eq_map, List.find?_cons, Fin.val_zero]
    cases test 0 with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.find?_map, Option.map_map]
      exact ih (fun i ↦ w i.succ) (test ∘ Nat.succ) (value ∘ Nat.succ)
        (fun i ↦ spec i.succ)

def modeAt (p : D1Index.Path) (k : ℕ) : Rule :=
  let rt := p.getD k (false,false)
  if rt.2 then high rt.1 else low rt.1

theorem mode_val (p : D1Index.Path) (k : ℕ) :
    (modeAt p k).val = rule (p.getD k (false,false)) := by
  unfold modeAt
  obtain ⟨a,b⟩ := p.getD k (false,false)
  cases a <;> cases b <;> rfl

def tag (v : Option (Fin B)) := v.elim 0 (fun b ↦ b.val + 1)

def link : Child B → Bool × ℕ
  | .skip => (false,0)
  | .leaf a => (false,a.val+1)
  | .fork a => (true,a.val+1)

theorem tag_le (v : Option (Fin B)) : tag v ≤ B := by
  cases v with
  | none => exact Nat.zero_le _
  | some b => exact b.isLt

theorem tag_eq (v : Option (Fin B)) (b : Fin B) :
    tag v = b.val + 1 ↔ v = some b := by
  cases v <;> simp [tag, Fin.val_inj]

structure Model (B R : ℕ) (α β : Type) where
  g : α → β
  T : Replay.Tree B β
  u : Select B β
  F : Env B β → Bool
  path : D1Index.Path
  rows : ℕ → Tapes B α R
  initial : Env B β

namespace Model
variable (m : Model B R α β)

def pick : ℕ → Select B β
  | 0 => m.u
  | k+1 => down m.T (pick k) (m.path.getD k (false,false)).1

def level : ℕ → Env B β → Bool
  | 0, d => m.F d
  | k+1, d =>
    match resume m.g (m.pick k) R (modeAt m.path k) d (m.rows k) with
    | none => false
    | some (_,e) => level k e

theorem roll_suffix (p : D1Index.Path) (k : ℕ)
    (rest : m.path.drop k = p) (len : k+p.length = m.path.length)
    (u : Select B β) (f : Sampler B β τ) (t : τ)
    (hu : u = m.pick k) (hf : ∀ b d, f b d t = m.level k d) :
    (Boolean.roll m.g m.T R p u f).1 = m.pick m.path.length ∧
    ∀ b d, (Boolean.roll m.g m.T R p u f).2 b d
      ((fun j ↦ m.rows (k + j.val)), t) = m.level m.path.length d := by
  induction p generalizing τ k u f with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at len
    subst k
    exact ⟨hu, hf⟩
  | cons rt p ih =>
    obtain ⟨r,s⟩ := rt
    have atK : m.path.getD k (false,false) = (r,s) := by
      rw [List.getD_eq_getElem?_getD, ← List.head?_drop, rest]
      rfl
    have rest' : m.path.drop (k+1) = p := by rw [← List.drop_drop, rest]; rfl
    have len' : k+1+p.length = m.path.length := by simp only [List.length_cons] at len; omega
    let rule' := if s then high r else low r
    let f' := Trials.lift m.g u R rule' f
    have hu' : down m.T u r = m.pick (k+1) := by rw [pick,atK,hu]
    have hf' (b : Fin B) (d : Env B β) :
        f' b d (m.rows k, t) = m.level (k+1) d := by
      rw [level]
      have mode : modeAt m.path k = rule' := by simp only [modeAt,atK,rule']
      simp only [f',Trials.lift,realize,hu,mode]
      cases resume m.g (m.pick k) R rule' d (m.rows k) with
      | none => rfl
      | some pair => exact hf pair.1 pair.2
    obtain ⟨pick', score'⟩ := ih (k+1) rest' len' (down m.T u r) f' (m.rows k,t) hu' hf'
    refine ⟨pick', fun b d ↦ ?_⟩
    rw [Boolean.roll]
    have step : (fun i : Fin p.length ↦ m.rows (k+i.succ.val)) =
        fun i ↦ m.rows (k+1+i.val) := by
      funext i
      rw [Fin.val_succ, show k + (i.val+1) = k+1+i.val by omega]
    simp only [step, Fin.val_zero, Nat.add_zero]
    exact score' b d

theorem roll_value (b : Fin B) (d : Env B β) :
    (Boolean.roll m.g m.T R m.path m.u (pureScore (fun _ ↦ m.F))).2 b d
      ((fun j ↦ m.rows j.val), ()) = m.level m.path.length d := by
  simpa only [Nat.zero_add] using (m.roll_suffix m.path 0 (by simp) (by simp)
    m.u (pureScore (fun _ ↦ m.F)) () rfl (fun _ _ ↦ rfl)).2 b d

theorem roll_pick :
    (Boolean.roll m.g m.T R m.path m.u (pureScore (fun _ ↦ m.F))).1 =
      m.pick m.path.length :=
  (m.roll_suffix m.path 0 (by simp) (by simp) m.u (pureScore (fun _ ↦ m.F)) ()
    rfl (fun _ _ ↦ rfl)).1

end Model

inductive Valid (p : D1Index.Path) (B R : ℕ) : ℕ → History → Prop
  | empty : Valid p B R p.length []
  | push {k : ℕ} {h : History} (old : Valid p B R (k+1) h) (b : Fin B) (i : Fin R) :
      Valid p B R k (stamp p (b.val+1) k i.val :: h)

theorem Valid.length {p : D1Index.Path} {h : History} {k : ℕ} (a : Valid p B R k h) :
    k + h.length = p.length := by
  induction a with
  | empty => rfl
  | push _ _ _ ih => simp only [List.length_cons]; omega

theorem Valid.bounds {p : D1Index.Path} {h : History} {k : ℕ} (legal : Valid p B R k h)
    {e : Edit} (he : e ∈ h) :
    e.1 < B ∧ k ≤ e.2.1 ∧ e.2.1 < p.length ∧ e.2.2.1 < R ∧ e.2.2.2 < 3 := by
  induction legal with
  | empty => contradiction
  | @push k h old b i ih =>
    rcases List.mem_cons.mp he with rfl | tail
    · have len := old.length
      simp only [stamp, Nat.add_sub_cancel, ← mode_val]
      exact ⟨b.isLt,le_rfl,by omega,i.isLt,(modeAt p k).isLt⟩
    obtain ⟨hb,before,after,hi,hs⟩ := ih tail
    exact ⟨hb,Nat.le_of_succ_le before,after,hi,hs⟩

namespace Model
variable (m : Model B R α β)

def job (x : X) : Job X := (x,B,R,m.path)

def apply (mark : Edit) (d : Env B β) :=
  let (b,k,i,s) := mark
  if ok : b < B ∧ i < R ∧ s < 3 then
    start d ⟨b,ok.1⟩ ⟨s,ok.2.2⟩ (m.g ∘ m.rows k ⟨i,ok.2.1⟩)
  else d

def replay (h : History) : Env B β := h.foldr m.apply m.initial

theorem replay_step (b : Fin B) (k : ℕ) (i : Fin R) (h : History) :
    m.replay (stamp m.path (b.val+1) k i.val :: h) =
    start (m.replay h) b (modeAt m.path k) (m.g ∘ m.rows k i) := by
  simp only [replay, List.foldr_cons, apply, stamp, Nat.add_sub_cancel, ← mode_val,
    b.isLt, i.isLt, Fin.isLt, and_self, ↓reduceDIte]

end Model

structure Faithful (O : Sensor X) (x : X) (m : Model B R α β) : Prop where
  root : ∀ {k h}, Valid m.path B R k h → O.root (x,h) = tag (m.u (m.replay h))
  edge : ∀ {k h}, Valid m.path B R k h → ∀ b : Fin B, ∀ r,
    O.edge ((x,h),b.val,r) = link (m.T.edge r b (m.replay h))
  verdict : ∀ {h}, Valid m.path B R 0 h → O.verdict (x,h) = m.F (m.replay h)

namespace Faithful
variable {O : Sensor X} {x : X} {m : Model B R α β} (ok : Faithful O x m)
    {k n : ℕ} {h : History}
include ok

theorem walk_value (legal : Valid m.path B R n h) (v : Option (Fin B)) (rt : Bool × Bool) :
    walk O ((x,h),B) (tag v) rt =
      tag (v.bind fun b ↦ (m.T.edge rt.1 b (m.replay h)).inner) := by
  cases v with
  | none => rfl
  | some b =>
    simp only [walk,tag,Option.elim_some,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,
      ok.edge legal,Option.bind_some]
    cases m.T.edge rt.1 b (m.replay h) with
    | skip | leaf => rfl
    | fork a => exact min_eq_right a.isLt

theorem depth_value (legal : Valid m.path B R n h) (within : k ≤ m.path.length) :
    atDepth O (m.job x) h k = tag (m.pick k (m.replay h)) := by
  induction k with
  | zero =>
    simp only [atDepth,Model.job,select,List.take_zero,List.foldl_nil,ok.root legal,
      Model.pick,min_eq_right (tag_le _)]
  | succ k ih =>
    have prev := ih (by omega)
    unfold atDepth Model.job select at prev ⊢
    simp only [List.take_succ_eq_append_getElem (show k < m.path.length from within),
      List.foldl_append,List.foldl_cons,List.foldl_nil,prev]
    rw [ok.walk_value legal, Model.pick,
      List.getD_eq_getElem _ _ (show k < m.path.length from within)]
    rfl

theorem pick_value (legal : Valid m.path B R n h) :
    select O x B h m.path = tag (m.pick m.path.length (m.replay h)) := by
  simpa only [atDepth,Model.job,List.take_length] using ok.depth_value legal le_rfl

theorem first_value (legal : Valid m.path B R (k+1) h) (b : Fin B) :
    scan (attempt m.g (m.pick k) b (modeAt m.path k) (m.replay h)) R (m.rows k) =
      (first O (m.job x) h k (b.val+1)).map
        (fun i ↦ m.replay (stamp m.path (b.val+1) k i :: h)) := by
  have len := legal.length
  refine scan_find _ _ _ (passes O (m.job x) h k (b.val+1)) _ ?_
  intro i
  have current := ok.depth_value (legal.push b i) (k := k) (by omega)
  have hit : passes O (m.job x) h k (b.val+1) i.val = true ↔
      m.pick k (m.replay (stamp m.path (b.val+1) k i.val :: h)) = some b := by
    rw [passes, decide_eq_true_eq]
    exact (iff_of_eq (congrArg (· = b.val+1) current)).trans (tag_eq _ b)
  simp only [attempt,trial,hit,m.replay_step]

end Faithful

theorem loop_step (O : Sensor X) (q : Job X) (k : ℕ) (st : Status) :
    loop O q (k+1) st = loop O q k (advance O q st k) := by
  simp only [loop,List.range_succ,List.reverse_append,List.reverse_singleton,
    List.singleton_append,List.foldl_cons]

theorem loop_dead (O : Sensor X) (q : Job X) (k : ℕ) (h : History) :
    loop O q k (false,h) = (false,h) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [loop_step]; exact ih

namespace Faithful
variable {O : Sensor X} {x : X} {m : Model B R α β} (ok : Faithful O x m)
    {k : ℕ} {h : History}
include ok

theorem loop_value (legal : Valid m.path B R k h) :
    finish O x (loop O (m.job x) k (true,h)) = m.level k (m.replay h) := by
  induction k generalizing h with
  | zero => exact ok.verdict legal
  | succ k ih =>
    have len := legal.length
    have slot := ok.depth_value legal (k := k) (by omega)
    rw [loop_step, Model.level, resume]
    cases seen : m.pick k (m.replay h) with
    | none =>
      rw [seen] at slot
      have gone : advance O (m.job x) (true,h) k = (false,h) := by
        simp only [advance,slot,tag,Option.elim_none,↓reduceIte]
      rw [gone,loop_dead]
      rfl
    | some b =>
      rw [seen] at slot
      rw [Option.bind_some, retry, ok.first_value legal b]
      cases found : first O (m.job x) h k (b.val+1) with
      | none =>
        have gone : advance O (m.job x) (true,h) k = (false,h) := by
          simp only [advance,slot,tag,Option.elim_some,Nat.succ_ne_zero,↓reduceIte,found]
          rfl
        rw [gone,loop_dead]
        rfl
      | some i =>
        have hi : i < R := first_lt O found
        have go : advance O (m.job x) (true,h) k =
            (true,stamp m.path (b.val+1) k i :: h) := by
          simp only [advance,slot,tag,Option.elim_some,Nat.succ_ne_zero,↓reduceIte,found]
          rfl
        rw [go]
        exact ih (legal.push b ⟨i,hi⟩)

theorem evaluate_roll (b : Fin B) :
    evaluate O (m.job x) =
      (Boolean.roll m.g m.T R m.path m.u (pureScore (fun _ ↦ m.F))).2
        b m.initial ((fun i ↦ m.rows i.val), ()) := by
  rw [m.roll_value]
  exact ok.loop_value .empty

theorem select_roll :
    select O x B [] m.path =
      tag ((Boolean.roll m.g m.T R m.path m.u (pureScore (fun _ ↦ m.F))).1 m.initial) := by
  rw [m.roll_pick]
  exact ok.pick_value .empty

end Faithful

def origin (h : History) (a : ℕ) : Option Edit :=
  h.find? (fun e ↦ decide (e.1 ≤ a))

open Cslib Turing.MultiTapeTM ComputableInPolyTime

theorem origin_time {Y : Type} {enc : Y ↪ Word} {h : Y → History} {a : Y → ℕ}
    (hh : ComputableInPolyTime h enc encHistory)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun y ↦ origin (h y) (a y)) enc (encOption encEdit) := by
  have field := ComputableInPolyTime.snd encUnary encEdit
  have slot := ComputableInPolyTime.fst encUnary encEdit
  exact findWith (unary_le' field.fst' slot) ha hh

namespace Model
variable (m : Model B R α β)

def fetch (a : Fin B) (e : Edit) : β × Rule :=
  let (b,k,i,s) := e
  if ok : i < R ∧ s < 3 then
    (m.g (m.rows k ⟨i,ok.1⟩ a), if a.val = b then ⟨s,ok.2⟩ else 0)
  else m.initial a

theorem replay_lookup {k : ℕ} {h : History} (legal : Valid m.path B R k h) (a : Fin B) :
    m.replay h a = (origin h a.val).elim (m.initial a) (m.fetch a) := by
  induction legal with
  | empty => rfl
  | @push k h old b i ih =>
    rw [m.replay_step]
    change _ = ((stamp m.path (b.val+1) k i.val :: h).find?
      (fun e ↦ decide (e.1 ≤ a.val))).elim _ _
    rw [List.find?_cons]
    by_cases lt : a < b
    · rw [keep _ _ _ _ lt]
      simp only [stamp,Nat.add_sub_cancel,not_le_of_gt (Fin.lt_def.mp lt),decide_false]
      exact ih
    have atOrAfter : b.val ≤ a.val := Fin.le_def.mp (not_lt.mp lt)
    simp only [stamp,Nat.add_sub_cancel,atOrAfter,decide_true,Option.elim_some,fetch,
      ← mode_val, Fin.isLt,and_self,↓reduceDIte,start,lt,↓reduceIte,Function.comp_apply,
      Fin.val_inj]

end Model

def fromRun {Y : Type} (run : X × History → Y) (root : Y → ℕ)
    (edge : Y × ℕ × Bool → Bool × ℕ) (score : Y → Bool) : Sensor X where
  root p := root (run p)
  edge p := edge (run p.1,p.2)
  verdict p := score (run p)

theorem fromRun_time {Y : Type} {enc : X ↪ Word} {out : Y ↪ Word}
    {run : X × History → Y} {root : Y → ℕ}
    {edge : Y × ℕ × Bool → Bool × ℕ} {score : Y → Bool}
    (hrun : ComputableInPolyTime run (encProd enc encHistory) out)
    (hroot : ComputableInPolyTime root out encUnary)
    (hedge : ComputableInPolyTime edge (encProd out (encProd encUnary encBool))
      (encProd encBool encUnary))
    (hscore : ComputableInPolyTime score out encBool) :
    Timed enc (fromRun run root edge score) := by
  have v := ComputableInPolyTime.id'
    (encIn := encProd (encProd enc encHistory) (encProd encUnary encBool))
  exact ⟨hroot.comp hrun,hedge.comp ((hrun.comp v.fst').prod v.snd'),hscore.comp hrun⟩

theorem Timed.compose {Y : Type} {enc : X ↪ Word} {port : Y ↪ Word}
    {O : Sensor X} (timed : Timed enc O)
    {x : Y → X} {b r : Y → ℕ} {p : Y → D1Index.Path}
    (hx : ComputableInPolyTime x port enc) (hb : ComputableInPolyTime b port encUnary)
    (hr : ComputableInPolyTime r port encUnary)
    (hp : ComputableInPolyTime p port D1Index.pathEncoding) :
    ComputableInPolyTime (fun y ↦ Loop.evaluate O (x y,b y,r y,p y)) port encBool :=
  timed.evaluate.comp (hx.prod (hb.prod (hr.prod hp)))

section Controller
open Controller Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)
    {A : Type} {H n : ℕ} (L : Program B (P z).PK (P z).SK (Bits (bits z)) A)
    (G : Goal B A) (a : Address B R H) (w : Boolean.Layers B (Raw S z) R n)
    (d : Env B (MaterialAt P bits z))

def concrete : Model B R (Raw S z) (MaterialAt P bits z) where
  g := generate S z
  T := tree (primitive S z) L
  u := choose (primitive S z) L G
  F e := decide (Controller.win (primitive S z) L G e)
  path := a.path
  rows k := if hk : k < n then w ⟨k,hk⟩ else default
  initial := d

theorem controller_score {O : Sensor X} {x : X} (le : a.path.length ≤ n)
    (ok : Faithful O x (concrete S z L G a w d)) (b : Fin B) :
    evaluate O (x,B,R,a.path) = (Boolean.controller S z L G a le).2 b d w := by
  have same : (fun i : Fin a.path.length ↦ (concrete S z L G a w d).rows i.val) =
      Trials.firstRows le w := by
    funext i
    simp only [concrete, i.isLt.trans_le le, ↓reduceDIte]
    rfl
  have eq := ok.evaluate_roll b
  change _ = (Boolean.roll (generate S z) (tree (primitive S z) L) R a.path
    (choose (primitive S z) L G) (Boolean.root S z L G)).2 b d
      ((fun i : Fin a.path.length ↦ (concrete S z L G a w d).rows i.val), ()) at eq
  rw [same] at eq
  exact eq

theorem controller_pick {O : Sensor X} {x : X} (le : a.path.length ≤ n)
    (ok : Faithful O x (concrete S z L G a w d)) :
    select O x B [] a.path = tag ((Boolean.controller S z L G a le).1 d) :=
  ok.select_roll

end Controller

end BeeKEMVariants.Dynamic.Embedding.Loop
