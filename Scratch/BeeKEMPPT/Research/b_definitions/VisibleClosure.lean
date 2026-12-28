import Proofs.BeeKEM.PPT.Frontier.MachineFinal

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.VisibleClosure

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Phase.Private Phase.Private.Window
open TreeStack (size_pair size_unary unary_time)
open MeasureTheory
open scoped ENNReal

abbrev Record := Word × Word × Bool
abbrev Test := Record → Bool
def Fast (f : Test) : Prop :=
  ComputableInPolyTime f (encProd encBits (encProd encBits encBool)) encBool

def push (u v l : Word) := pair (pair u v) l

theorem push_length (u v l : Word) :
    (push u v l).length = 4*u.length + 2*v.length + 3 + l.length := by
  simp only [push, size_pair]
  omega

def history : List (Word × Word) → Word
  | [] => []
  | (u,v)::xs => push u v (history xs)

theorem history_eq (xs : List (Word × Word)) :
    history xs = encList (encProd encBits encBits) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨u,v⟩
    rw [history,ih]
    rfl

theorem history_injective : Function.Injective history := by
  intro xs ys eq
  rw [history_eq,history_eq] at eq
  exact (encList (encProd encBits encBits)).injective eq

def rows : Decoder (encList (encProd encBits encBits)) := Decoder.list
  { decode := fun w ↦ (left w,right w)
    decode_enc := by
      rintro ⟨x,y⟩
      exact Prod.ext (left_pair x y) (right_pair x y)
    computable := ((left_time id').prod (right_time id')).exists_degree }

abbrev ListTest := Word × List (Word × Word) × Bool → Bool

def lift (f : ListTest) : Test := fun x ↦ f (x.1,rows.decode x.2.1,x.2.2)

theorem lift_value (f : ListTest) (u : Word) (l : List (Word × Word)) (b : Bool) :
    lift f (u,history l,b) = f (u,l,b) := by
  simp only [lift,history_eq,rows.decode_enc]

theorem lift_fast {f : ListTest} (hf : ComputableInPolyTime f (encProd encBits
    (encProd (encList (encProd encBits encBits)) encBool)) encBool) : Fast (lift f) := by
  have x := ComputableInPolyTime.id' (encIn := encProd encBits (encProd encBits encBool))
  exact hf.comp (x.fst'.prod ((rows.computableInPolyTime.comp x.snd'.fst').prod x.snd'.snd'))

section Trace

variable {U R X Ω : Type} (req : Request U → Word) (reply : R → Word)
    (f : Test) (B : Word)

def testTree (l : Word) : Strategy U R → Strategy U R
  | .stop b => .stop (f (B,l,b))
  | .ask r next => .ask r (fun y ↦ testTree (push (req r) (reply y) l) (next y))

variable (G : Game U Ω X R) (k : Nat) (ω : Ω) (w : Nat → Bool)

def trace (l : List (Word × Word)) (j : Nat) (st : X) :
    Strategy U R → Record
  | .stop b => (B,history l,b)
  | .ask r next =>
    let a := G.call k ω st r (if r.cost = 0 then none else some (w j))
    trace ((req r,reply a.reply)::l) (j+r.cost) a.state (next a.reply)

theorem trace_guess (l : List (Word × Word)) (j : Nat) (st : X) (s : Strategy U R) :
    (trace req reply B G k ω w l j st s).2.2 = (G.execute k ω w j st s).guess := by
  induction s generalizing l j st with
  | stop => rfl
  | ask r next ih => simp only [trace,Game.execute,ih,Transcript.record]

theorem exact_trace (l : List (Word × Word)) (j : Nat) (st : X) (s : Strategy U R) :
    G.execute k ω w j st (testTree req reply f B (history l) s) =
      { G.execute k ω w j st s with
        guess := f (trace req reply B G k ω w l j st s) } := by
  induction s generalizing l j st with
  | stop => rfl
  | ask r next ih =>
    simp only [testTree,Game.execute,trace]
    rw [← history.eq_2, ih]
    rfl

variable (start : R → Word) (A : Game.Player U R)

def observe : Record :=
  let y := G.init k ω
  trace req reply (start y.2) G k ω w [] 0 y.1 (A y.2)

theorem observe_guess :
    (observe req reply G k ω w start A).2.2 = (G.run A k w ω).guess :=
  trace_guess req reply _ G k ω w [] _ _ _

def tested : Game.Player U R :=
  fun y ↦ testTree req reply f (start y) [] (A y)

theorem exact_run :
    G.run (tested req reply f start A) k w ω =
      { G.run A k w ω with guess := f (observe req reply G k ω w start A) } :=
  exact_trace req reply f _ G k ω w [] _ _ _

end Trace

section Wrapper

variable {U R σ : Type} (V : Actor U R σ) (req : Request U → Word)
    (start reply : R → Word) (f : Test) (d : Nat)

structure State (σ : Type) where
  fuel : Nat
  inner : σ
  first : Word
  log : Word

def action (s : State σ) : Bool ⊕ Request U → Bool ⊕ Request U
  | .inl b => .inl (f (s.first,s.log,b))
  | .inr r => if s.fuel = 0 then .inl (f (s.first,s.log,false)) else .inr r

def wrap : Actor U R (State σ) where
  boot y := ⟨⟨d,(V.boot y).value,start y,[]⟩,1⟩
  move s := ⟨action f s (V.move s.inner).value,1⟩
  resume s y := ⟨⟨s.fuel-1,(V.resume s.inner y).value,s.first,
    push (command req (V.move s.inner).value).2.2 (reply y) s.log⟩,1⟩

theorem compile (n : Nat) (s : σ) (B l : Word) :
    (wrap V req start reply f d).compile n ⟨n,s,B,l⟩ =
      testTree req reply f B l (V.compile n s) := by
  induction n generalizing s l with
  | zero =>
    rw [Actor.compile,Actor.compile]
    simp only [wrap]
    cases (V.move s).value <;> rfl
  | succ n ih =>
    rw [Actor.compile,Actor.compile]
    simp only [wrap] at ih ⊢
    cases eq : (V.move s).value with
    | inl b => rfl
    | inr r =>
      simp only [action,Nat.succ_ne_zero,↓reduceIte,testTree,command,Nat.add_sub_cancel]
      exact congrArg (Strategy.ask r) (funext fun y ↦ ih _ _)

theorem player :
    (wrap V req start reply f d).player d = tested req reply f start (V.player d) :=
  funext fun y ↦ compile V req start reply f d d (V.boot y).value (start y) []

theorem request {s : State σ} {r : Request U}
    (ask : ((wrap V req start reply f d).move s).value = .inr r) :
    (V.move s.inner).value = .inr r := by
  simp only [wrap] at ask
  cases h : (V.move s.inner).value with
  | inl b => simp [h,action] at ask
  | inr u =>
    simp only [h,action] at ask
    split at ask
    · contradiction
    exact ask

theorem reached {i : Nat} {s : State σ}
    (go : (wrap V req start reply f d).Reached i s) : V.Reached i s.inner := by
  induction go with
  | start y => exact .start y
  | after _ ask y ih => exact .after ih (request _ _ _ _ _ _ ask) y

end Wrapper

section Drive

variable {q : Nat → Nat} {a : Driver} {f : Test}

def driver (q : Nat → Nat) (a : Driver) (f : Test) : Driver where
  boot x := pair (encUnary (q (Inspect.qTag x)+1)) (pair (a.boot x) (pair x []))
  move x :=
    let act := a.move (left (right x))
    let first := left (right (right x))
    let l := right (right (right x))
    if act.1 then (true,f (first,l,act.2.1),[])
    else if (left x).length = 0 then (true,f (first,l,false),[])
    else act
  resume x :=
    let orig := left (right x.1)
    let first := left (right (right x.1))
    let l := right (right (right x.1))
    pair (encUnary ((left x.1).length-1)) (pair (a.resume (orig,x.2))
      (pair first (push (a.move orig).2.2 x.2 l)))

theorem time (hq : ComputableInPolyTime q encUnary encUnary)
    (ht : a.Time) (hf : Fast f) : (driver q a f).Time where
  boot := pair_time (unary_time (unary_add' (hq.comp (Inspect.qTag_time id')) (.const 1)))
    (pair_time ht.boot (pair_time id' (.const [])))
  move := by
    have st := ComputableInPolyTime.id' (encIn := encBits)
    have ex := (length_bits.comp (left_time st)).decide_eq' (.const 0)
    have act := ht.move.comp (left_time (right_time st))
    have b := left_time (right_time (right_time st))
    have l := right_time (right_time (right_time st))
    unfold Fast at hf
    have done := hf.comp (b.prod (l.prod act.snd'.fst'))
    have cut := hf.comp (b.prod (l.prod (.const false)))
    have bit : ComputableInPolyTime (fun _ ↦ true) encBits encBool := .const _
    exact act.fst'.ite (bit.prod (done.prod (.const [])))
      (ex.ite_decide (bit.prod (cut.prod (.const []))) act)
  resume := by
    have st := ComputableInPolyTime.fst encBits encBits
    have y := ComputableInPolyTime.snd encBits encBits
    have orig := left_time (right_time st)
    have b := left_time (right_time (right_time st))
    have l := right_time (right_time (right_time st))
    have rem := unary_sub' (length_bits.comp (left_time st)) (.const 1)
    exact pair_time (unary_time rem) (pair_time (ht.resume.comp (orig.prod y))
      (pair_time b (pair_time (pair_time (ht.move.comp orig).snd'.snd' y) l)))

theorem output_bound (ht : a.Time) :
    ∃ c d : Nat, ∀ x, (a.move x).2.2.length ≤ c * (x.length+1)^d := by
  obtain ⟨t,_,ht,_,h⟩ := ht.move.snd'.snd'.exists_bounds
  obtain ⟨c,d,le⟩ := polynomiallyBounded_iff_le.mp ht
  refine ⟨c,d,fun x ↦ ?_⟩
  exact (h.length_le x).trans (le _)

def room (c d : Nat) (n : Nat) := c * (n+1)^d + 1

def row (bound : Nat → Nat) (C D : Nat) (n : Nat) :=
  4*(C * (bound n+1)^D) + 2*n + 3

def space (bound : Nat → Nat) (c d C D n : Nat) :=
  2*room c d n + 1 + (2*bound n + 1 + (2*n + 1 + room c d n * row bound C D n))

theorem poly {bound : Nat → Nat} (hb : PolynomiallyBounded bound) (c d C D : Nat) :
    PolynomiallyBounded (space bound c d C D) := by
  unfold space row room
  fun_prop

variable {U R σ : Type} {V : Actor U R σ} {req : Request U → Word}
    {reply : R → Word} {e : σ → Word} {bound : Nat → Nat} {z i n c d C D : Nat}
    {tape tags : Word} {s : State σ}

def bootInput (z : Nat) (tape tags : Word) (reply : R → Word) (y : R) :=
  clientInput z tape tags (reply y)

def code (e : σ → Word) (s : State σ) :=
  pair (encUnary s.fuel) (pair (e s.inner) (pair s.first s.log))

theorem limited (out : ∀ x, (a.move x).2.2.length ≤ C * (x.length+1)^D)
    (ok : Acts a V req (bootInput z tape tags reply) reply e (q z+1) bound)
    (go : Limited (wrap V req (bootInput z tape tags reply) reply f (q z+1))
      (bootInput z tape tags reply) reply n i s) (hi : i ≤ q z+1) :
    Limited V (bootInput z tape tags reply) reply n i s.inner ∧
    z ≤ n ∧ s.fuel ≤ q z+1 ∧ s.first.length ≤ n ∧ s.log.length ≤ i * row bound C D n := by
  induction go with
  | boot y short =>
    exact ⟨.boot y short, (Machine.start_le _ _ _).trans short, le_rfl, short, Nat.zero_le _⟩
  | @after j s r prev ask y short ih =>
    have hj : j ≤ q z+1 := by omega
    obtain ⟨orig,zn,fuel,first,log⟩ := ih hj
    have asked := request _ _ _ _ _ _ ask
    have move := ok.move j _ orig.reached hj
    have sz := ok.size n j _ orig hj
    have le := (out (e s.inner)).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_left (Nat.succ_le_succ sz) D))
    rw [move,Nat.succ_eq_add_one] at le
    refine ⟨.after orig asked y short, zn, (Nat.sub_le _ _).trans fuel, first, ?_⟩
    simp only [wrap,push_length,Nat.succ_mul]
    unfold row at log ⊢
    omega

theorem acts (le : ∀ j, q j ≤ c * (j+1)^d)
    (out : ∀ x, (a.move x).2.2.length ≤ C * (x.length+1)^D)
    (ok : Acts a V req (bootInput z tape tags reply) reply e (q z+1) bound) :
    Acts (driver q a f) (wrap V req (bootInput z tape tags reply) reply f (q z+1))
      req (bootInput z tape tags reply) reply (code e) (q z+1) (space bound c d C D) where
  boot y := by
    simp only [code,driver,wrap,ok.boot]
    simp only [Inspect.qTag,bootInput,clientInput,left_pair,size_unary]
  move i s go hi := by
    simp only [code,driver,left_pair,right_pair,size_unary,
      ok.move i s.inner (reached _ _ _ _ _ _ go) hi,wrap]
    cases (V.move s.inner).value with
    | inl b => rfl
    | inr r =>
      by_cases h : s.fuel = 0 <;> simp [action,command,h]
  resume i s go hi r ask y := by
    have v := reached _ _ _ _ _ _ go
    simp only [code,driver,left_pair,right_pair,size_unary,wrap,
      ok.resume i _ v hi r (request _ _ _ _ _ _ ask) y,ok.move i _ v hi.le]
  size n i s go hi := by
    obtain ⟨orig,zn,fuel,first,log⟩ := limited out ok go hi
    have sz := ok.size n i _ orig hi
    have qn : q z+1 ≤ room c d n := Nat.succ_le_succ
      ((le z).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ zn) d)))
    have ln := log.trans (Nat.mul_le_mul_right _ (hi.trans qn))
    simp only [code,size_pair,size_unary,space]
    omega

end Drive

variable {P : Nat → Suite} {bits m q r h : Nat → Nat} {S : Setup P bits}
    {W : Wire P} {f : Test}

def Represents (a b : Machine.Program) (m q : Nat → Nat) (f : Test) : Prop :=
  ∀ {R : Type} (z : Nat) (t g : Word) (reply : R → Word),
    let start := bootInput z t g reply
    (Machine.policy b (m z) start reply).player (q z+1) =
      tested requestCode reply f start ((Machine.policy a (m z) start reply).player (q z+1))

theorem program (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary) (a : Machine.Program) (hf : Fast f) :
    ∃ b : Machine.Program, Represents a b m q f := by
  obtain ⟨c,d,le⟩ := polynomiallyBounded_iff_le.mp hq.polynomiallyBounded
  have ht := Machine.drive_time a hm
  obtain ⟨C,D,out⟩ := output_bound ht
  obtain ⟨c',d',cap⟩ := polynomiallyBounded_iff_le.mp (poly (Machine.space_poly a) c d C D)
  let b : Machine.Program := ⟨driver q (Machine.drive a m) f,time hq ht hf,c',d'⟩
  refine ⟨b,?_⟩
  intro R z t g reply
  have ok := acts (f := f) (z := z) (tape := t) (tags := g) le out
    (Machine.acts a m z t g reply (q z+1))
  exact (Machine.represents (a := b) ok cap).trans (player _ _ _ _ _ _)

open IdealSecret (Bits)
open Lottery.AddressSampler (rank encode encode_value)

variable {σ : Nat → Type} {D : Phase.Private.Original P bits m σ r}
    {T : Phase.Private.Tagged P bits m q σ r} {a b : Machine.Program}

def tape {n : Nat} (u : Bits n) : Word := List.ofFn ((rank n).symm (encode u).value)

theorem tape_eq {n : Nat} (u : Bits n) : tape u = List.ofFn u := by
  rw [tape,encode_value,Equiv.symm_apply_apply]

section Views

variable (S : Setup P bits) (W : Wire P) (hh : ∀ z, 0 < h z)

def rawView (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat)
    (z k : Nat) (w : Nat → Bool) (x : Phase.Private.Sample P bits m q h r z) : Record :=
  let ch := channel S W m
  observe (ch.request z) (ch.response z) (protocol S hh m q z).controller.source.game
    k x.2 w (ch.initial z (tape x.1) [])
    ((Phase.Private.read D z x.1).value.player (q z+1))

def flexView (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (w : Nat → Bool) (x : Phase.Private.Sample P bits m q h r z) : Record :=
  let ch := channel S W m
  let ids := Derived.tags x.2.1
  observe (ch.request z) (ch.response z)
    ((protocol S hh m q z).derived (Derived.transform (S.enc z) (S.decode z))).game
    k x.2 w (ch.initial z (tape x.1) (publicCode W z ids))
    (Actor.select (Phase.Private.read T z x.1).value ids)

theorem raw_run (same : ∀ i z,
    rawPlayer q (Machine.raw a (channel S W m) r) i z = rawPlayer q D i z)
    (hb : Represents a b m q f) (z k : Nat) (w : Nat → Bool)
    (x : Phase.Private.Sample P bits m q h r z) :
    let G := rawGame S hh m q r z
    G.run (rawActor (Machine.raw b (channel S W m) r) q z) k w x =
      { G.run (rawActor D q z) k w x with guess := f (rawView S W hh D q z k w x) } := by
  let ch := channel S W m
  have orig : (Phase.Private.read (Machine.raw a ch r) z x.1).value.player (q z+1) =
      (Phase.Private.read D z x.1).value.player (q z+1) := by
    rw [read_value,read_value]
    exact same ((rank _) x.1).val z
  have updated : (Phase.Private.read (Machine.raw b ch r) z x.1).value.player (q z+1) =
      tested (ch.request z) (ch.response z) f (ch.initial z (tape x.1) [])
        ((Phase.Private.read D z x.1).value.player (q z+1)) := by
    rw [← orig]
    exact hb z (tape x.1) [] (ch.response z)
  simp only [rawGame,rawActor,Phase.Private.run,rawView]
  rw [updated,exact_run]

theorem flex_run (same : ∀ i z,
    flexPlayer (Machine.tagged a (channel S W m) W q r) i z = flexPlayer T i z)
    (hb : Represents a b m q f) (z k : Nat) (w : Nat → Bool)
    (x : Phase.Private.Sample P bits m q h r z) :
    let G := flexGame S hh m q r z
    G.run (flexActor (Machine.tagged b (channel S W m) W q r) z) k w x =
      { G.run (flexActor T z) k w x with guess := f (flexView S W hh T z k w x) } := by
  let ch := channel S W m
  let ids := Derived.tags x.2.1
  have orig : Actor.select (Phase.Private.read (Machine.tagged a ch W q r) z x.1).value =
      Actor.select (Phase.Private.read T z x.1).value := by
    rw [read_value,read_value]
    exact same ((rank _) x.1).val z
  have updated : Actor.select (Phase.Private.read (Machine.tagged b ch W q r) z x.1).value ids =
      tested (ch.request z) (ch.response z) f (ch.initial z (tape x.1) (publicCode W z ids))
        (Actor.select (Phase.Private.read T z x.1).value ids) := by
    rw [← orig]
    exact hb z (tape x.1) (publicCode W z ids) (ch.response z)
  simp only [flexGame,flexActor,Phase.Private.run,SingleChallenge.Source.compiled_run,flexView]
  rw [updated,exact_run]

end Views

section Probability

variable {U Ω X R : Type} [MeasurableSpace Ω] (G : Game U Ω X R) (μ : Measure Ω)
    (A : Game.Player U R) (k : Nat) (view : (Nat → Bool) → Ω → Record) (f : Test)

noncomputable def joint (b : Bool) : ℝ :=
  μ.real {x | let t := G.run A k (fun _ ↦ b) x
              BeePred t.dag k t.log ∧ f (view (fun _ ↦ b) x) = true}

noncomputable def gap : ℝ≥0∞ :=
  ENNReal.ofReal |joint G μ A k view f true - joint G μ A k view f false|

omit [MeasurableSpace Ω] in
theorem joint_event {B : Game.Player U R}
    (run : ∀ w x, G.run B k w x = { G.run A k w x with guess := f (view w x) })
    (b : Bool) :
    {x | let t := G.run A k (fun _ ↦ b) x
         BeePred t.dag k t.log ∧ f (view (fun _ ↦ b) x) = true} =
      {x | Game.Accept k true (G.run B k (fun _ ↦ b) x)} := by
  simp only [run,Game.Accept]

theorem gap_eq {B : Game.Player U R}
    (run : ∀ w x, G.run B k w x = { G.run A k w x with guess := f (view w x) }) :
    gap G μ A k view f = ENNReal.ofReal (G.ki μ B k) := by
  simp only [gap,joint,Game.ki,Game.outputProb,joint_event _ _ _ _ _ run]

end Probability

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (p : Inputs S W m q r) (hh : ∀ z, 0 < h z)

include p

theorem raw_small
    (all : ∀ b : Machine.Program, UniformSmall (rawKI S hh (Machine.raw b (channel S W m) r) q))
    (cl : RawClient (channel S W m) q D) (hf : Fast f) :
    UniformSmall (fun z k ↦ gap (rawGame S hh m q r z) (distribution S m q h r z)
      (rawActor D q z) k (rawView S W hh D q z k) f) := by
  obtain ⟨a,same⟩ := Machine.represents_raw (fun _ ↦ rfl) cl
  obtain ⟨b,hb⟩ := program p.size.members p.size.queries a hf
  apply (all b).mono
  intro z k _
  exact (gap_eq _ _ _ _ _ _ (B := rawActor (Machine.raw b (channel S W m) r) q z)
    (raw_run S W hh same hb z k)).le

theorem flex_small
    (all : ∀ b : Machine.Program, UniformSmall (flexKI S hh (Machine.tagged b (channel S W m) W q r)))
    (cl : FlexClient (channel S W m) W T) (hf : Fast f) :
    UniformSmall (fun z k ↦ gap (flexGame S hh m q r z) (distribution S m q h r z)
      (flexActor T z) k (flexView S W hh T z k) f) := by
  obtain ⟨a,same⟩ := Machine.represents_flex (fun _ ↦ rfl) cl
  obtain ⟨b,hb⟩ := program p.size.members p.size.queries a hf
  apply (all b).mono
  intro z k _
  exact (gap_eq _ _ _ _ _ _ (B := flexActor (Machine.tagged b (channel S W m) W q r) z)
    (flex_run S W hh same hb z k)).le

theorem raw_program
    (all : ∀ b : Machine.Program, RawSecure hh S (Machine.raw b (channel S W m) r) q)
    (a : Machine.Program) (hf : Fast f) :
    let A := Machine.raw a (channel S W m) r
    UniformSmall (fun z k ↦ gap (rawGame S hh m q r z) (distribution S m q h r z)
      (rawActor A q z) k (rawView S W hh A q z k) f) :=
  raw_small p hh (fun b ↦ (all b).1)
    (Machine.raw_client p.size.members (fun _ ↦ rfl) a q r) hf

theorem flex_program
    (all : ∀ b : Machine.Program, FlexSecure hh S (Machine.tagged b (channel S W m) W q r))
    (a : Machine.Program) (hf : Fast f) :
    let A := Machine.tagged a (channel S W m) W q r
    UniformSmall (fun z k ↦ gap (flexGame S hh m q r z) (distribution S m q h r z)
      (flexActor A z) k (flexView S W hh A z k) f) :=
  flex_small p hh (fun b ↦ (all b).1)
    (Machine.tagged_client p.size.members (fun _ ↦ rfl) a W q r) hf

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.VisibleClosure
