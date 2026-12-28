module

public import Proofs.BeeKEM.PPT.Frontier.HostLog
public import Proofs.BeeKEM.PPT.Frontier.TreeBuilder

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

namespace Host

variable (p : Inputs S W m q r) (b : Boxes p) (flex : Bool)

def boot (x : ReplayInput) : Word × Word :=
  let z := param x
  let empty := pair absent (emptyTable (m z) (q z))
  let y := labelWord 0 (initPool (m z) (cache p b flex x))
  let start := clientInput z (coins x) (tags q flex x) y
  (hostWord empty 0 [] false, readyInput (q z + 1) (window x) start)

def execute (x : ReplayInput) (host req : Word) : Word :=
  let z := param x
  let fill := message S z (S.fill z)
  turn treeBuilder (m z) (q z) (Varying.height q z) (cut (q z) (world x)) (window x)
    x.2 (cache p b flex x) fill (keys m q x) fill (samples x) (grid p flex x) (left host) req

def system : Service ReplayInput Word where
  count x := q (param x) + 1
  start := boot p b flex
  call x := advance x.1.2 x.2 (execute p b flex x.1.1 x.1.2 x.2)
  emit x := finish (q (param x.1.1)) x.1.2 x.2

theorem boot_time : ComputableInPolyTime (boot p b flex) replayEncoding (encProd encBits encBits) := by
  have members := p.size.members.comp param_time
  have queries := p.size.queries.comp param_time
  have empty := pair_time (.const absent) (emptyTable_time members queries)
  have y := labelWord_time (.const 0) (initPool_time members (cache_time p b flex))
  have start := pair_time (unaryWord_time param_time)
    (pair_time coins_time (pair_time (tags_time p flex) y))
  have first := hostWord_time empty (.const 0) (.const []) (.const false)
  exact first.prod (pair_time (unaryWord_time (unary_add' queries (.const 1)))
    (pair_time (unaryWord_time window_time) start))

theorem execute_time {x : A → ReplayInput} {host req : A → Word}
    (hx : ComputableInPolyTime x enc replayEncoding)
    (hh : ComputableInPolyTime host enc encBits) (hr : ComputableInPolyTime req enc encBits) :
    ComputableInPolyTime (fun a ↦ execute p b flex (x a) (host a) (req a)) enc encBits := by
  have z := param_time.comp hx
  have members := p.size.members.comp z
  have queries := p.size.queries.comp z
  have limit := (world_time.comp hx).ite (.const 0) (unary_add' queries (.const 1))
  have fill := (pad_time p.size p.good).comp z
  exact turn_time treeBuilder members queries (p.size.height.comp z) limit (window_time.comp hx)
    (mask_time.comp hx) ((cache_time p b flex).comp hx) fill ((keys_time p).comp hx) fill
    (samples_time.comp hx) ((grid_time p flex).comp hx) (left_time hh) hr

theorem system_time : (system p b flex).Time replayEncoding encBits := by
  have queries := p.size.queries.comp param_time
  refine ⟨unary_add' queries (.const 1), boot_time p b flex, ?_, ?_⟩
  · have head := ComputableInPolyTime.fst (encProd replayEncoding encBits) encBits
    have req := ComputableInPolyTime.snd (encProd replayEncoding encBits) encBits
    exact advance_time head.snd' req (execute_time p b flex head.fst' head.snd' req)
  · have head := ComputableInPolyTime.fst (encProd replayEncoding encBits) encBool
    have guess := ComputableInPolyTime.snd (encProd replayEncoding encBits) encBool
    exact finish_time (queries.comp head.fst') head.snd' guess

end Host

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
