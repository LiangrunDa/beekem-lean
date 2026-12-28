module

public import Proofs.BeeKEMVariants.D1.Simulation.SideBase

@[expose] public section

namespace BeeKEMVariants.Dynamic.Side

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open PPT PPT.Frontier PPT.Frontier.Fields
open scoped ENNReal

variable {P : ℕ → Suite} {bits m q r s : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {A : ℕ → Type}

def boot (f : Feed) (r : ℕ → ℕ) (D : Driver) (w : Word) : Word :=
  let z := Inspect.qTag w
  let u := left (right w)
  let d := f.start (z,u.drop (r z))
  pair d.1 (D.boot (clientInput z (u.take (r z)) [] (pair D1Port.ready d.2)))

def resume (f : Feed) (D : Driver) (x : Word × Word) : Word :=
  let a := right x.1
  let d := f.tick (left x.1,(D.move a).2.2,x.2)
  pair d.1 (D.resume (a,pair x.2 d.2))

def drive (f : Feed) (r : ℕ → ℕ) (D : Driver) : Driver :=
  ⟨boot f r D,fun w ↦ D.move (right w),resume f D⟩

variable {D : Driver} {f : Feed}

private theorem skip_time {X : Type} {enc : X ↪ Word} {u : X → Word} {a : X → ℕ}
    (hu : ComputableInPolyTime u enc encBits) (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x ↦ (u x).drop (a x)) enc encBits :=
  (bits_encList_polyTime encBool).2.comp
    ((dropUnary (encA := encBool) (encL := encList encBool)).comp
      (((bits_encList_polyTime encBool).1.comp hu).prod ha))

theorem drive_time (hf : f.Time) (hr : ComputableInPolyTime r encUnary encUnary)
    (ht : D.Time) : (drive f r D).Time := by
  refine ⟨?_,ht.move.comp (right_time id'),?_⟩
  · have x := ComputableInPolyTime.id' (encIn := encBits)
    have z := Inspect.qTag_time x
    have tape := left_time (right_time x)
    have n := hr.comp z
    have d := hf.start.comp (z.prod (skip_time tape n))
    have add := pair_time D1Port.ready_time d.snd'
    have initial := pair_time (TreeStack.unary_time z)
      (pair_time (take_time tape n) (pair_time (.const []) add))
    exact pair_time d.fst' (ht.boot.comp initial)
  have x := ComputableInPolyTime.id' (encIn := encProd encBits encBits)
  have a := right_time x.fst'
  have req := (ht.move.comp a).snd'.snd'
  have d := hf.tick.comp ((left_time x.fst').prod (req.prod x.snd'))
  exact pair_time d.fst' (ht.resume.comp (a.prod (pair_time x.snd' d.snd')))

variable {T : Type} {z : ℕ} (u : Bits (r z)) (v : Bits (s z))
    {V : Actor (Fin (m z+1)) (Raw P bits m z × Word) T} {e : T → Word} {b : ℕ → ℕ}

def memory (e : T → Word) (x : Memo T) := pair x.1.1 (e x.2)

theorem boot_eq (u : Bits (r z)) (v : Bits (s z)) (f : Feed)
    (ok : Acts D V requestCode (first S W z (List.ofFn u)) (showReply S W z) e (q z+1) b) :
    (drive f r D).boot (D1Port.bootWord z (List.ofFn u ++ List.ofFn v)) =
      memory e (client S W f z (List.ofFn v) V).init := by
  have take : (List.ofFn u ++ List.ofFn v).take (r z) = List.ofFn u := by
    simpa only [List.length_ofFn] using List.take_left (l₁ := List.ofFn u) (l₂ := List.ofFn v)
  have drop : (List.ofFn u ++ List.ofFn v).drop (r z) = List.ofFn v := by
    simpa only [List.length_ofFn] using List.drop_left (l₁ := List.ofFn u) (l₂ := List.ofFn v)
  simp only [drive,boot,D1Port.bootWord,Inspect.qTag,clientInput,left_pair,right_pair,
    TreeStack.size_unary,take,drop]
  exact congrArg (pair (f.start (z,List.ofFn v)).1)
    (ok.boot (.ready,(f.start (z,List.ofFn v)).2))

theorem reached {i : ℕ} {x : Memo T}
    (live : (D1Port.asActor (client S W f z (List.ofFn v) V)).Reached i x) :
    V.Reached i x.2 := by
  induction live with
  | start y => exact .start ((Stage.Reply.ready : Raw P bits m z),(f.start (z,List.ofFn v)).2)
  | after _ asked y ih =>
    exact .after ih asked (y,(f.tick (_,_,_)).2)

theorem move_eq (u : Bits (r z)) (v : Bits (s z))
    (ok : Acts D V requestCode (first S W z (List.ofFn u)) (showReply S W z) e (q z+1) b)
    {i : ℕ} {x : Memo T}
    (live : (D1Port.asActor (client S W f z (List.ofFn v) V)).Reached i x)
    (le : i ≤ q z+1) :
    (drive f r D).move (memory e x) = command requestCode (V.move x.2).value := by
  simp only [drive,memory,right_pair]
  exact ok.move i _ (reached v live) le

theorem resume_eq (u : Bits (r z)) (v : Bits (s z))
    (ok : Acts D V requestCode (first S W z (List.ofFn u)) (showReply S W z) e (q z+1) b)
    {i : ℕ} {x : Memo T} {req : Request (Fin (m z+1))}
    (live : (D1Port.asActor (client S W f z (List.ofFn v) V)).Reached i x)
    (le : i < q z+1) (ask : (V.move x.2).value = .inr req) (y : Raw P bits m z) :
    (drive f r D).resume (memory e x,D1Port.replyCode S W z y) =
      memory e ((client S W f z (List.ofFn v) V).react x y) := by
  have h := reached v live
  have move := ok.move i _ h le.le
  simp only [drive,resume,memory,left_pair,right_pair,move,client]
  exact congrArg (pair _) (ok.resume i _ h le req ask (y,_))

end BeeKEMVariants.Dynamic.Side
