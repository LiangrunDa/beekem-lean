module

public import Proofs.BeeKEM.PPT.Frontier.PolarFlags

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Polar

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private (count)
open TreeStack (size_pair size_unary)
open Inspect (qTag qTag_time)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {T : Phase.Private.Tagged P bits m q σ r}
    {I : Flags r}

namespace Client

abbrev Test := (Nat × Word) × Nat → Bool
abbrev Table := Nat × Word → Word

def drive (m q : Nat → Nat) (f : Test) (g : Table) (a : Driver) : Driver where
  boot x := pair (pair (left x) (left (right x))) (pair (encUnary 0) (a.boot x))
  move x := a.move (right (right x))
  resume x :=
    let header := left x.1
    let z := qTag header
    let input := (z,right header)
    let i := qTag (right x.1)
    let st := right (right x.1)
    let y := if f (input,i) then x.2 else
      Copies.Client.forward (m z) (q z) (g input) (a.move st).2.2 x.2
    pair header (pair (encUnary (i+1)) (a.resume (st,y)))

variable {f : Test} {g : Table} {a : Driver}

theorem drive_time (sz : Sizes S m q r)
    (hf : ComputableInPolyTime f (encProd (encProd encUnary encBits) encUnary) encBool)
    (hg : ComputableInPolyTime g (encProd encUnary encBits) encBits) (time : a.Time) :
    (drive m q f g a).Time := by
  have x := ComputableInPolyTime.id' (encIn := encBits)
  have header := pair_time (left_time x) (left_time (right_time x))
  refine ⟨pair_time header (pair_time (.const (encUnary 0)) time.boot),
    time.move.comp (right_time (right_time x)),?_⟩
  have st := ComputableInPolyTime.fst encBits encBits
  have y := ComputableInPolyTime.snd encBits encBits
  have head := left_time st
  have z := qTag_time head
  have input := z.prod (right_time head)
  have i := qTag_time (right_time st)
  have body := right_time (right_time st)
  have req := (time.move.comp body).snd'.snd'
  have send := Copies.Client.forward_time (sz.members.comp z) (sz.queries.comp z)
    (hg.comp input) req y
  have ans := (hf.comp (input.prod i)).ite y send
  exact pair_time head (pair_time (unaryWord_time (unary_add' i (.const 1)))
    (time.resume.comp (body.prod ans)))

def space (c d : Nat) (bound : Nat → Nat) (n : Nat) :=
  2*n + 1 + (2*(c*(n+1)^d + 1) + 1 + bound n)

theorem space_poly (c d : Nat) {bound : Nat → Nat} (pb : PolynomiallyBounded bound) :
    PolynomiallyBounded (space c d bound) := by
  unfold space
  fun_prop

variable {z n i : Nat} {t : Fin (count r z)} {ids : Wide.Slot (q z) → (P z).PK}
    {s : Nat × σ z} {req : Request (User (m z))}

theorem resumed (I : Flags r) (S : Setup P bits)
    (go : (((T z t).value ids).value.move s.2).value = .inr req)
    (y : Phase.Answer (User (m z)) (P z) (bits z)) :
    (((ghost S I T z t).value ids).value.resume s y).value =
      (s.1+1,(((T z t).value ids).value.resume s.2
        (if s.1 ∈ I z t then y else Copies.reply (Census.blank S m q r z t) req y)).value) := by
  simp only [ghost,go]
  rfl

theorem reached (live : ((ghost S I T z t).value ids).value.Reached i s) :
    ((T z t).value ids).value.Reached i s.2 := by
  induction live with
  | start y => exact .start y
  | @after i st req _ go y ih =>
    change (((T z t).value ids).value.move st.2).value = .inr req at go
    rw [resumed I S go]
    exact .after ih go _

theorem limited (live : Limited ((ghost S I T z t).value ids).value
      ((channel S W m).initial z (toss t) (publicCode W z ids)) (responseCode S W z) n i s) :
    (pair (encUnary z) (toss t)).length ≤ n ∧ s.1 = i ∧
      Limited ((T z t).value ids).value
      ((channel S W m).initial z (toss t) (publicCode W z ids)) (responseCode S W z) n i s.2 := by
  induction live with
  | boot y short =>
    refine ⟨?_,rfl,.boot y short⟩
    simp only [Channel.initial,clientInput,size_pair] at short ⊢
    omega
  | @after i st req _ go y short ih =>
    change (((T z t).value ids).value.move st.2).value = .inr req at go
    rw [resumed I S go]
    refine ⟨ih.1,congrArg Nat.succ ih.2.1,.after ih.2.2 go _ ?_⟩
    split
    · exact short
    rw [Copies.Client.reply_length]
    exact short

theorem acts {e : σ z → Word} {bound : Nat → Nat} {c d : Nat}
    (cap : ∀ z, q z ≤ c*(z+1)^d)
    (flag : ∀ i, f ((z,toss t),i) = true ↔ i ∈ I z t)
    (table : g (z,toss t) = Copies.encode S z (Census.blank S m q r z t))
    (ok : Acts a ((T z t).value ids).value requestCode
      ((channel S W m).initial z (toss t) (publicCode W z ids)) (responseCode S W z) e (q z+1) bound) :
    Acts (drive m q f g a) ((ghost S I T z t).value ids).value requestCode
      ((channel S W m).initial z (toss t) (publicCode W z ids)) (responseCode S W z)
      (fun s ↦ pair (pair (encUnary z) (toss t)) (pair (encUnary s.1) (e s.2)))
      (q z+1) (space c d bound) where
  boot y := by
    simp only [drive,ok.boot]
    simp only [Channel.initial,clientInput,left_pair,right_pair]
    rfl
  move i s live le := by
    simp only [drive,right_pair]
    exact ok.move i s.2 (reached live) le
  resume i s live lt req go y := by
    have reach := reached live
    change (((T z t).value ids).value.move s.2).value = .inr req at go
    rw [resumed I S go]
    have asked := ok.move i s.2 reach lt.le
    have next := ok.resume i s.2 reach lt req go
    simp only [drive,left_pair,right_pair,qTag,size_unary,asked,go,command,flag,table,
      Copies.Client.forward_value]
    split <;> rw [next]
  size n i s live le := by
    obtain ⟨header,step,old⟩ := limited live
    have zle : z ≤ n := by
      rw [size_pair,size_unary] at header
      omega
    have count : q z ≤ c*(n+1)^d := (cap z).trans (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_left (Nat.succ_le_succ zle) d))
    have state := ok.size n i s.2 old le
    rw [size_pair,size_pair (encUnary s.1),size_unary,space]
    omega

end Client

theorem ghost_client {I : Flags r} (p : Inputs S W m q r)
    (client : FlexClient (channel S W m) W T) (ok : Fast r I) :
    FlexClient (channel S W m) W (ghost S I T) := by
  obtain ⟨f,hf,flag⟩ := ok
  obtain ⟨g,hg,table⟩ := Census.fast_blank p
  obtain ⟨a,b,time,poly,run⟩ := client
  obtain ⟨c,d,cap⟩ := p.size.queries.polyBounded_length.exists_le
  simp only [size_unary] at cap
  refine ⟨Client.drive m q f g a,Client.space c d b,Client.drive_time p.size hf hg time,
    Client.space_poly c d poly,?_⟩
  intro z t ids
  obtain ⟨e,acts⟩ := run z t ids
  exact ⟨_,Client.acts (ids := ids) (T := T) (W := W) cap (flag z t) (table z t) acts⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Polar
