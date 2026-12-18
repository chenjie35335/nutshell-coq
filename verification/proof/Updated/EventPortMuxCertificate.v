From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutUpdated Require Import EventPortMuxLogic.
Module EventPortMuxCertificate.
Import EventPortMuxLogic.EventPortMuxLogic.
Definition row:=(id*seq id)%type.
Definition agrees s (p:row):=read s p.1=has (read s) p.2.
Fixpoint cut (gs:seq gate) (c:id) (b:bool) (i:id) :=
 match gs with
 | [::]=>i
 | g::tl=>if (g.1.1==i)&&(g.1.2==c) then if b then g.2.1 else g.2.2 else cut tl c b i
 end.
Definition link gs c b i := cut gs 0%num true (cut gs c b i).
Definition shrink gs c b (p:row):row := (link gs c b p.1,map (link gs c b) p.2).
Definition ok (known:seq row) (p:row):=
 (p \in known) || (((p.1==1%num)&&(1%num \in p.2)) || ((p.1==0%num)&& all (fun i=>i==0%num) p.2)).
Fixpoint verified gs known (steps:seq (id*row)) :=
 match steps with
 | [::]=>true
 | (c,p)::tl=>ok known (shrink gs c true p) && (ok known (shrink gs c false p) && verified gs (p::known) tl)
 end.
Section Correct.
Variable s:Store.t.
Variable gs:seq gate.
Hypothesis H:forall g,List.In g gs -> holds s g.
Lemma cut_sound c b i : test s c=b -> read s (cut gs c b i)=read s i.
Proof.
 move=> E. elim:gs H=>[|g tl IH] //= A.
 case T:((g.1.1==i)&&(g.1.2==c));last by apply IH=> t M;apply A;right.
 have R:=A g (or_introl Logic.eq_refl). unfold holds in R.
 have /andP[/eqP U /eqP V]:=T. rewrite U V E in R. by destruct b.
Qed.
Lemma linked c b i : test s c=b -> read s (link gs c b i)=read s i.
Proof. move=> E. by rewrite /link (cut_sound 0%num true _ Logic.eq_refl) (cut_sound c b _ E). Qed.
Lemma shrink_sound c b p : test s c=b -> agrees s (shrink gs c b p) -> agrees s p.
Proof.
 move=> E. have R:forall l,has (read s) (map (link gs c b) l)=has (read s) l.
 { by elim=>[|a t IH] //=;rewrite (linked c b _ E) IH. }
 by rewrite /agrees /shrink /= (linked c b _ E) R.
Qed.
Definition consistent (known:seq row):=forall p,List.In p known -> agrees s p.
Lemma ok_sound known p : consistent known -> ok known p -> agrees s p.
Proof.
 move=> A /orP[Member|/orP[/andP[/eqP One Has]|/andP[/eqP Zero All]]].
 - exact (A _ (in_seq _ _ _ Member)).
 - unfold agrees. rewrite One. symmetry. apply/hasP. by exists 1%num.
 - unfold agrees. rewrite Zero. symmetry. apply negbTE. apply/negP. move/hasP=> [i M X].
   have /eqP E:=(allP All i M). by rewrite E in X.
Qed.
Lemma checked steps known : consistent known -> verified gs known steps ->
 consistent (map snd steps).
Proof.
 elim:steps known=>[|[c p] tl IH] known A;first by move=> _ q [].
 move/andP=> [Yes /andP[No Tail]].
 have Eq:agrees s p.
 { case D:(test s c);[exact (shrink_sound _ _ _ D (ok_sound _ _ A Yes))|exact (shrink_sound _ _ _ D (ok_sound _ _ A No))]. }
 move=> q [<-|M];first exact Eq. refine (IH _ _ Tail q M).
 by move=> t [<-|B];[exact Eq|exact (A _ B)].
Qed.
Lemma conclusion steps p : verified gs [::] steps ->
 shrink gs 0%num true p \in map snd steps -> agrees s p.
Proof.
 move=> V M. apply: (shrink_sound 0%num true _ Logic.eq_refl).
 exact (checked steps [::] ltac:(by move=> i []) V _ (in_seq _ _ _ M)).
Qed.
End Correct.
End EventPortMuxCertificate.
