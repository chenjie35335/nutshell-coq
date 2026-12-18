From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
From NutProof Require ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortJointBits RFPortJointDestBits.
Module RFJointDestTrace.
Import CSRRead RFJointBits RFJointDestBits.
Definition word s:=Store.acc 19145%num s.
Fixpoint path (x:id) (n:nat) (steps:seq (nat*id)) :=
 match steps with
 | [::]=>x==19145%num
 | (h,y)::tail=>(n<=h.+1) && hit x (ext h 0 y) && path y n tail
 end.
Inductive field:=Cut (h l:nat) (y:id) (steps:seq (nat*id)) | Shared.
Definition verified w shared x f:=
 match f with
 | Cut h l y steps=>(w==h-l+1) && hit x (ext h l y) && path y h.+1 steps
 | Shared=>x==shared
 end.
Definition field_value s reused f:=
 match f with Cut h l _ _=>extract h l (word s) | Shared=>reused end.
Record arm:=Arm {dest:id; flag:id; src:id; leaf:field}.
Definition root (xs:seq arm):option id:=if xs is a::_ then Some (dest a) else None.
Fixpoint check w shared (xs:seq arm) :=
 match xs with
 | [::]=>true
 | a::tail=>hit (dest a) (gate (ref (flag a)) (ref (src a)) (alt w (root tail))) &&
   verified w shared (src a) (leaf a) && check w shared tail
 end.
Fixpoint output s w reused (xs:seq arm):bits :=
 match xs with
 | [::]=>zeros w
 | a::tail=>if CSRRead.enabled s (flag a) then field_value s reused (leaf a) else output s w reused tail
 end.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma prefix n x steps : path x n steps -> low n (Store.acc x s)=low n (word s).
Proof.
 elim:steps x=>[|[h y] tail IH] x;first by move/eqP=>->.
 move/andP=>[/andP[Le H] Rest]. have [_ [V _]]:=raw snap _ _ _ _ H.
 by rewrite V -(@low_as_extract h.+1 (Store.acc y s) Logic.eq_refl) (low_low _ Le) (IH y Rest).
Qed.
Lemma project w shared b x f :
 good te s shared w b ->
 verified w shared x f ->
 good te s x w (field_value s b f).
Proof.
 move=> Alias. destruct f as [h l y steps|].
 - move/andP=>[/andP[/eqP Width H] Checked].
   rewrite Width. cbn [field_value]. have Same:=prefix _ _ _ Checked.
   have K:=raw snap _ _ _ _ H. unfold extract in K |- *.
   rewrite (addn1 h) Same in K. rewrite (addn1 h). exact K.
 - move/eqP=>->. exact Alias.
Qed.
Lemma calculate w shared b xs :
 good te s shared w b -> check w shared xs ->
 port te s w (root xs) (output s w b xs).
Proof.
 move=> Reuse. induction xs as [|a tail IH];first by move=> _.
 move/andP=>[/andP[H A] B].
 exact (choose snap w _ _ _ (root tail) _ _ H (project _ _ _ _ _ Reuse A) (IH B)).
Qed.
End Run.
Print Assumptions calculate.
End RFJointDestTrace.
