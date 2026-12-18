From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutFixed Require Import RFPortJointSelect RFPortCSRFormat.
Module MemoryPayloadPlan.
Import CheckerRows.CheckerRows ForwardNodes CSRRead RFCSRFormat RFJointSelect.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env TE.vtyp S.table.
Inductive format:=LI|SI|Lw|Ld|Sw|Sd|Lwsp|Ldsp|Swsp|Sdsp.
Definition small f:=match f with LI|SI=>false|_=>true end.
Definition tag f:=match f with
 |LI=>4|SI=>2|Lw=>6|Ld=>7|Sw=>4|Sd=>5|Lwsp=>0|Ldsp=>1|Swsp=>2|Sdsp=>3 end.
Definition selected_wire p f:=match f with
 |LI=>pick p 85679%num 84294%num|SI=>pick p 85677%num 84292%num
 |Lw=>pick p 85531%num 84146%num|Ld=>pick p 85529%num 84144%num
 |Sw=>pick p 85535%num 84150%num|Sd=>pick p 85533%num 84148%num
 |Lwsp=>pick p 85543%num 84158%num|Ldsp=>pick p 85541%num 84156%num
 |Swsp=>pick p 85539%num 84154%num|Sdsp=>pick p 85537%num 84152%num end.
Definition choice p f:=match f with
 |LI=>pick p 85680%num 84295%num
 |SI=>pick p 85678%num 84293%num
 |Lw=>pick p 85532%num 84147%num
 |Ld=>pick p 85530%num 84145%num
 |Sw=>pick p 85536%num 84151%num
 |Sd=>pick p 85534%num 84149%num
 |Lwsp=>pick p 85544%num 84159%num
 |Ldsp=>pick p 85542%num 84157%num
 |Swsp=>pick p 85540%num 84155%num
 |Sdsp=>pick p 85538%num 84153%num
 end.
Definition ctrl p (b:bool):=if b then
 [::pick p 85545%num 84160%num;pick p 85544%num 84159%num;pick p 85542%num 84157%num;pick p 85540%num 84155%num;pick p 85538%num 84153%num;pick p 85536%num 84151%num;pick p 85534%num 84149%num;pick p 85532%num 84147%num;pick p 85530%num 84145%num;pick p 85528%num 84143%num;pick p 85526%num 84141%num;pick p 85524%num 84139%num;pick p 85522%num 84137%num;pick p 85520%num 84135%num;pick p 85518%num 84133%num;pick p 85516%num 84131%num;pick p 85514%num 84129%num] else
 [::pick p 85680%num 84295%num;pick p 85678%num 84293%num;pick p 85676%num 84291%num;pick p 85674%num 84289%num;pick p 85672%num 84287%num;pick p 85670%num 84285%num].
Definition branch p f:=if small f then compressed p else normal p.
Section One.
Variables (c:id) (keys:seq id) (s:Store.t).
Hypothesis Controls:forall x,List.In x keys -> enabled s x=(x==c).
Fixpoint idle a:bool:=match a with
 |Leaf _ z _=>has (fun x=>x==z) keys && (z!=c)
 |Join _ l r=>idle l && idle r end.
Fixpoint one a (d:id):bool:=match a with
 |Leaf _ z (Wire w)=>has (fun x=>x==z) keys && (z==c) && (w==d)
 |Leaf _ _ _=>false
 |Join _ l r=>(one l d && idle r) || (idle l && one r d) end.
Lemma inside z:has (fun x=>x==z) keys -> enabled s z=(z==c).
Proof.
 move=> H. apply Controls. clear Controls.
 elim:keys H=>[//|x xs IH]. rewrite /=. move/orP=> [/eqP E|E].
 - left. exact E.
 right. exact (IH E).
Qed.
Lemma none_selected a:idle a -> selects s a None.
Proof.
 elim:a=>[x z f|x l Hl r Hr] /=.
 - move/andP=> [Y Z]. apply RFJointSelect.off. by rewrite (inside _ Y) (negbTE Z).
 move/andP=> [A B]. apply RFJointSelect.first;[exact (Hl A)|exact (Hr B)].
Qed.
Lemma selected a d:one a d -> selects s a (Some d).
Proof.
 elim:a=>[x z [w|n t]|x l Hl r Hr] /=;try discriminate.
 - move/andP=> [/andP [A B] /eqP E]. subst d. apply RFJointSelect.on.
   by rewrite (inside _ A) B.
 move/orP=> [/andP [A B]|/andP [A B]].
 - apply RFJointSelect.first;[exact (Hl A)|exact (none_selected _ B)].
 apply RFJointSelect.second;[exact (none_selected _ A)|exact (Hr B)].
Qed.
End One.
Lemma valid p f:one (choice p f) (ctrl p (small f)) (branch p f) (selected_wire p f).
Proof. destruct p,f;vm_compute;reflexivity. Qed.
Theorem plan p f s:
 (forall x,List.In x (ctrl p (small f)) -> enabled s x=(x==choice p f)) ->
 selects s (branch p f) (Some (selected_wire p f)).
Proof. move=> H. exact (selected _ _ _ H _ _ (valid p f)). Qed.
Print Assumptions plan.
End MemoryPayloadPlan.
