From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import RFPortJointSignature.
Module RFJointImmOther.
Import RFJointSignature.
Definition others:=[::
Row 0%num 53286%num 53286%num 75470%num Direct [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];
Row 0%num 56275%num 56275%num 75315%num Direct [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; false; true];
Row 0%num 57044%num 57044%num 75269%num Direct [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true]].
Definition positions:=[::26708;26709;26878;26879;26928;26929].
Definition flags:=[::73975%num].
Definition valid k:=[&& size (pattern_bits k)<=32,size (literal k)<=32 &
 match extra k with Direct=>gate k==cmp k|Boolean _=>true|Other flag=>flag \in flags end].
Lemma checks:all valid others.
Proof. vm_compute;reflexivity. Qed.
Lemma locations:select positions=flatten (map gates others).
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp positions others.
Lemma member k:List.In k others -> forall st,List.In st (gates k) -> List.In st lo_module_0_stmts.
Proof.
 move=> K st St. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 - move=> i X. exact (N.all_list_member _ _ _ _ bounds X).
 - change (List.In st (select positions)). rewrite locations.
   move: K. generalize others. elim=>[|a xs IH] //=. move=> [E|M].
   + apply (List.in_or_app (gates a) (flatten (map gates xs)) st). left. rewrite E. exact St.
   + apply (List.in_or_app (gates a) (flatten (map gates xs)) st). right. exact (IH M).
Qed.
Print Assumptions member.
End RFJointImmOther.
