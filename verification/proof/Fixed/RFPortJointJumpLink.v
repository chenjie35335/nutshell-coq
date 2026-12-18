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
From NutFixed Require Import RFPortJointNoAGates.
From NutFixed Require Import RFPortJointClockPins RFPortJointPageTypes RFPortJointBits.
From NutFixed Require Import FixedCSRCommon RFPortJointRegisterLinkTypes RFPortJointJumpTags RFPortJointJumpKind.
Module RFJointJumpLink.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointJumpKind RFJointJumpTags FixedCSRCommon.FixedCSRCommon.
Lemma m85474:check_node dictionary lo_module_0_stmt_11617.
Proof. vm_compute;reflexivity. Qed.
Lemma m85468:check_node dictionary lo_module_0_stmt_11624.
Proof. vm_compute;reflexivity. Qed.
Lemma m85464:check_node dictionary lo_module_0_stmt_11628.
Proof. vm_compute;reflexivity. Qed.
Definition nodes:=[::lo_module_0_stmt_11618;lo_module_0_stmt_11619;lo_module_0_stmt_11620;lo_module_0_stmt_11621;lo_module_0_stmt_11625;lo_module_0_stmt_11629;lo_module_0_stmt_11630].
Lemma checked:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed n (a b c:bool):=
 [::(85420%num,(Fuint 7,from_nat 7 n));(85474%num,(Fuint 1,[::a]));
    (85468%num,(Fuint 1,[::b]));(85464%num,(Fuint 1,[::c]))].
Definition remap n (a b c:bool):=
 if n==90 then (if c then 92 else if b then 94 else 90) else if a then 92 else n.
Definition bit4 n:=extract 4 4 (from_nat 7 n)=[::true].
Definition result out a b c:=V.check_value_target 85458%num (from_nat 7 (remap (op out) a b c)) (V.run_value_flow (seed (op out) a b c) nodes).
Lemma values a b c: all (fun out=>result out a b c) outputs.
Proof. destruct a,b,c;vm_compute;reflexivity. Qed.
Lemma entry out a b c:out \in outputs -> result out a b c=true.
Proof.
 move=> M. exact (allP (values a b c) out M).
Qed.
Lemma tags_spec out a b c:out \in outputs -> bit4 (op out) /\ bit4 (remap (op out) a b c).
Proof.
 move=> Member.
 have L:=LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Member.
 unfold outputs in L. move:L=>[<-|[<-|[<-|[]]]];destruct a,b,c;split;reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary outputs codes V.check_value_target V.run_value_flow.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem routed out : out \in outputs ->
 TE.vtyp 85420%num te=Fuint 7 ->
 Store.acc 85420%num s=from_nat 7 (op out) ->
 bit4 (op out) /\ exists n,bit4 n /\ Store.acc 85458%num s=from_nat 7 n.
Proof.
 move=> Good Ty Actual.
 have Ta:=RFJointRegisterLinkTypes.typed snap 85474%num (Fuint 1) ltac:(by left).
 have [Ya [worda [_ Ea]]]:=S.nodes snap _ _ (find_member _ m85474).
 have Wa:size (Store.acc 85474%num s)= 1 by rewrite Ea -Ya Ta T.fit_uint_low size_low.
 have [a Aa]:=bit _ Wa.
 have Tb:=RFJointRegisterLinkTypes.typed snap 85468%num (Fuint 1) ltac:(by right;left).
 have [Yb [wordb [_ Eb]]]:=S.nodes snap _ _ (find_member _ m85468).
 have Wb:size (Store.acc 85468%num s)= 1 by rewrite Eb -Yb Tb T.fit_uint_low size_low.
 have [b Ab]:=bit _ Wb.
 have Tc:=RFJointRegisterLinkTypes.typed snap 85464%num (Fuint 1) ltac:(by right;right;left).
 have [Yc [wordc [_ Ec]]]:=S.nodes snap _ _ (find_member _ m85464).
 have Wc:size (Store.acc 85464%num s)= 1 by rewrite Ec -Yc Tc T.fit_uint_low size_low.
 have [c Ac]:=bit _ Wc.
 have Facts:V.frontier_facts te s (seed (op out) a b c).
 { constructor;first exact (conj Ty Actual). constructor;first exact (conj Ta Aa).
   constructor;first exact (conj Tb Ab). constructor;first exact (conj Tc Ac). constructor. }
 have Eq:=equations snap _ checked.
 have [Raw Bit]:=tags_spec out a b c Good.
 have H:=entry out a b c Good.
 split;first exact Raw.
 exists (remap (op out) a b c). split;first exact Bit.
 exact (V.checked_value_target_sound (seed (op out) a b c) nodes 85458%num
   (from_nat 7 (remap (op out) a b c)) choices phase [::] te s Facts Eq H).
Qed.
End Run.
Print Assumptions routed.
End RFJointJumpLink.
