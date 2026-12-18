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
From NutFixed Require Import RFPortJointJumpLink.
Module CSRPortPCRemap.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins FixedCSRCommon.FixedCSRCommon RFJointJumpLink.
Definition ops:=[::16;17;20;21;22;23;88;90].
Definition result n (a b c:bool):=V.check_value_target 85458%num
 (from_nat 7 (if n==90 then if c then 92 else if b then 94 else 90
              else if (n==88)&&a then 92 else n))
 (V.run_value_flow (seed n a b c) RFJointJumpLink.nodes).
Definition form n:bits:= [:: (n==88)||(n==90);true;(n==88)||(n==90)].
Definition seen v:bits:=extract 3 3 v ++ extract 4 4 v ++ extract 6 6 v.
Definition target n (a b c:bool):=if n==90 then if c then 92 else if b then 94 else 90
              else if (n==88)&&a then 92 else n.
Lemma values (a b c:bool):all (fun n=>result n a b c &&
 (seen (from_nat 7 (target n a b c))==form n) && (seen (from_nat 7 n)==form n)) ops.
Proof. destruct a,b,c;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary V.check_value_target V.run_value_flow.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem routed n:n \in ops ->
 TE.vtyp 85420%num te=Fuint 7 ->
 Store.acc 85420%num s=from_nat 7 n ->
 seen (from_nat 7 n)=form n /\ exists k,seen (from_nat 7 k)=form n /\ Store.acc 85458%num s=from_nat 7 k.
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
 have Facts:V.frontier_facts te s (seed n a b c).
 { constructor;first exact (conj Ty Actual). constructor;first exact (conj Ta Aa).
   constructor;first exact (conj Tb Ab). constructor;first exact (conj Tc Ac). constructor. }
 have Eq:=equations snap _ checked.
 have /andP [/andP [H /eqP Bit] /eqP Raw]:=allP (values a b c) n Good.
 split;first exact Raw.
 exists (target n a b c). split;first exact Bit.
 exact (V.checked_value_target_sound (seed n a b c) RFJointJumpLink.nodes 85458%num
   (from_nat 7 (target n a b c)) choices phase [::] te s Facts Eq H).
Qed.
End Run.
Print Assumptions routed.
End CSRPortPCRemap.
