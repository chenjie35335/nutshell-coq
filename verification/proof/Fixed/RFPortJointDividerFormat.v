From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortDivUnsigned RFPortDivUnsignedWord ForwardNodes.
From NutProof Require Import Word32SignExtensionFacts.
Module RFJointDividerFormat.
Import ForwardNodes.ForwardNodes CSRRead.
Module W:=Word32SignExtensionFacts.Word32SignExtensionFacts.
Module K:=DUTDivideControl.
Definition pick (r:bool) (a b:id) := if r then b else a.
Definition src r:=pick r 76047%num 76046%num.
Definition src32 r:=pick r 79671%num 79663%num.
Definition sign r:=pick r 79674%num 79666%num.
Definition bit r:=pick r 79673%num 79665%num.
Definition mask r:=pick r 79672%num 79664%num.
Definition signed r:=pick r 79669%num 79661%num.
Definition plain r:=pick r 79670%num 79662%num.
Definition unsigned r:=pick r 79668%num 79660%num.
Definition word r:=pick r 79667%num 79659%num.
Definition fmt r:=pick r 79604%num 79602%num.
Definition dst r:=pick r 79605%num 79603%num.
Definition port_pos (r:bool):=if r then 19159 else 19158.
Definition ext hi lo n:=@Eprim_unop VarOrder.T (Uextr hi lo) (ref n).
Lemma ports r:chain S.table S.base regs 64 (dst r) (fmt r) [::port_pos r].
Proof. destruct r;vm_compute;reflexivity. Qed.
Lemma wide r:check_wire S.table S.base (src r) 64.
Proof. destruct r;vm_compute;reflexivity. Qed.
Lemma n0 r:hit (src32 r) (ext 31 0 (src r)).
Proof. destruct r;vm_compute;reflexivity. Qed.
Lemma n1 r:hit (sign r) (ext 31 31 (src32 r)).
Proof. destruct r;vm_compute;reflexivity. Qed.
Lemma n2 r:hit (bit r) (ext 0 0 (sign r)).
Proof. destruct r;vm_compute;reflexivity. Qed.
Lemma n3 r:hit (mask r) (gate (ref (bit r)) (num 32 (ones 32)) (num 32 (zeros 32))).
Proof. destruct r;vm_compute;reflexivity. Qed.
Lemma n4 r:hit (signed r) (bin Bcat (ref (mask r)) (ref (src32 r))).
Proof. destruct r;vm_compute;reflexivity. Qed.
Lemma n5 r:hit (plain r) (ext 31 0 (src r)).
Proof. destruct r;vm_compute;reflexivity. Qed.
Lemma n6 r:hit (unsigned r) (bin Bcat (num 32 (zeros 32)) (ref (plain r))).
Proof. destruct r;vm_compute;reflexivity. Qed.
Lemma n7 r:hit (word r) (gate (ref 79600%num) (ref (signed r)) (ref (unsigned r))).
Proof. destruct r;vm_compute;reflexivity. Qed.
Lemma n8 r:hit (fmt r) (gate (ref 79642%num) (ref (word r)) (ref (src r))).
Proof. destruct r;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Definition format t x:=if K.word t then
 (if K.signed t then W.calculate x else low 32 x ++ zeros 32) else low 64 x.
Lemma unsigned_width x: size (low 32 x ++ zeros 32)=64.
Proof. by rewrite size_cat size_low size_zeros. Qed.
Section Edge.
Context {choices phase prev sample final} (v:edge_view choices phase prev sample final).
Local Notation s:=(lane_store v).
Local Notation te:=(view_types v).
Local Notation snap:=(RFStorage.snapshot v).
Lemma zext_value r: TE.vtyp (unsigned r) te=Fuint 64 /\
 Store.acc (unsigned r) s=low 32 (Store.acc (src r) s) ++ zeros 32.
Proof.
 have [LT LV]:=read snap _ _ (n5 r) Logic.eq_refl.
 change (TE.vtyp (plain r) te=Fuint 32) in LT.
 change (Store.acc (plain r) s=C.fit (Fuint 32) (extract 31 0 (Store.acc (src r) s))) in LV.
 rewrite (Word32SignExtensionCone.fit_extract 32 31 0 _ Logic.eq_refl) -(@low_as_extract 32 _ Logic.eq_refl) in LV.
 have [Ty Val]:=read snap _ _ (n6 r) Logic.eq_refl.
 unfold bin,ref,num in Ty,Val. rewrite LoExpressionFacts.value_binary in Val.
 cbn [L.type_of_fexpr] in Ty,Val. rewrite LT in Ty,Val.
 rewrite T.value_ref T.value_literal LV in Val. split;first exact Ty.
 change (Store.acc (unsigned r) s=C.fit (Fuint 64) (low 32 (Store.acc (src r) s) ++ zeros 32)) in Val.
 by rewrite Val (T.fit_at_width 64 _ (unsigned_width _)).
Qed.
Theorem selected r tag : List.In tag K.tags -> Store.acc 76045%num s=from_nat 7 tag ->
 Store.acc (dst r) s=format tag (Store.acc (src r) s).
Proof.
 move=> In Code.
 have WS:=K.control_value v tag 79642%num (K.word tag) In Code ltac:(right;left).
 have SS:=K.control_value v tag 79600%num (K.signed tag) In Code ltac:(do 3 right;left).
 have X:=wire snap _ _ (wide r).
 have [Ts Vs]:=Word32SignExtensionCone.value choices phase [::] te s (src r) (src32 r) (sign r) (bit r) (mask r) (signed r) X
   (S.nodes snap _ _ (find_member _ (n0 r))) (S.nodes snap _ _ (find_member _ (n1 r)))
   (S.nodes snap _ _ (find_member _ (n2 r))) (S.nodes snap _ _ (find_member _ (n3 r)))
   (S.nodes snap _ _ (find_member _ (n4 r))).
 have [Tu Vu]:=zext_value r.
 have [Tw Vw]:=mux snap _ _ (Wire (signed r)) (Some (unsigned r)) (n7 r) Ts Tu.
 have [_ Vf]:=mux snap _ _ (Wire (word r)) (Some (src r)) (n8 r) Tw X.
 have Port:=path_value snap _ _ _ _ (ports r).
 have WordBit:CSRRead.enabled s 79642%num=K.word tag by rewrite /CSRRead.enabled WS;case:(K.word tag).
 have SignBit:CSRRead.enabled s 79600%num=K.signed tag by rewrite /CSRRead.enabled SS;case:(K.signed tag).
 unfold lane_store in WordBit,SignBit,Vs,Vu |- *.
 rewrite SignBit in Vw. rewrite WordBit in Vf.
 unfold field_val,arm_val in Vw,Vf.
 rewrite Port Vf Vw Vs Vu /format T.fit_uint_low.
 have U x:low 64 (low 32 x ++ zeros 32)=low 32 x ++ zeros 32 by rewrite -(unsigned_width x) low_size.
 case:(K.word tag);case:(K.signed tag);by rewrite ?low_low ?W.low64 ?U.
Qed.
End Edge.
Print Assumptions selected.
End RFJointDividerFormat.
