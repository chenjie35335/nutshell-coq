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
From NutFixed Require Import ForwardNodes.
Module RFForwardEX.
Import ForwardNodes.ForwardNodes.
Import RFWriteback RFCommit RFCapture CSRRead.
Definition alu s:= ~~is_zero (Store.acc 76445%num s).
Definition writer s:=if alu s then AluLane else LsuLane.
Definition selected s := commit_port (writer s).
Lemma source : chain S.table S.base regs 64 8417%num 76382%num [::94044;23202].
Proof. vm_compute. reflexivity. Qed.
Lemma add : chain S.table S.base regs 64 8860%num 76393%num [::23187].
Proof. vm_compute. reflexivity. Qed.
Lemma mem : chain S.table S.base regs 64 8859%num 76392%num [::23188].
Proof. vm_compute. reflexivity. Qed.
Lemma select : hit 76382%num (gate (ref 76445%num) (ref 76393%num) (ref 76392%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma widths : check_wire S.table S.base 76393%num 64 && check_wire S.table S.base 76392%num 64.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Lemma actual {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 let s:=C.current_values state in Store.acc 8417%num s = Store.acc (selected s) s.
Proof.
 move=> s. have [A B]:=andP widths.
 have [_ V]:=mux snap _ _ (Wire 76393%num) (Some 76392%num) select
   (wire snap _ _ A) (wire snap _ _ B).
 rewrite /s (path_value snap _ _ _ _ source) V /selected /writer /alu /enabled /field_val /arm_val.
 case: (~~is_zero _); cbn [commit_port].
 - by rewrite (path_value snap _ _ _ _ add) -!T.fit_uint_low !T.fit_idempotent.
 - by rewrite (path_value snap _ _ _ _ mem) -!T.fit_uint_low !T.fit_idempotent.
Qed.
(* Forward on a surviving EX edge. The only interface to WB is its
   capture enable and lane selector. No data equivalence is assumed. *)
Definition survives x y :=
 is_zero (Store.acc 8856%num x)=false /\ Store.acc 8279%num y=from_nat 3 (code (writer x)).
Theorem next choices initial xs states y x past :
 logged choices initial xs states (y::x::past) -> survives x y ->
 low 64 (Store.acc 8425%num y) = low 64 (Store.acc 8417%num x).
Proof.
 move=> Log [Edge Lane].
 have Owner:owner (x::past)=Some x by rewrite /= Edge.
 have Out:=RFPaired.from_lane _ _ _ _ _ _ _ (writer x) Log Owner Lane.
 have [py [sy [iy [wy [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [px [sx [ix [vx [_ [_ [st [te [Snap Eq]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have F:=actual Snap. cbn zeta in F. rewrite Eq in F.
 rewrite F. exact Out.
Qed.
Print Assumptions actual.
Print Assumptions next.
End RFForwardEX.
