From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCRegisterCapture CSRTypePath.
Import PCRegisterCapture.PCRegisterCapture.
From Coq Require Import PeanoNat.
From NutFixed Require Import RFPortJointImmWidths ForwardNodes.
From NutFixed Require Import RFPortJointImmRoutes RFPortJointImmExtend CSRPortOwnerFlow.
From NutFixed Require Import RFPortJointImmOtherMask.
From NutFixed Require Import RFPortJointImmValue RFPortJointSignature RFPortJointSignatureFlags.
From NutFixed Require Import RFPortJointImmFlag RFPortJointFormat RFPortJointFormatRef RFPortJointLiteral.
Module RFJointCompressedLiteral.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead RFJointImmediate RFJointSignature.
Definition field (sp:bool):=if sp then 74898%num else 74894%num.
Definition flag (sp:bool):=if sp then 57309%num else 56615%num.
Definition code (sp:bool):=if sp then RFJointFormat.LWSP else RFJointFormat.LW.
Definition row (sp:bool):=List.nth (if sp then 42 else 41) columns
 (Row 0%num 0%num 0%num 0%num Direct [::] [::]).
Lemma present sp:List.In (row sp) columns.
Proof. apply List.nth_In. destruct sp;vm_compute;lia. Qed.
Lemma tag sp:gate (row sp)=flag sp.
Proof. by destruct sp. Qed.
Lemma route sp:RFJointImmFlag.find (flag sp) wide=Some (64,field sp).
Proof. destruct sp;vm_compute;reflexivity. Qed.
Local Opaque wide columns dictionary S.table S.base TE.vtyp lo_module_0_stmts.
Theorem literal {choices phase states st te} (snap:S.snapshot choices phase states st te) sp :
 let s:=C.current_values st in
 is_zero (Store.acc 11610%num s)=false -> is_zero (Store.acc (flag sp) s)=false ->
 RFJointLiteral.selected s (code sp) 52564%num.
Proof.
 move=> s Live On.
 have Present:RFJointFormatRef.arm_at s 64 (field sp).
 { split;first exact (negbT Live).
   rewrite -(tag sp) in On.
   have Map:=RFJointImmFlag.actual snap (row sp) (present sp) On wide (proj2 RFJointImmFlag.routed).
   rewrite (tag sp) (route sp) in Map.
   by rewrite /RFJointFormatRef.source /s Map. }
 destruct sp;[exact (RFJointLiteral.lwsp s Present)|exact (RFJointLiteral.lw s Present)].
Qed.
Print Assumptions literal.
End RFJointCompressedLiteral.
