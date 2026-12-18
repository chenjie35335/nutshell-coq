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
Module RFJointUOpFlags.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead RFJointImmediate RFJointSignature.
Definition field (b:bool):=if b then 74970%num else 74969%num.
Definition flag (b:bool):=if b then 65339%num else 65445%num.
Definition row (b:bool):=List.nth (if b then 80 else 81) columns (Row 0%num 0%num 0%num 0%num Direct [::] [::]).
Lemma present sp:List.In (row sp) columns.
Proof. apply List.nth_In. destruct sp;vm_compute;lia. Qed.
Lemma tag sp:gate (row sp)=flag sp.
Proof. by destruct sp. Qed.
Lemma route sp:RFJointImmFlag.find (flag sp) wide=(if sp then Some (64,field sp) else None).
Proof. destruct sp;vm_compute;reflexivity. Qed.
Local Opaque wide columns dictionary S.table S.base TE.vtyp lo_module_0_stmts.
Theorem literal {choices phase states st te} (snap:S.snapshot choices phase states st te) sp :
 let s:=C.current_values st in
 is_zero (Store.acc 11610%num s)=false -> is_zero (Store.acc (flag sp) s)=false ->
 RFJointLiteral.selected s RFJointFormat.Upper 52564%num.
Proof.
 move=> s Live On.
 have Present:RFJointFormatRef.arm_at s (64) (field sp).
 { split;first exact (negbT Live).
   rewrite -(tag sp) in On.
   have Map:=RFJointImmFlag.actual snap (row sp) (present sp) On wide (proj2 RFJointImmFlag.routed).
   rewrite (tag sp) (route sp) in Map.
   rewrite /RFJointFormatRef.source /s Map. by destruct sp. }
 destruct sp.
 - apply (RFJointLiteral.auipc s Present). split;first exact (negbT Live).
   have H:enabled s 65339%num=true:=negbT On. by rewrite H.
 - exact (RFJointLiteral.lui s Present (negbT On)).
Qed.
Print Assumptions literal.
End RFJointUOpFlags.
