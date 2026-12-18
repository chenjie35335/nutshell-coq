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
Module RFJointCIFlags.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead RFJointImmediate RFJointSignature.
Inductive kind:=AddW|AndI|SraI|SrlI|SllI|LoadI.
Definition pick {T:Type} (k:kind) (a b c d e f:T):=match k with AddW=>a|AndI=>b|SraI=>c|SrlI=>d|SllI=>e|LoadI=>f end.
Definition field k:=pick k 74864%num 74874%num 74876%num 74878%num 74880%num 74882%num.
Definition flag k:=pick k 52447%num 54947%num 55099%num 55254%num 55407%num 55992%num.
Definition width k:=pick k 64 64 6 6 6 64.
Definition row k:=List.nth (pick k 21 30 31 32 33 38) columns (Row 0%num 0%num 0%num 0%num Direct [::] [::]).
Lemma present sp:List.In (row sp) columns.
Proof. apply List.nth_In. destruct sp;vm_compute;lia. Qed.
Lemma tag sp:gate (row sp)=flag sp.
Proof. by destruct sp. Qed.
Lemma route sp:RFJointImmFlag.find (flag sp) wide=Some (width sp,field sp).
Proof. destruct sp;vm_compute;reflexivity. Qed.
Local Opaque wide columns dictionary S.table S.base TE.vtyp lo_module_0_stmts.
Definition granted k s:=match k with
 | AddW=>RFJointLiteral.selected s RFJointFormat.CI 52564%num
 | AndI|LoadI=>RFJointLiteral.selected s RFJointFormat.LI 52564%num
 | SraI|SrlI|SllI=>RFJointLiteral.shift s end.
Theorem literal {choices phase states st te} (snap:S.snapshot choices phase states st te) sp :
 let s:=C.current_values st in
 is_zero (Store.acc 11610%num s)=false -> is_zero (Store.acc (flag sp) s)=false ->
 granted sp s.
Proof.
 move=> s Live On.
 have Present:RFJointFormatRef.arm_at s (width sp) (field sp).
 { split;first exact (negbT Live).
   rewrite -(tag sp) in On.
   have Map:=RFJointImmFlag.actual snap (row sp) (present sp) On wide (proj2 RFJointImmFlag.routed).
   rewrite (tag sp) (route sp) in Map.
   by rewrite /RFJointFormatRef.source /s Map. }
 destruct sp.
 - exact (RFJointLiteral.word s Present).
 - exact (RFJointLiteral.andi s Present).
 - exact (or_introl Present).
 - exact (or_intror (or_introl Present)).
 - exact (or_intror (or_intror Present)).
 - exact (RFJointLiteral.li s Present).
Qed.
Print Assumptions literal.
End RFJointCIFlags.
