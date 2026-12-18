From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutFixed Require Import EventPortSignals EventPortDelay.
From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import CSRPortQueueRead CSRPortQueuePush CSRPortOpcode CSRPortDecoderPaths CSRPortDecoderTable
 DUTAdd64Cone.
From NutFixed Require Import CSRPortDecoderOverride CSRPortDecoderFault RFPortLoadHistoryPattern RFPortLoadReference.
From NutFixed Require Import RFPortJointJumpTags RFPortJointJumpKind RFPortJointJumpLink RFPortJointLoadFUClear.
Module RFJointJumpOverride.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderTable.CSRPortDecoderTable
 CSRPortDecoderOverride.CSRPortDecoderOverride.
Module P:=RFLoadPattern.
Module D:=CSRPortDecoderFault.CSRPortDecoderFault.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem controls p out :
 p=true -> out \in RFJointJumpKind.outputs ->
 Store.acc (ubase p) s=from_nat 3 (RFJointJumpTags.fu out) ->
 Store.acc (fbase p) s=from_nat 7 (RFJointJumpTags.op out) ->
 D.clear p s ->
 decoded FunctionalUnit p s=from_nat 3 (RFJointJumpTags.fu out) /\
 exists n, RFJointJumpLink.bit4 n /\ decoded Op p s=from_nat 7 n.
Proof.
 move=> Port Good U F Clear.
 have [Ord _]:=RFJointLoadFUClear.normal snap p Clear.
 change (is_zero (Store.acc (uctl p) s)=true) in Ord.
 have [OrdK OrdF]:=D.normal snap p Clear.
 change (is_zero (Store.acc (kctl p) s)=true) in OrdK.
 change (is_zero (Store.acc (fctl p) s)=true) in OrdF.
 have TK : TE.vtyp (kbase p) te = Fuint 4 by destruct p;apply (widths snap);reflexivity.
 have TU : TE.vtyp (ubase p) te = Fuint 3 by destruct p;apply (widths snap);reflexivity.
 have TF : TE.vtyp (fbase p) te = Fuint 7 by destruct p;apply (widths snap);reflexivity.
 have TA : TE.vtyp (alt p) te = Fuint 7 by destruct p;apply (widths snap);reflexivity.
 have [T0 E0] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (kind p) (@Emux VarOrder.T (ref (kctl p)) zero (ref (kbase p)))) ltac:(by left))) Logic.eq_refl.
 have [T1 E1] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (unit p) (@Emux VarOrder.T (ref (uctl p)) (@Econst VarOrder.T (Fuint 2) [::true;true]) (ref (ubase p)))) ltac:(do 1 right;by left))) Logic.eq_refl.
 have [T2 E2] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (tmp p) (@Emux VarOrder.T (ref (fctl p)) zero (ref (fbase p)))) ltac:(do 2 right;by left))) Logic.eq_refl.
 have [T3 E3] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (alu p) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (unit p)) zero)) ltac:(do 3 right;by left))) Logic.eq_refl.
 have [T4 E4] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (function p) (@Emux VarOrder.T (ref (alu p)) (ref (alt p)) (ref (tmp p)))) ltac:(do 4 right;by left))) Logic.eq_refl.
 unfold ref,zero in E0,E2,E3. unfold ref in E1,E4.
 rewrite value_mux !value_ref value_literal in E0.
 rewrite value_mux !value_ref value_literal in E1.
 rewrite value_mux !value_ref value_literal in E2.
 rewrite value_binary value_ref value_literal in E3.
 rewrite value_mux !value_ref in E4.
 cbn [L.type_of_fexpr ref zero] in T1,T2,E0,E1,E2,E3,E4.
 rewrite TU in T1,E1. rewrite TF in T2,E2. rewrite TK in E0.
 rewrite T1 in E3. rewrite TA T2 in E4.
 change (Store.acc (unit p) s = C.fit (Fuint 3)
  (if ~~is_zero (Store.acc (uctl p) s) then [::true;true;false] else zext 0 (Store.acc (ubase p) s))) in E1.
 change (Store.acc (kind p) s = C.fit (Fuint 4)
  (if ~~is_zero (Store.acc (kctl p) s) then zeros 4 else zext 0 (Store.acc (kbase p) s))) in E0.
 change (Store.acc (tmp p) s = C.fit (Fuint 7)
  (if ~~is_zero (Store.acc (fctl p) s) then zeros 7 else zext 0 (Store.acc (fbase p) s))) in E2.
 change (Store.acc (function p) s = C.fit (Fuint 7)
  (if ~~is_zero (Store.acc (alu p) s) then zext 0 (Store.acc (alt p) s) else zext 0 (Store.acc (tmp p) s))) in E4.
 rewrite OrdF F in E2. rewrite Ord U in E1.
 have A:=fit_at_width 7 (from_nat 7 (RFJointJumpTags.op out)) (size_from_nat _ _).
 have B:=fit_at_width 3 (from_nat 3 (RFJointJumpTags.fu out)) (size_from_nat _ _).
 change (Store.acc (tmp p) s=C.fit (Fuint 7) (zext 0 (from_nat 7 (RFJointJumpTags.op out)))) in E2.
 change (Store.acc (unit p) s=C.fit (Fuint 3) (zext 0 (from_nat 3 (RFJointJumpTags.fu out)))) in E1.
 rewrite zext0 A in E2. rewrite zext0 B in E1.
 subst p.
 have [Plain [n [Bit Link]]]:=RFJointJumpLink.routed snap out Good T2 E2.
 change (Store.acc (alt true) s=from_nat 7 n) in Link.
 have Dn:=fit_at_width 7 _ (size_from_nat 7 n).
 split.
 - rewrite (unit_value snap) E1. exact B.
 - rewrite (function_value snap) E4 Link E2.
   case:(is_zero (Store.acc (alu true) s)).
   + exists (RFJointJumpTags.op out). split;first exact Plain.
     change (C.fit (Fuint 7) (C.fit (Fuint 7) (zext 0 (from_nat 7 (RFJointJumpTags.op out))))=from_nat 7 (RFJointJumpTags.op out)). by rewrite zext0 !A.
   + exists n. split;first exact Bit.
     change (C.fit (Fuint 7) (C.fit (Fuint 7) (zext 0 (from_nat 7 n)))=from_nat 7 n). by rewrite zext0 !Dn.
Qed.
End Runtime.
Print Assumptions controls.
End RFJointJumpOverride.
