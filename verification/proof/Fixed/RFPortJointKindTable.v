From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath.
From NutFixed Require Import CSRPortQueueRead CSRPortQueuePush CSRPortOpcode CSRPortDecoderPaths CSRPortDecoderTable
 DUTAdd64Cone.
From NutFixed Require Import RFPortJointKindInverse CSRPortPriority CSRPortDecoderOverride.
Module RFJointKindTable.
Import CSRPortPriority.CSRPortPriority RFJointKindInverse.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderTable.CSRPortDecoderTable.
Import CSRPortDecoderOverride.CSRPortDecoderOverride.
Lemma extract_bit (b:bits): ~~is_zero (extract 2 2 b) -> nth false b 2=true.
Proof.
 case:b=>[|a [|b [|c tail]]];try by [].
 by destruct a,b,c; case:tail.
Qed.
Lemma bounds : legal_footer aKindend && all bounded aKind.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem raw p:~~is_zero (extract 2 2 (Store.acc (kind p) s)) ->
 nth false (Store.acc (kbase p) s) 2=true /\ is_zero (Store.acc (kctl p) s)=true.
Proof.
 have TK : TE.vtyp (kbase p) te = Fuint 4 by destruct p;apply (widths snap);reflexivity.
 have [T0 E0] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortDecoderOverride.CSRPortDecoderOverride.member p (@Snode VarOrder.T (kind p) (@Emux VarOrder.T (ref (kctl p)) zero (ref (kbase p)))) ltac:(by left))) Logic.eq_refl.
 unfold ref,zero in E0.
 rewrite value_mux !value_ref value_literal in E0.
 cbn [L.type_of_fexpr ref zero] in E0. rewrite TK in E0.
 change (Store.acc (kind p) s = C.fit (Fuint 4)
  (if ~~is_zero (Store.acc (kctl p) s) then zeros 4 else zext 0 (Store.acc (kbase p) s))) in E0.
 rewrite E0 fit_uint_low. case:(is_zero (Store.acc (kctl p) s));last by [].
 move=> /extract_bit H. split;last reflexivity. exact (RFJointKindInverse.extend _ _ _ H).
Qed.
Theorem defined:~~is_zero (extract 2 2 (Store.acc 85433%num s)) ->
 exists r,List.In r aKind /\ writing r /\ matched (Store.acc 83858%num s) r.
Proof.
 move=> H. have [Hit _]:=raw true H. have /andP[Foot T]:=bounds.
 refine (RFJointKindInverse.reverse choices phase s te (src true) aKindend aKind
  (wire snap _ _ (wires true)) _ Foot T Hit).
 move=> d e M. exact (S.nodes snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.member true Kind _ M)).
Qed.
End Run.
Print Assumptions defined.
End RFJointKindTable.
