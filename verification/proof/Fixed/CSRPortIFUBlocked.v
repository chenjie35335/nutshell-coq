From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import ForwardNodes RFPortJointBits RFPortJointFlushLine CSRPortFrontendRoute CSRPortPCFlush.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUTagTypes CSRPortIFUCacheTypes IBF91Cone CSRPortPCFetchFrontier.
From NutFixed Require Import CSRPortIFUReadyTypes.
From NutFixed Require Import CSRPortIFUFlagTypes.
From NutFixed Require Import CSRPortIFUFlags CSRPortIFURedirectCause CSRPortIFUClear CSRPortPCFIFO.
Module CSRPortIFUBlocked.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortIFUFlags.CSRPortIFUFlags CSRPortPCFIFO.CSRPortPCFIFO CSRPortIFURedirectCause.CSRPortIFURedirectCause.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma no_bit z:is_zero z=true ->lsb z=false.
Proof. by case:z=>[|[] bs]. Qed.
Section Pair.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Hypothesis Reset:is_zero (Store.acc 205%num x)=true.
Hypothesis Clean:clear y=false.
Lemma silent:is_zero (Store.acc 76041%num x)=true \/ cause x=false.
Proof.
 case Hit:(is_zero (Store.acc 76041%num x));first by left.
 right. case Go:(cause x);last reflexivity.
 have E:=CSRPortIFUClear.CSRPortIFUClear.commit v w Reset Hit Go. by rewrite Clean in E.
Qed.
Theorem controls:
 is_zero (Store.acc 79235%num x)=true /\ is_zero (Store.acc 78033%num x)=true /\
 is_zero (Store.acc 78131%num x)=true /\ is_zero (Store.acc 78233%num x)=true.
Proof.
 have Dec:hit x 76041%num=false \/
  (hit x 78460%num=false /\ (hit x 78938%num && hit x 78529%num)=false).
 { have [Off|Low]:=silent;first exact (or_introl (no_bit _ Off)).
   rewrite /cause (g78459 v) (g78351 v) in Low.
   case C0:(hit x 76041%num);last by left.
   rewrite C0 in Low. right.
   move:Low. by case:(hit x 78460%num);
    case:(hit x 78938%num && hit x 78529%num);case:(is_zero (Store.acc 77895%num _)). }
 rewrite (g79235 v) (g78033 v) (g78131 v) (g78233 v).
 have [Off|[NoJ NoS]]:=Dec.
 - have No:hit x 78529%num=false.
   { unfold hit. rewrite (g78529 v) /hit (g79255 v) /hit (g79257 v) Off. reflexivity. }
   rewrite Off.
   have Z:hit x 79019%num=false by rewrite /hit (g79019 v) No.
   rewrite Z. by repeat split.
 - have Zero: (hit x 79019%num && hit x 79240%num)=false.
   { rewrite /hit (g79019 v) (e79240 v).
     change (((hit x 78529%num && hit x 79241%num) && hit x 78938%num)=false).
     move:NoS. by case:(hit x 78938%num);case:(hit x 78529%num);case:(hit x 79241%num). }
   rewrite Zero. unfold hit in NoJ.
   have A:hit x 78332%num=false.
   { rewrite /hit (g78332 v) /hit (g78895 v) /hit (e78896 v) NoJ andbF. reflexivity. }
   have B:hit x 78334%num=false.
   { rewrite /hit (g78334 v) /hit (g78900 v) /hit (e78901 v) NoJ andbF. reflexivity. }
   have D:hit x 78335%num=false.
   { rewrite /hit (g78335 v) /hit (g78904 v) /hit (e78905 v) NoJ andbF. reflexivity. }
   rewrite A B D !andbF. by repeat split.
Qed.
End Pair.
Print Assumptions controls.
End CSRPortIFUBlocked.
