From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 RFPortJointSignature RFPortJointSignatureMask RFPortJointWBMatch RFPortLoadHistoryPattern
 CSRPortPriority CSRPortDecoderPaths CSRPortDecoderTable CSRPortDecoderFault
 CSRPortQueueRead CSRPortQueuePush CSRPortDecoderOverride CSRPortInverseOverride CSRPortInverseTable
 MemoryLaneDecode MemoryDataSizes MemoryWidthReference.

From NutFixed Require Import MemoryWidthMatch MemoryWidthStoreDecode CSRPortAtomTable MemoryLaneReports RFPortJointReportRows.
Module MemoryWidthStoreForward.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderTable.CSRPortDecoderTable
 CSRPortDecoderFault.CSRPortDecoderFault CSRPortDecoderOverride.CSRPortDecoderOverride.
Import RFJointSignature RFJointSignatureMask MemoryWidthMatch.
Definition legal p k:=
 if gate k \in MemoryWidthStoreInverse.stores then
  ~~pattern k (zeros 32) &&
  (RFLoadPattern.evaluate (mask64 k) (key k) (bottom p FU) (program p FU)==Some (from_nat 3 1))
 else true.
Lemma good p:all (legal p) MemoryLaneDecode.relevant.
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma inside:all (fun i=>i \in MemoryLaneDecode.access) MemoryWidthStoreInverse.stores.
Proof. vm_compute;reflexivity. Qed.
Lemma mapping:MemoryWidthStoreInverse.stores=List.map RFJointReportRows.decode (MemoryLaneReports.bank false).
Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table TE.vtyp MemoryWidthStoreInverse.stores program bottom.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem source p q: List.In q MemoryWidthStoreInverse.stores ->
 is_zero (Store.acc q s)=false ->
 Store.acc 19145%num s<>zeros 32 /\ Store.acc 19145%num s<>from_nat 32 19 /\
 exists k,List.In k MemoryLaneDecode.relevant /\ pattern k (Store.acc 19145%num s) /\
 RFLoadPattern.evaluate (mask64 k) (key k) (bottom p FU) (program p FU)=Some (from_nat 3 1).
Proof.
 move=> In Hit. have M:=N.all_list_member _ _ _ _ inside In.
 have [k [K [Eq Test]]]:=MemoryLaneDecode.decoded snap q ltac:(by rewrite mem_cat M) Hit.
 have T:=N.all_list_member _ _ _ _ (good p) K.
 have G:q \in MemoryWidthStoreInverse.stores.
 { move:In. generalize MemoryWidthStoreInverse.stores.
   elim=>[|a tail IH];first by []. move=> [E|I];rewrite in_cons.
   - by rewrite E eqxx.
   by rewrite (IH I) orbT. }
 rewrite /legal -Eq G in T. move/andP:T=>[Z /eqP Result].
 split;first by move=> Zero;rewrite Zero (negbTE Z) in Test.
 split;first exact (proj1 (MemoryLaneDecode.unique snap q M Hit)).
 exists k;exact (conj K (conj Test Result)).
Qed.
End Runtime.
Section Output.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem fields {c ph ss st t}(ref_snap:S.snapshot c ph ss st t) p q:
 List.In q MemoryWidthStoreInverse.stores ->
 is_zero (Store.acc q (C.current_values st))=false ->
 Store.acc 19145%num (C.current_values st)=low 32 (Store.acc (src p) s) ->
 clear p s ->
 C.fit (Fuint 3) (decoded FunctionalUnit p s)=from_nat 3 1 /\
 nth false (C.fit (Fuint 7) (decoded Op p s)) 3=true.
Proof.
 move=> In Gate Word Clean.
 have [_ [_ [k [K [Match R]]]]]:=source ref_snap p q In Gate.
 have /andP[/eqP W _]:=N.all_list_member _ _ _ _ (proj1 (proj2 MemoryLaneDecode.certificate)) K.
 rewrite Word in Match.
 have M:key k=low 64 (andB (Store.acc (src p) s) (mask64 k)):=RFJointWBMatch.lift _ _ _ W (eqP Match).
 have Len:size (mask64 k)=64 by rewrite /mask64 size_zext W.
 have E:CSRPortPriority.CSRPortPriority.equations choices phase s te (src p) (bottom p FU) (program p FU).
 { move=> d e I. exact (S.nodes snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.member _ _ _ I)). }
 have U:=RFLoadPattern.priority _ Len choices phase _ te (src p) (bottom p FU)
   (wire snap _ _ (wires p)) (program p FU) _ _ E M R.
 rewrite (CSRPortAtomTable.CSRPortAtomTable.unit_at p) in U.
 have [_ Ord]:=CSRPortDecoderFault.CSRPortDecoderFault.normal snap p Clean.
 rewrite -(CSRPortInverseOverride.CSRPortInverseOverride.twins snap p) in Ord.
 change (is_zero (Store.acc (uctl p) s)=true) in Ord.
 have TU : TE.vtyp (ubase p) te = Fuint 3 by destruct p;apply (CSRPortDecoderPaths.CSRPortDecoderPaths.widths snap);reflexivity.
 have [_ E1] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortDecoderOverride.CSRPortDecoderOverride.member p (@Snode VarOrder.T (unit p) (@Emux VarOrder.T (ref (uctl p)) (@Econst VarOrder.T (Fuint 2) [::true;true]) (ref (ubase p)))) ltac:(do 1 right;by left))) Logic.eq_refl.
 unfold ref in E1. rewrite value_mux !value_ref value_literal in E1.
 cbn [L.type_of_fexpr] in E1. rewrite TU in E1.
 have Unit:C.fit (Fuint 3) (decoded FunctionalUnit p s)=from_nat 3 1
    by rewrite (unit_value snap) E1 Ord U.
 split;first exact Unit.
 rewrite mapping MemoryWidthReference.order in In.
 have [a [b Sel]]:=MemoryWidthReference.choice _ _ _ In Gate.
 exact (proj2 (MemoryWidthMatch.matches snap p false ref_snap _ Sel Word Unit)).
Qed.
End Output.
Print Assumptions source.
Print Assumptions fields.
End MemoryWidthStoreForward.
