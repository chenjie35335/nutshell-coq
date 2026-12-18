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
From NutFixed Require Import MemoryPayloadPlan MemoryPayloadTable MemoryPayloadControl MemoryPayloadImmediate
 RFPortJointPacket CSRPortNonzero MemoryWidthMatch RFPortJointSignatureBits RFPortJointWBEncoding RFPortJointWBEvaluate.
From NutFixed Require Import MemoryPayloadFooter.
Module MemoryPayloadKind.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderTable.CSRPortDecoderTable
 CSRPortDecoderFault.CSRPortDecoderFault CSRPortDecoderOverride.CSRPortDecoderOverride.
Import RFJointSignature RFJointSignatureMask MemoryWidthMatch MemoryPayloadPlan.
Definition form (g:VarOrder.T):=
 if g==52573%num then Sd else if g==53286%num then Sdsp else
 if g==56287%num then Sw else if g==57044%num then Swsp else
 if g==52876%num then Ld else if g==53552%num then Ldsp else
 if g==56615%num then Lw else if g==57309%num then Lwsp else
 if g \in [::58815%num;62106%num;62369%num;62631%num] then SI else LI.
Definition stack f:=match f with Lwsp|Ldsp|Swsp|Sdsp=>true|_=>false end.
Definition lowpair f:=[::~~small f; ~~small f || stack f].
Definition store f:=match f with SI|Sw|Sd|Swsp|Sdsp=>true|_=>false end.
Definition kind_bits f:=from_nat 4 (if store f then 2 else 4).
Definition checked p k:=
 if gate k \in MemoryLaneDecode.access then let f:=form (gate k) in
 RFJointSignatureBits.fixes k 1 0 (lowpair f) &&
 (RFLoadPattern.evaluate (mask64 k) (key k) (bottom p Kind) (program p Kind)==Some (kind_bits f)) &&
 (if small f then
    (RFJointWBEvaluate.evaluate (mask64 k) (key k) (MemoryPayloadTable.terminal p) (MemoryPayloadTable.program p)
     ==Some (MemoryPayloadControl.value f)) ||
    [&& gate k==53286%num, mask64 k==MemoryPayloadFooter.maskref & key k==MemoryPayloadFooter.targetref]
  else true) else true.
Lemma verified p: all (checked p) MemoryLaneDecode.relevant.
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma kind_root p:CSRPortPriority.CSRPortPriority.root (bottom p Kind) (program p Kind)=kbase p.
Proof. destruct p;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp
 MemoryLaneDecode.access MemoryLaneDecode.relevant program bottom.
Section Issue.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma open_kind p:
 C.fit (Fuint 3) (decoded FunctionalUnit p s)=from_nat 3 1 ->
 Store.acc (kind p) s=C.fit (Fuint 4) (zext 0 (Store.acc (kbase p) s)).
Proof.
 move=> OpUnit.
 have TK : TE.vtyp (kbase p) te = Fuint 4 by destruct p;apply (CSRPortDecoderPaths.CSRPortDecoderPaths.widths snap);reflexivity.
 have TU : TE.vtyp (ubase p) te = Fuint 3 by destruct p;apply (CSRPortDecoderPaths.CSRPortDecoderPaths.widths snap);reflexivity.
 have [T0 E0] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortDecoderOverride.CSRPortDecoderOverride.member p (@Snode VarOrder.T (kind p) (@Emux VarOrder.T (ref (kctl p)) zero (ref (kbase p)))) ltac:(by left))) Logic.eq_refl.
 have [T1 E1] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortDecoderOverride.CSRPortDecoderOverride.member p (@Snode VarOrder.T (unit p) (@Emux VarOrder.T (ref (uctl p)) (@Econst VarOrder.T (Fuint 2) [::true;true]) (ref (ubase p)))) ltac:(do 1 right;by left))) Logic.eq_refl.
 unfold ref,zero in E0. unfold ref in E1.
 rewrite value_mux !value_ref value_literal in E0.
 rewrite value_mux !value_ref value_literal in E1.
 cbn [L.type_of_fexpr] in E0,E1. rewrite TU in E1. rewrite TK in E0.
 change (Store.acc (unit p) s = C.fit (Fuint 3)
  (if ~~is_zero (Store.acc (uctl p) s) then [::true;true;false] else zext 0 (Store.acc (ubase p) s))) in E1.
 change (Store.acc (kind p) s = C.fit (Fuint 4)
  (if ~~is_zero (Store.acc (kctl p) s) then zeros 4 else zext 0 (Store.acc (kbase p) s))) in E0.
 have Unit:Store.acc (unit p) s = from_nat 3 1.
 { rewrite (unit_value snap) in OpUnit.
   change (C.fit (Fuint 3) (C.fit (Fuint 3) (Store.acc (unit p) s)) = from_nat 3 1) in OpUnit.
   rewrite E1 !fitted_twice in OpUnit. exact (Logic.eq_trans E1 OpUnit). }
 have Sync:is_zero (Store.acc (uctl p) s)=true.
 { case Guard:(is_zero (Store.acc (uctl p) s));first reflexivity.
   rewrite E1 Guard in Unit. discriminate Unit. }
 have Normal:is_zero (Store.acc (fctl p) s)=true.
 { change (is_zero (Store.acc (CSRPortDecoderFault.CSRPortDecoderFault.fflag p) s)=true).
   rewrite -(CSRPortInverseOverride.CSRPortInverseOverride.twins snap p). exact Sync. }
 have Free:is_zero (Store.acc (kctl p) s)=true.
 { change (is_zero (Store.acc (kflag p) s)=true).
   rewrite (CSRPortNonzero.CSRPortNonzero.twins snap p). exact Normal. }
 by rewrite E0 Free.
Qed.
Theorem path p {c ph ss st t} (ref_snap:S.snapshot c ph ss st t) q:
 q \in MemoryLaneDecode.access ->
 is_zero (Store.acc q (C.current_values st))=false ->
 Store.acc 19145%num (C.current_values st)=low 32 (Store.acc (src p) s) ->
 C.fit (Fuint 3) (decoded FunctionalUnit p s)=from_nat 3 1 ->
 MemoryPayloadImmediate.path p (form q) s /\
 Store.acc (kind p) s=kind_bits (form q) /\
 extract 1 0 (Store.acc (src p) s)=lowpair (form q).
Proof.
 move=> In On Word LSU.
 have [k [K [Eq Match]]]:=MemoryLaneDecode.decoded ref_snap q ltac:(by rewrite mem_cat In) On.
 have T:=N.all_list_member _ _ _ _ (verified p) K.
 unfold checked in T. cbn zeta in T. rewrite -Eq In in T. cbn zeta in T. move/andP:T=>[/andP [Pieces /eqP Tag] Short].
 rewrite Word in Match.
 have Pair:=RFJointSignatureBits.field k 1 0 _ _ Logic.eq_refl Pieces Match.
 rewrite RFJointWBEncoding.field in Pair;last reflexivity.
 have /andP[/eqP W _]:=N.all_list_member _ _ _ _ (proj1 (proj2 MemoryLaneDecode.certificate)) K.
 have M:key k=low 64 (andB (Store.acc (src p) s) (mask64 k)):=RFJointWBMatch.lift _ _ _ W (eqP Match).
 have Len:size (mask64 k)=64 by rewrite /mask64 size_zext W.
 have E:CSRPortPriority.CSRPortPriority.equations choices phase s te (src p) (bottom p Kind) (program p Kind).
 { move=> d e I. exact (S.nodes snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.member _ _ _ I)). }
 have Sel:=RFLoadPattern.priority _ Len choices phase _ te (src p) (bottom p Kind)
   (wire snap _ _ (wires p)) (program p Kind) _ _ E M Tag.
 rewrite kind_root in Sel.
 have Kd:Store.acc (kind p) s=kind_bits (form q).
 { rewrite (open_kind p LSU) Sel. by destruct (form q). }
 split;last exact (conj Kd Pair). split.
 - unfold lowpair in Pair.
   have Mode:=MemoryPayloadControl.mode_actual snap p _ _ Pair.
   rewrite /RFJointPacket.branch Mode. by destruct (form q).
 case B:(small (form q)) in Short |- *.
 - move/orP:Short=>[/eqP Normal|/and3P[/eqP Last /eqP L /eqP R]].
   + exact (MemoryPayloadTable.selected snap p _ _ _ Len M Normal).
   rewrite L R in M. rewrite Last. exact (MemoryPayloadFooter.immediate snap p M).
 change (Store.acc (kind p) s=MemoryPayloadControl.value (form q)).
 rewrite Kd. by destruct (form q);try discriminate B.
Qed.
End Issue.
Print Assumptions path.
End MemoryPayloadKind.
