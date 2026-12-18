From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CSRZero CSRPortData CSRPortWindow CSRPortCursorBase CSRPortResetWarm
 RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow.
From NutFixed Require LatestVisibleWrite LatestBoolSources.
From NutFixed Require Import RFPortJointIRQVisible CSRPortArithmetic CSRPortALU
 CSRPortData CSRPortWindow CSRPortReserved CSRPortIRQMasks CSRPortIRQPolicy CSRPortIRQIntent CSRPortDecode.

From NutFixed Require Import RFPortJointIRQRules RFPortJointScoreBits.
From NutFixed Require Import RFPortJointIRQStep RFPortJointPC CSRPortModeTime CSRPortOpcode CSRPortIRQRoute CSRPortTransactionSlim CSRPortRS1Prior CSRPortWritePolicy.
From NutFixed Require Import CSRPortActiveState CSRPortResetWarm RFPortJointActive EventPortCommit.
From NutFixed Require Import RFPortJointIRQInduction FixedCSRReadPorts FixedCSRXLen CSRPortPlainFrame CSRPortLegalBits.
From NutFixed Require Import CSRPortPermission CSRPortPlainEnable CSRPortIssueEnable CSRPortThreeView.
Module RFJointIRQDispatch.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 LoRunPrefixSamples.LoRunPrefixSamples ProtocolRun
 CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode CSRPortALU.CSRPortALU
 RFJointIRQLedger RFJointIRQRules RFJointIRQOperands RFJointIRQPrior RFJointIRQStep RFJointIRQInduction.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation asks:=CSRPortLegalBits.CSRPortLegalBits.requests_write.
Local Notation readport:=FixedCSRReadPorts.FixedCSRReadPorts.result.
Lemma zero_request f y i old :
 i<64 ->
 (Store.acc 26367%num y=zeros 5 -> Store.acc 30773%num y=zeros 64) ->
 (forall k,bit i (Store.acc (readport k) y)=old) ->
 asks f y=false -> requested i (drive f y)=old.
Proof.
 move=> N Zero Prior.
 have E:expand (zeros 5)=zeros 64 by vm_compute.
 have Z:bit i (zeros 64)=false by exact (reset_zero i).
 have W:i<size (zeros 64) by exact N.
 have D:(Store.acc 26367%num y != zeros 5) = false -> Store.acc 26367%num y=zeros 5.
 { move=> H. apply/eqP. exact (negbFE H). }
 destruct f;try discriminate.
 - move=> /D X.
   change ((bit i (Store.acc 45407%num y) || bit i (Store.acc 30773%num y)) || false || false || false || false=old).
   rewrite (Zero X) Z !orbF. exact (Prior FixedCSRReadPorts.FixedCSRReadPorts.SourceRS).
 - move=> /D X.
   change ((bit i (Store.acc 46612%num y) && ((i<size (Store.acc 30773%num y)) && ~~bit i (Store.acc 30773%num y))) || false || false || false=old).
   rewrite (Zero X) Z W !orbF andbT. exact (Prior FixedCSRReadPorts.FixedCSRReadPorts.SourceRC).
 - move=> /D X.
   change ((bit i (Store.acc 47823%num y) || bit i (expand (Store.acc 26367%num y))) || false=old).
   rewrite X E Z !orbF. exact (Prior FixedCSRReadPorts.FixedCSRReadPorts.SourceRSI).
 move=> /D X.
 change (bit i (Store.acc 49028%num y) && ((i<size (expand (Store.acc 26367%num y))) && ~~bit i (expand (Store.acc 26367%num y)))=old).
 rewrite X E Z W andbT. exact (Prior FixedCSRReadPorts.FixedCSRReadPorts.SourceRCI).
Qed.
Section Window.
Context {choices inputs result init start xs final rest y w x past}
 (Run:generated_lo_run choices inputs=Some result)
 (Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start)
 (At:samples inputs=xs++rest)
 (Log:RFObservation.logged choices start xs final (y::w::x::past)).
Lemma equal_or_idle b sup i f :
 i<64 -> selected b sup i ->
 Store.acc 19671%num y=addr b sup -> FixedCSRXLen.FixedCSRXLen.rv64 y ->
 CSRPortPlainFrame.CSRPortPlainFrame.frame x y ->
 CSRPortIRQRoute.CSRPortIRQRoute.writing x=true ->
 CSRPortWritePolicy.CSRPortWritePolicy.permit f y=asks f y ->
 covered b i (w::x::past) ->
 remains (first (dport b i) past) (requested i (drive f y))
  (CSRPortIRQRoute.CSRPortIRQRoute.writing x) (CSRPortWritePolicy.CSRPortWritePolicy.permit f y).
Proof.
 move=> N Sel Addr Mode [_ [_ [_ [_ [_ [_ [_ [Z _]]]]]]]] Fired Permit Short.
 rewrite Fired Permit. case Ask:(asks f y);first by left.
 right. refine (zero_request _ _ _ _ N Z _ Ask).
 move=> k. rewrite (reported_old Init Log b sup k Addr Mode)
  (proj2 (projections _ _ _ _ N Sel)) /bit (ref_bit _ _ _ N).
 exact (Logic.eq_sym (shifted Run At Log b i Short)).
Qed.
End Window.
Definition number (b sup:bool):=if b then (if sup then 324 else 836) else if sup then 260 else 772.
Lemma addresses b sup:
 addr b sup=from_nat 12 (number b sup) /\
 CSRPortPermission.CSRPortPermission.writable (number b sup) /\
 CSRPortPlainEnable.CSRPortPlainEnable.ordinary (number b sup).
Proof. destruct b,sup;repeat split;vm_compute;reflexivity. Qed.
Section Ordinary.
Context {choices inputs result init start xs final rest y w x past}
 (Run:generated_lo_run choices inputs=Some result)
 (Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start)
 (At:samples inputs=xs++rest)
 (Log:RFObservation.logged choices start xs final (y::w::x::past)).
Theorem accepted accept b sup i f :
 i<64 -> selected b sup i ->
 CSRPortTransactionSlim.CSRPortTransactionSlim.fetched f y ->
 CSRPortTransactionSlim.CSRPortTransactionSlim.packet f x ->
 Store.acc 19671%num y=addr b sup -> FixedCSRXLen.FixedCSRXLen.rv64 y ->
 CSRPortPlainFrame.CSRPortPlainFrame.frame x y ->
 CSRPortLegalBits.CSRPortLegalBits.privilege_prior x y ->
 CSRPortLegalBits.CSRPortLegalBits.denied y=false ->
 CSRPortRS1Prior.CSRPortRS1Prior.earlier accept (y::w::x::past) ->
 @source_window y w x past f ->
 covered b i (w::x::past) -> routed accept b i y w x past.
Proof.
 move=> N Sel Fetch Packet Addr Mode Frame Priv Ok GPR Src Short.
 right. exists sup,f. refine (conj Fetch (conj Packet (conj Addr (conj Mode
   (conj GPR (conj Src (conj Sel _))))))).
 refine (equal_or_idle Run Init At Log _ _ _ _ N Sel Addr Mode Frame _ _ Short).
 - have [p [st [a [u [Before [Y [_ EvY]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   have [q [t [j [m [Prior [W _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
   have [z [r [k [v [Tail [X [_ EvX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Prior.
   have FY:=Fetch. rewrite Y in FY.
   have [_ [A _]]:=CSRPortTransactionSlim.CSRPortTransactionSlim.align v m u f (actions u EvY) FY.
   have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
   have [Root [_ Op]]:=CSRPortThreeView.CSRPortThreeView.ports Snap.
   have [En _]:=CSRPortIssueEnable.CSRPortIssueEnable.strobes Snap.
   change (Store.acc 76037%num (lane_store v)=C.fit (Fuint 7) (Store.acc 8366%num (lane_store v))) in Op.
   fold (lane_store v) in Root, En. rewrite -X in Root Op En. rewrite -Y -X in A.
   have [Right Func]:=Packet.
   have [Num [_ Ord]]:=addresses b sup.
   have D:Store.acc 78898%num x=from_nat 12 (number b sup).
   { by rewrite Root Right CSRPortTransactionSlim.CSRPortTransactionSlim.projected -A Addr Num. }
   have Tag:Store.acc 76037%num x=from_nat 7 (f3 f) by rewrite Op Func;destruct f.
   have [V [Flush [Reset [Unit [Width _]]]]]:=Frame.
   have Legal:CSRPortPlainEnable.CSRPortPlainEnable.privileged x (number b sup).
   { split;first exact Width. unfold CSRPortLegalBits.CSRPortLegalBits.privilege_prior in Priv.
     rewrite Priv -Num -Addr. exact Ok. }
   have Armed:=CSRPortPlainEnable.CSRPortPlainEnable.legal x _ f
     (conj V (conj Flush Reset)) Legal Ord Unit Tag D.
   have Data:=proj1 (actions v EvX). rewrite -X in Data.
   have Ctrl:Store.acc 79019%num x=CSRPortIssueEnable.CSRPortIssueEnable.control x by rewrite En Data.
   by rewrite /CSRPortIRQRoute.CSRPortIRQRoute.writing /CSRPortData.CSRPortData.active Reset Ctrl Armed.
 have [p [st [a [u [_ [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [Num [Write _]]:=addresses b sup.
 rewrite Y in Addr Ok |- *. rewrite Num in Addr.
 by rewrite (CSRPortPermission.CSRPortPermission.access (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) f _ Write Addr) Ok.
Qed.
End Ordinary.
Lemma supervisor_keeps b i x y f :
 i<64 -> common b i -> supervisor_write i=false ->
 CSRPortTransactionSlim.CSRPortTransactionSlim.fetched f y ->
 Store.acc 19671%num y=addr b true ->
 size (Store.acc 79019%num x)= 1 ->
 Store.acc 78923%num x=Store.acc 79019%num x ->
 Store.acc 78898%num x=Store.acc 19671%num y -> quiet b i y x.
Proof.
 move=> N G Keep Fetch A W M Same.
 have KeepBoth:forall r,local_bit i (CSRPortIRQPolicy.CSRPortIRQPolicy.Access (kind b true) r)=None /\
                        checked_bit i (CSRPortIRQPolicy.CSRPortIRQPolicy.Access (kind b true) r)=None.
 { move=> r. have K:member b (Some (CSRPortIRQPolicy.CSRPortIRQPolicy.Access (kind b true) r)).
   { right. exists r. by left. }
   have [D R0]:=normalized b _ _ N G K.
   by rewrite D R0 /RFJointIRQOperands.operand /kind /supervisor_rule Keep. }
 unfold quiet. rewrite (dut_route _ _ _ _ W M Same A) (ref_route _ _ _ _ Fetch A).
 split.
 - case:(CSRPortIRQRoute.CSRPortIRQRoute.writing x);last reflexivity. exact (proj1 (KeepBoth _)).
 case:(CSRPortWritePolicy.CSRPortWritePolicy.permit f y);last reflexivity. exact (proj2 (KeepBoth _)).
Qed.
Theorem prefix_progress accept (Valid:NutFixed.RFPortJoint.RFJoint.proved accept) b i choices inputs result init start:
 generated_lo_run choices inputs=Some result ->
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 i<64 ->
 (forall xs final rest y w x past,RFObservation.logged choices start xs final (y::w::x::past) ->
   samples inputs=xs++rest -> covered b i (w::x::past) -> routed accept b i y w x past) ->
 forall stores xs final rest,RFObservation.logged choices start xs final stores ->
 samples inputs=xs++rest -> progress accept b i stores.
Proof.
 move=> Run Init N Window. elim=>[|y stores IH] xs final rest Log At;first exact Logic.I.
 destruct stores as [|w [|x past]];try exact Logic.I.
 have [p [prev [a [u [Earlier [_ [Y _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Split:samples inputs=p++a::rest by rewrite At Y cat_rcons.
 have Tail:=IH p prev (a::rest) Earlier Split.
 split;last exact Tail.
 exact (Window _ _ _ _ _ _ _ Log At
   (sound _ Valid _ _ _ _ _ _ _ Run Init N _ _ _ _ Earlier Split Tail)).
Qed.
End RFJointIRQDispatch.

Definition irq_dispatch_audit :=
 (@RFJointIRQDispatch.zero_request,
  @RFJointIRQDispatch.equal_or_idle,
  @RFJointIRQDispatch.addresses,
  @RFJointIRQDispatch.accepted,
  @RFJointIRQDispatch.supervisor_keeps,
  @RFJointIRQDispatch.prefix_progress).
Print Assumptions irq_dispatch_audit.
