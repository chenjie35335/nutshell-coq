From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates ReferenceAddPathTypeMembers OriginalX0Assertion TypeFlowCertificates.
From NutProof Require ActualFlatEdgeView ActualRegisterLane X0TypeEnvironment X0ConnectionEquations ParameterizedRFTransitionCone ValueFlowCertificates MscratchWriteOwnerZero DUTMemoryZeroWriteOperandDecode DUTDecoderSourceFault.
From NutProof Require InterruptPayloadScalarBindings DUTQueuePacketWrite.
Module InterruptPayloadScalarCircuit.
Module B:=InterruptPayloadScalarBindings.InterruptPayloadScalarBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module F:=ValueFlowCertificates.ValueFlowCertificates.
Definition raw_field field:VarOrder.T:=nth 3355%num[::3355%num;3356%num;3357%num;3358%num;3359%num;3360%num;3361%num;3362%num;3363%num;3364%num;3365%num;3366%num]field.
Definition ex_field field:VarOrder.T:=nth 7612%num[::7612%num;7614%num;7616%num;7618%num;7620%num;7622%num;7624%num;7626%num;7628%num;7630%num;7632%num;7634%num]field.
Definition decoder_frontier:seq(VarOrder.T*(fgtyp*bits)):=[::(48349%num,(Fuint 12,zeros 12))].
Definition current_frontier:seq(VarOrder.T*(fgtyp*bits)):=[::(7612%num,(Fuint 1,[::false]));(7614%num,(Fuint 1,[::false]));(7616%num,(Fuint 1,[::false]));(7618%num,(Fuint 1,[::false]));(7620%num,(Fuint 1,[::false]));(7622%num,(Fuint 1,[::false]));(7624%num,(Fuint 1,[::false]));(7626%num,(Fuint 1,[::false]));(7628%num,(Fuint 1,[::false]));(7630%num,(Fuint 1,[::false]));(7632%num,(Fuint 1,[::false]));(7634%num,(Fuint 1,[::false]))].
Lemma decoder_certificate:all(fun field=>F.check_value_target(raw_field field)[::false](F.run_value_flow decoder_frontier B.decoder_nodes))(iota 0 12)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma current_certificate:F.check_value_target 42657%num[::false](F.run_value_flow current_frontier B.current_nodes)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque B.statements B.declared_fields B.node_fields.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma decoder_ready:is_zero(Store.acc 48349%num(L.lane_store view))=true ->F.frontier_facts(V.view_types view)(L.lane_store view)decoder_frontier.
Proof.
 move=>Zero.
 have Typ:=B.declared_type view 48349%num(Fuint 12)ltac:(cbn[B.declared_fields List.In];tauto).
 have Alias:=L.lane_reference_connection view 48349%num 46401%num 12 ltac:(apply B.statement_pending;cbn[B.statements List.In];tauto)Typ.
 have Width:size(Store.acc 48349%num(L.lane_store view)) = 12 by rewrite Alias P.fit_uint_low size_low.
 have Word:=is_zero_zeros Zero. rewrite Width in Word.
 constructor;[exact(conj Typ Word)|constructor].
Qed.
Theorem decoder_zero:is_zero(Store.acc 48349%num(L.lane_store view))=true ->forall field,field<12 ->Store.acc(raw_field field)(L.lane_store view)=[::false].
Proof.
 move=>Zero field Bound.
 have Member:List.In field(iota 0 12).
 { apply DUTQueuePacketWrite.DUTQueuePacketWrite.member_list. by rewrite mem_iota add0n leq0n Bound. }
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ decoder_certificate Member.
 exact(F.checked_value_target_sound decoder_frontier B.decoder_nodes(raw_field field)[::false]choices phase[::](V.view_types view)(L.lane_store view)(decoder_ready Zero)(B.decoder_equations view)Check).
Qed.
Lemma current_ready:(forall field,field<12 ->Store.acc(ex_field field)(L.lane_store view)=[::false]) ->F.frontier_facts(V.view_types view)(L.lane_store view)current_frontier.
Proof.
 move=>Zero. unfold current_frontier.
 constructor;first exact(conj(B.declared_type view 7612%num(Fuint 1)ltac:(cbn[B.declared_fields List.In];tauto))(Zero 0(erefl true))).
 constructor;first exact(conj(B.declared_type view 7614%num(Fuint 1)ltac:(cbn[B.declared_fields List.In];tauto))(Zero 1(erefl true))).
 constructor;first exact(conj(B.declared_type view 7616%num(Fuint 1)ltac:(cbn[B.declared_fields List.In];tauto))(Zero 2(erefl true))).
 constructor;first exact(conj(B.declared_type view 7618%num(Fuint 1)ltac:(cbn[B.declared_fields List.In];tauto))(Zero 3(erefl true))).
 constructor;first exact(conj(B.declared_type view 7620%num(Fuint 1)ltac:(cbn[B.declared_fields List.In];tauto))(Zero 4(erefl true))).
 constructor;first exact(conj(B.declared_type view 7622%num(Fuint 1)ltac:(cbn[B.declared_fields List.In];tauto))(Zero 5(erefl true))).
 constructor;first exact(conj(B.declared_type view 7624%num(Fuint 1)ltac:(cbn[B.declared_fields List.In];tauto))(Zero 6(erefl true))).
 constructor;first exact(conj(B.declared_type view 7626%num(Fuint 1)ltac:(cbn[B.declared_fields List.In];tauto))(Zero 7(erefl true))).
 constructor;first exact(conj(B.declared_type view 7628%num(Fuint 1)ltac:(cbn[B.declared_fields List.In];tauto))(Zero 8(erefl true))).
 constructor;first exact(conj(B.declared_type view 7630%num(Fuint 1)ltac:(cbn[B.declared_fields List.In];tauto))(Zero 9(erefl true))).
 constructor;first exact(conj(B.declared_type view 7632%num(Fuint 1)ltac:(cbn[B.declared_fields List.In];tauto))(Zero 10(erefl true))).
 constructor;first exact(conj(B.declared_type view 7634%num(Fuint 1)ltac:(cbn[B.declared_fields List.In];tauto))(Zero 11(erefl true))).
 constructor.
Qed.
Theorem raise_intr_zero:(forall field,field<12 ->Store.acc(ex_field field)(L.lane_store view)=[::false]) ->Store.acc 42657%num(L.lane_store view)=[::false].
Proof. move=>Zero. exact(F.checked_value_target_sound current_frontier B.current_nodes 42657%num[::false]choices phase[::](V.view_types view)(L.lane_store view)(current_ready Zero)(B.current_equations view)current_certificate). Qed.
Theorem source_fu_one_clear:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(L.lane_store view))=from_nat 3 1 ->is_zero(Store.acc 48349%num(L.lane_store view))=true.
Proof.
 move=>FU. have Fault:=DUTMemoryZeroWriteOperandDecode.DUTMemoryZeroWriteOperandDecode.lsu_input_no_fault view FU.
 rewrite(DUTDecoderSourceFault.DUTDecoderSourceFault.fault_clear_characterization view)in Fault.
 have /andP[/andP[Intr Page]Access]:=Fault. exact Intr.
Qed.
End Actual.
Print Assumptions decoder_zero.
Print Assumptions raise_intr_zero.
Print Assumptions source_fu_one_clear.
End InterruptPayloadScalarCircuit.
