From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require IBFCarryPCOwnerHistory IBFExtraTwoInverseStep IBFIdleOddNoValid DUTIBFControlFields DUTIBFAlignedWords DUTFrontendPipelineBits ReferenceImmediateMuxSemantics.
Module IMCWaitingEncodingSourceControls.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_9773;lo_module_0_stmt_9774;lo_module_0_stmt_9775;lo_module_0_stmt_9776;lo_module_0_stmt_9777;lo_module_0_stmt_9778;lo_module_0_stmt_9779;lo_module_0_stmt_9780;lo_module_0_stmt_9781;lo_module_0_stmt_9782;lo_module_0_stmt_9783;lo_module_0_stmt_9848;lo_module_0_stmt_9866;lo_module_0_stmt_9891;lo_module_0_stmt_9897].
Definition frontier(e0 e1 e2 c b0 b1 b2 b3 iv:bool) :=[::(51406%num,(Fuint 3,[::e0;e1;e2]));(51324%num,(Fuint 1,[::c]));(46500%num,(Fuint 4,[::b0;b1;b2;b3]));(46570%num,(Fuint 1,[::iv]))].
Definition can_save e0 e1 e2 c iv:=(([::e0;e1;e2]==from_nat 3 6)&& ~~c)&&iv.
Inductive arm:=IdleJump|IdleNormal|ExtraJump|ExtraNormal.
Definition target arm:=match arm with IdleJump=>51419%num|IdleNormal=>51424%num|ExtraJump=>51391%num|ExtraNormal=>51397%num end.
Definition expected arm e0 e1 e2 c b2 iv :=can_save e0 e1 e2 c iv &&match arm with IdleJump|ExtraJump=>b2|_=> ~~b2 end.
Lemma certificate arm e0 e1 e2 c b0 b1 b2 b3 iv:
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target(target arm)(Fuint 1)[::expected arm e0 e1 e2 c b2 iv](ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier e0 e1 e2 c b0 b1 b2 b3 iv)nodes)=true.
Proof. destruct arm,e0,e1,e2,c,iv,b2;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem equations{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof. unfold nodes.
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,45)_ _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,46)_ _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,47)_ _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,48)_ _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,49)_ _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,50)_ _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,51)_ _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,52)_ _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,53)_ _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,54)_ _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,55)_ _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,120)_ _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,10)_ _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,35)_ _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,41)_ _ Logic.eq_refl Logic.eq_refl).
 constructor.
Qed.
Theorem actual_fact{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)arm e0 e1 e2 c b0 b1 b2 b3 iv:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier e0 e1 e2 c b0 b1 b2 b3 iv) ->
 Store.acc(target arm)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::expected arm e0 e1 e2 c b2 iv].
Proof. move=>Front. exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ nodes _ _ _ choices phase[::]_ _ Front(equations view)(certificate arm e0 e1 e2 c b0 b1 b2 b3 iv))). Qed.
Theorem overwrite_fields{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(ActualRegisterLane.ActualRegisterLane.lane_store view)=true ->
 Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 6 /\Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Saved.
 have ET:=DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto).
 have EW:=IBFExtraTwoInverseStep.IBFExtraTwoInverseStep.node_size view 51406%num _ (75,115)3 Logic.eq_refl Logic.eq_refl ET.
 have[e0[e1[e2 EWord]]]:exists e0 e1 e2,Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::e0;e1;e2].
 { destruct(Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view))as[|e0[|e1[|e2[|bad tail]]]];cbn in EW;try discriminate EW. by exists e0,e1,e2. }
 have[CT _]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)51324%num _ Logic.eq_refl Logic.eq_refl.
 change(TE.vtyp 51324%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in CT.
 have CW:=IBFExtraTwoInverseStep.IBFExtraTwoInverseStep.node_size view 51324%num _ (76,7)1 Logic.eq_refl Logic.eq_refl CT.
 have[c CWord]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ CW.
 have[iv Input]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 46570%num 46569%num ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have Branch:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46500%num 46499%num 4 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have BW:size(Store.acc 46500%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 4 by rewrite Branch ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[b0[b1[b2[b3 BWord]]]]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_four _ BW.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier e0 e1 e2 c b0 b1 b2 b3 iv).
 { unfold frontier. constructor;first exact(conj ET EWord). constructor;first exact(conj CT CWord).
 constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type view 46500%num(Fuint 4)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))BWord).
 constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type view 46570%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Input). constructor. }
 have G0:=actual_fact view IdleJump e0 e1 e2 c b0 b1 b2 b3 iv Front.
 have G1:=actual_fact view IdleNormal e0 e1 e2 c b0 b1 b2 b3 iv Front.
 have G2:=actual_fact view ExtraJump e0 e1 e2 c b0 b1 b2 b3 iv Front.
 have G3:=actual_fact view ExtraNormal e0 e1 e2 c b0 b1 b2 b3 iv Front.
 change(Store.acc 51419%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::can_save e0 e1 e2 c iv&&b2])in G0.
 change(Store.acc 51424%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::can_save e0 e1 e2 c iv&& ~~b2])in G1.
 change(Store.acc 51391%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::can_save e0 e1 e2 c iv&&b2])in G2.
 change(Store.acc 51397%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::can_save e0 e1 e2 c iv&& ~~b2])in G3.
 have Live:can_save e0 e1 e2 c iv=true.
 { case Active:(can_save e0 e1 e2 c iv);first reflexivity.
 rewrite Active /= in G0,G1,G2,G3.
 unfold IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite in Saved. rewrite G0 G1 G2 G3 /= in Saved.
 case:(is_zero(Store.acc 51345%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Saved;rewrite ?andbF in Saved;discriminate Saved. }
 unfold can_save in Live. move/andP:Live=>[/andP[/eqP Off NotC] IV].
 split;first by rewrite EWord Off.
 have CFalse:c=false by destruct c;[discriminate NotC|reflexivity]. by rewrite CWord CFalse.
Qed.
End IMCWaitingEncodingSourceControls.
