From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require FetchRequestHandshakeControl FetchDirectModeComplement.
Module FetchDirectAcceptedCacheCapture.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids TE.vtyp.
Ltac field:=apply NutProof.FetchRequestHandshakeControl.FetchRequestHandshakeControl.field_type;cbn[NutProof.FetchRequestHandshakeControl.FetchRequestHandshakeControl.fields List.In];tauto.
Ltac pending:=apply NutProof.FetchRequestHandshakeControl.FetchRequestHandshakeControl.control_equation_pending;cbn[NutProof.FetchRequestHandshakeControl.FetchRequestHandshakeControl.control_equation_statements List.In];tauto.
Theorem actual_controls_with_mask {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 exists a b c d e f,
 Store.acc 5847%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::f] /\
 Store.acc 5851%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::e] /\
 Store.acc 5860%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::b&&c] /\
 Store.acc 5630%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a&&(if f then false else if e then b else d)] /\
 Store.acc 46593%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::if e then a else c] /\
 Store.acc 46719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::b].
Proof.
 have[a W187]:=NutProof.DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 187%num 5597%num ltac:(pending)ltac:(field).
 have[b W204]:=NutProof.DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 204%num 203%num ltac:(pending)ltac:(field).
 have[c W5858]:=NutProof.DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 5858%num 6027%num ltac:(pending)ltac:(field).
 have[d W5859]:=NutProof.DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 5859%num 6026%num ltac:(pending)ltac:(field).
 have[g W156]:=NutProof.DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 156%num 155%num ltac:(pending)ltac:(field).
 have[e W5851]:=NutProof.DUTFrontendPipelineBits.DUTFrontendPipelineBits.node_bit view 5851%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5845%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(pending)ltac:(field).
 have[f W5847]:=NutProof.DUTFrontendPipelineBits.DUTFrontendPipelineBits.node_bit view 5847%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5842%num)) (@Eref VarOrder.T (5845%num))) ltac:(pending)ltac:(field).
 have W188:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 188%num 187%num 1 ltac:(pending)ltac:(field).
 rewrite W187 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /= in W188.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.FetchRequestHandshakeControl.FetchRequestHandshakeControl.frontier a b c d e f g).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,NutProof.FetchRequestHandshakeControl.FetchRequestHandshakeControl.frontier.
   constructor;[split;[field|exact W187]|].
   constructor;[split;[field|exact W204]|].
   constructor;[split;[field|exact W5858]|].
   constructor;[split;[field|exact W5859]|].
   constructor;[split;[field|exact W5851]|].
   constructor;[split;[field|exact W5847]|].
   constructor;[split;[field|exact W156]|].
   constructor;[split;[field|exact W188]|].
   constructor. }
 have Target:forall id word,List.In(id,(Fuint 1,word))(NutProof.FetchRequestHandshakeControl.FetchRequestHandshakeControl.targets a b c d e f g)->Store.acc id(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=word.
 { move=>id word Member.
   have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (NutProof.FetchRequestHandshakeControl.FetchRequestHandshakeControl.certificate a b c d e f g)Member.
   exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
     (NutProof.FetchRequestHandshakeControl.FetchRequestHandshakeControl.frontier a b c d e f g)NutProof.FetchRequestHandshakeControl.FetchRequestHandshakeControl.nodes id(Fuint 1)word choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Front(NutProof.FetchRequestHandshakeControl.FetchRequestHandshakeControl.equations view)Check)). }
 have V5860:=Target 5860%num[::b&&c]ltac:(cbn[NutProof.FetchRequestHandshakeControl.FetchRequestHandshakeControl.targets List.In];tauto).
 have V5802:=Target 5802%num[::if e then a else c]ltac:(cbn[NutProof.FetchRequestHandshakeControl.FetchRequestHandshakeControl.targets List.In];tauto).
 have V5797:=Target 5797%num[::if f then false else if e then b else d]ltac:(cbn[NutProof.FetchRequestHandshakeControl.FetchRequestHandshakeControl.targets List.In];tauto).
 have V5630:=Target 5630%num[::a&&g]ltac:(cbn[NutProof.FetchRequestHandshakeControl.FetchRequestHandshakeControl.targets List.In];tauto).
 have C156:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 156%num 155%num 1 ltac:(pending)ltac:(field).
 have C155:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 155%num 5797%num 1 ltac:(pending)ltac:(field).
 rewrite C155 V5797 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /= in C156.
 rewrite W156 in C156. have G:g=(if f then false else if e then b else d) by inversion C156.
 have C46593:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46593%num 1342%num 1 ltac:(pending)ltac:(field).
 have C1342:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1342%num 1341%num 1 ltac:(pending)ltac:(field).
 have C1341:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1341%num 5802%num 1 ltac:(pending)ltac:(field).
 have C204:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 204%num 203%num 1 ltac:(pending)ltac:(field).
 have C203:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 203%num 46719%num 1 ltac:(pending)ltac:(field).
 have Ready:Store.acc 46719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::b].
 { rewrite C203 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in C204.
   (* The sink46719 itself is a width-one connected value. *)
   have[ready ReadyWord]:=NutProof.DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 46719%num 46588%num ltac:(pending)ltac:(field).
   rewrite ReadyWord NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /= W204 in C204.
   have Equal:b=ready by inversion C204. by rewrite ReadyWord -Equal. }
 exists a,b,c,d,e,f. split;first exact W5847. split;first exact W5851. split;first exact V5860.
 split;first by rewrite V5630 G.
 split;last exact Ready.
 by rewrite C46593 C1342 C1341 V5802 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /=.
Qed.
Theorem actual_direct_accepted{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 5851%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 46593%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 46719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 5630%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Direct Valid Ready.
 have Complement:=FetchDirectModeComplement.FetchDirectModeComplement.actual_complement view Direct.
 have[a[b[c[d[e[f[Mask[Select[Relay[Cache[Input Output]]]]]]]]]]]:=actual_controls_with_mask view.
 rewrite Direct in Select. rewrite Complement in Mask. rewrite Valid in Input. rewrite Ready in Output.
 destruct e;last discriminate Select. destruct f;first discriminate Mask.
 destruct a;last discriminate Input. destruct b;last discriminate Output.
 exact Cache.
Qed.
Print Assumptions actual_direct_accepted.
End FetchDirectAcceptedCacheCapture.
