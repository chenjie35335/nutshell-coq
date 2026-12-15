From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoTypedNodeWidth.
From NutProof Require ReferenceNarrowLoadDataShape ReferenceMemoryOrdinaryLoadsAddressTypes ReferenceMemoryAddressArithmetic ReferenceMemoryAddressStoreDouble ReferenceMemoryLDGuardExclusion ReferenceBitwiseGuardExclusionBindings.
From NutProof Require ReferenceMemoryLBImmediate ReferenceMemoryLBGuardExclusion ReferenceMemoryLHImmediate ReferenceMemoryLHGuardExclusion ReferenceMemoryLWImmediate ReferenceMemoryLWGuardExclusion ReferenceMemoryLBUImmediate ReferenceMemoryLBUGuardExclusion ReferenceMemoryLHUImmediate ReferenceMemoryLHUGuardExclusion ReferenceMemoryLWUImmediate ReferenceMemoryLWUGuardExclusion.
Module ReferenceNarrowLoadOperandSum.













Definition row(k:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind):=match k with
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedByte=>NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32400
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedHalf=>NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32041
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord=>NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31682
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedByte=>NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31377
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedHalf=>NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31021
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedWord=>NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28704
end.
Definition guard k:=NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id(row k).
Lemma code_bound k:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.code k<7.
Proof. destruct k;reflexivity. Qed.
Lemma row_member k:List.In(row k)NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Proof. destruct k.
 - exact ReferenceMemoryLBGuardExclusion.ReferenceMemoryLBGuardExclusion.selected_member.
 - exact ReferenceMemoryLHGuardExclusion.ReferenceMemoryLHGuardExclusion.selected_member.
 - exact ReferenceMemoryLWGuardExclusion.ReferenceMemoryLWGuardExclusion.selected_member.
 - exact ReferenceMemoryLBUGuardExclusion.ReferenceMemoryLBUGuardExclusion.selected_member.
 - exact ReferenceMemoryLHUGuardExclusion.ReferenceMemoryLHUGuardExclusion.selected_member.
 - exact ReferenceMemoryLWUGuardExclusion.ReferenceMemoryLWUGuardExclusion.selected_member.
Qed.
Lemma row_mask k:NutProof.ReferenceMemoryLDGuardExclusion.ReferenceMemoryLDGuardExclusion.mask32(row k)=MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.mask.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma row_literal k:NutProof.ReferenceMemoryLDGuardExclusion.ReferenceMemoryLDGuardExclusion.literal32(row k)=MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.literal(NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.code k).
Proof. destruct k;vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view.
Theorem selected_pattern k:
 is_zero(Store.acc(guard k)store)=false ->MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern(NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.code k)(Store.acc 14936%num store).
Proof. move=>Active. have Pattern:=NutProof.ReferenceMemoryLDGuardExclusion.ReferenceMemoryLDGuardExclusion.selected_pattern(row k)view(row_member k)Active. by rewrite row_mask row_literal in Pattern. Qed.
Theorem actual_immediate k:
 is_zero(Store.acc(guard k)store)=false ->is_zero(Store.acc 9772%num store)=false ->
 Store.acc 23896%num store=NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i(Store.acc 14936%num store).
Proof. destruct k;move=>Active Checker.
 - exact(ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.actual_lb_immediate view Active Checker).
 - exact(ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.actual_lh_immediate view Active Checker).
 - exact(ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.actual_lw_immediate view Active Checker).
 - exact(ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.actual_lbu_immediate view Active Checker).
 - exact(ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.actual_lhu_immediate view Active Checker).
 - exact(ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.actual_lwu_immediate view Active Checker).
Qed.
Theorem actual_sum k:
 Store.acc(NutProof.ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.address k)store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(LoFirrtl.addB_ext(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num store))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23896%num store))).
Proof. destruct k.
 - have NL:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1486 32738%num (@Eref VarOrder.T (20102%num)) erefl erefl.
   have NA:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1487 32737%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (32738%num)) (@Eref VarOrder.T (23896%num))) erefl erefl.
   have NS:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1488 32548%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (32737%num))) erefl erefl.
   have NR:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 739 23896%num (@Eref VarOrder.T (39351%num)) erefl erefl.
   have TL:=NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.node64 view 32738%num ltac:(cbn[NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.targets64 List.In];tauto).
   have TR:=NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.node64 view 23896%num ltac:(cbn[NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.targets64 List.In];tauto).
   have SL:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 32738%num _ 64 NL TL.
   have SR:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 23896%num _ 64 NR TR.
   have Left:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 32738%num 20102%num (NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 20102%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))NL.
   have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 32737%num 32548%num 32738%num 23896%num NA NS TL TR SL SR.
   change(Store.acc 32548%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(LoFirrtl.addB_ext(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num store))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23896%num store)))).
   by rewrite Sum Left(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ SR).
 - have NL:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1464 32395%num (@Eref VarOrder.T (20102%num)) erefl erefl.
   have NA:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1465 32394%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (32395%num)) (@Eref VarOrder.T (23896%num))) erefl erefl.
   have NS:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1466 32205%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (32394%num))) erefl erefl.
   have NR:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 739 23896%num (@Eref VarOrder.T (39351%num)) erefl erefl.
   have TL:=NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.node64 view 32395%num ltac:(cbn[NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.targets64 List.In];tauto).
   have TR:=NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.node64 view 23896%num ltac:(cbn[NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.targets64 List.In];tauto).
   have SL:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 32395%num _ 64 NL TL.
   have SR:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 23896%num _ 64 NR TR.
   have Left:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 32395%num 20102%num (NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 20102%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))NL.
   have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 32394%num 32205%num 32395%num 23896%num NA NS TL TR SL SR.
   change(Store.acc 32205%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(LoFirrtl.addB_ext(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num store))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23896%num store)))).
   by rewrite Sum Left(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ SR).
 - have NL:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1442 32036%num (@Eref VarOrder.T (20102%num)) erefl erefl.
   have NA:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1443 32035%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (32036%num)) (@Eref VarOrder.T (23896%num))) erefl erefl.
   have NS:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1444 31846%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (32035%num))) erefl erefl.
   have NR:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 739 23896%num (@Eref VarOrder.T (39351%num)) erefl erefl.
   have TL:=NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.node64 view 32036%num ltac:(cbn[NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.targets64 List.In];tauto).
   have TR:=NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.node64 view 23896%num ltac:(cbn[NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.targets64 List.In];tauto).
   have SL:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 32036%num _ 64 NL TL.
   have SR:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 23896%num _ 64 NR TR.
   have Left:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 32036%num 20102%num (NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 20102%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))NL.
   have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 32035%num 31846%num 32036%num 23896%num NA NS TL TR SL SR.
   change(Store.acc 31846%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(LoFirrtl.addB_ext(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num store))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23896%num store)))).
   by rewrite Sum Left(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ SR).
 - have NL:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1420 31676%num (@Eref VarOrder.T (20102%num)) erefl erefl.
   have NA:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1421 31675%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (31676%num)) (@Eref VarOrder.T (23896%num))) erefl erefl.
   have NS:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1422 31486%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (31675%num))) erefl erefl.
   have NR:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 739 23896%num (@Eref VarOrder.T (39351%num)) erefl erefl.
   have TL:=NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.node64 view 31676%num ltac:(cbn[NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.targets64 List.In];tauto).
   have TR:=NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.node64 view 23896%num ltac:(cbn[NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.targets64 List.In];tauto).
   have SL:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 31676%num _ 64 NL TL.
   have SR:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 23896%num _ 64 NR TR.
   have Left:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 31676%num 20102%num (NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 20102%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))NL.
   have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 31675%num 31486%num 31676%num 23896%num NA NS TL TR SL SR.
   change(Store.acc 31486%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(LoFirrtl.addB_ext(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num store))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23896%num store)))).
   by rewrite Sum Left(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ SR).
 - have NL:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1398 31372%num (@Eref VarOrder.T (20102%num)) erefl erefl.
   have NA:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1399 31371%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (31372%num)) (@Eref VarOrder.T (23896%num))) erefl erefl.
   have NS:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1400 31182%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (31371%num))) erefl erefl.
   have NR:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 739 23896%num (@Eref VarOrder.T (39351%num)) erefl erefl.
   have TL:=NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.node64 view 31372%num ltac:(cbn[NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.targets64 List.In];tauto).
   have TR:=NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.node64 view 23896%num ltac:(cbn[NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.targets64 List.In];tauto).
   have SL:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 31372%num _ 64 NL TL.
   have SR:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 23896%num _ 64 NR TR.
   have Left:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 31372%num 20102%num (NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 20102%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))NL.
   have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 31371%num 31182%num 31372%num 23896%num NA NS TL TR SL SR.
   change(Store.acc 31182%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(LoFirrtl.addB_ext(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num store))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23896%num store)))).
   by rewrite Sum Left(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ SR).
 - have NL:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1376 29055%num (@Eref VarOrder.T (20102%num)) erefl erefl.
   have NA:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1377 29054%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (29055%num)) (@Eref VarOrder.T (23896%num))) erefl erefl.
   have NS:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1378 28865%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (29054%num))) erefl erefl.
   have NR:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 739 23896%num (@Eref VarOrder.T (39351%num)) erefl erefl.
   have TL:=NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.node64 view 29055%num ltac:(cbn[NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.targets64 List.In];tauto).
   have TR:=NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.node64 view 23896%num ltac:(cbn[NutProof.ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.targets64 List.In];tauto).
   have SL:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 29055%num _ 64 NL TL.
   have SR:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 23896%num _ 64 NR TR.
   have Left:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 29055%num 20102%num (NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 20102%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))NL.
   have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 29054%num 28865%num 29055%num 23896%num NA NS TL TR SL SR.
   change(Store.acc 28865%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(LoFirrtl.addB_ext(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num store))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23896%num store)))).
   by rewrite Sum Left(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ SR).
Qed.
End Actual.
Print Assumptions selected_pattern.
Print Assumptions actual_immediate.
Print Assumptions actual_sum.
End ReferenceNarrowLoadOperandSum.
