From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts LoTypedNodeWidth.
From NutProof Require DUTFrontendOpcodeBindings DUTLSUMisalignmentStable ParameterizedRFTransitionCone ReferenceMemoryForwardValidAlignment OpcodeWordProjection ReferenceMemoryAddressLoadArithmetic LoTypedNodeWidth.
Module ReferenceLDAlignmentAddress.




Definition positions:seq nat:=[::24432;25252;25253;37015;37016;37017].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_24432;lo_module_0_stmt_25252;lo_module_0_stmt_25253;lo_module_0_stmt_37015;lo_module_0_stmt_37016;lo_module_0_stmt_37017].
Lemma selected_slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_bounds:all(fun i=>i<size lo_module_0_stmts)positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_filter:all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma member_pending st:List.In st statements ->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Full:=Member. rewrite -selected_slice in Full.
   apply(DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + move=>i In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_bounds In).
   + exact Full.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_filter Member).
Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.pending.
Ltac member:=apply member_pending;cbn[statements List.In];tauto.
Theorem actual_alignment_address_is_load_address {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 39346%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 28509%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have N39350:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 39350%num (@Eref VarOrder.T 20102%num) ltac:(member).
 have[T39350 E39350]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N39350 Logic.eq_refl.
 have N28699:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 28699%num (@Eref VarOrder.T 20102%num) ltac:(member).
 have[T28699 E28699]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N28699 Logic.eq_refl.
 have N39349:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 39349%num (@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 39350%num)(@Eref VarOrder.T 23896%num)) ltac:(member).
 have[T39349 E39349]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N39349 Logic.eq_refl.
 have N28698:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 28698%num (@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 28699%num)(@Eref VarOrder.T 23896%num)) ltac:(member).
 have[T28698 E28698]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N28698 Logic.eq_refl.
 have N39346:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 39346%num (@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 39349%num)) ltac:(member).
 have[T39346 E39346]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N39346 Logic.eq_refl.
 have N28509:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 28509%num (@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 28698%num)) ltac:(member).
 have[T28509 E28509]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N28509 Logic.eq_refl.
 have TBase:=ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 20102%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 have TRight:=ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 23896%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 cbn[LoFirrtl.type_of_fexpr]in T39350. rewrite TBase in T39350.
 have SLeft:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)39350%num _ 64 N39350 T39350.
 have N23896:=ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 739 23896%num(@Eref VarOrder.T 39351%num)Logic.eq_refl Logic.eq_refl.
 have SRight:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)23896%num _ 64 N23896 TRight.
 have Left:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)39350%num 20102%num TBase N39350.
 have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)39349%num 39346%num 39350%num 23896%num N39349 N39346 T39350 TRight SLeft SRight.
 rewrite Sum Left.
 have Reference:=ReferenceMemoryAddressLoadArithmetic.ReferenceMemoryAddressLoadArithmetic.bare_load_sum view.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ SRight)in Reference.
 symmetry. exact Reference.

Qed.
Theorem aligned_actual_load_address {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 3(Store.acc 28509%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 3 ->Store.acc 28449%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Aligned. apply(ReferenceMemoryForwardValidAlignment.ReferenceMemoryForwardValidAlignment.aligned_28449 view).
 rewrite actual_alignment_address_is_load_address OpcodeWordProjection.OpcodeWordProjection.extract_low_full. exact Aligned.
Qed.
End ReferenceLDAlignmentAddress.
Print Assumptions ReferenceLDAlignmentAddress.actual_alignment_address_is_load_address.
Print Assumptions ReferenceLDAlignmentAddress.aligned_actual_load_address.
