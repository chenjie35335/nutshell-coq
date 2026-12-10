From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane CSRExceptionCaptureLegalBindings DUTClassBitPatternTags DUTDecodedInstructionSources BooleanNodeZero DUTQueuePacketWrite ValueFlowCertificates ValueFlowTypedTargets.
Module DUTLSUExceptionCaptureLegal.
Definition frontier tag := [::(49965%num,(Fuint 4,from_nat 4 tag))].
Definition class_test := [::lo_module_0_stmt_11672].
Lemma certificates : all(fun tag=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 49963%num (Fuint 1) [::false]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier tag) class_test))(iota 1 15)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma certificate tag : tag < 16 -> tag != 0 ->
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 49963%num (Fuint 1) [::false]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier tag) class_test)=true.
Proof.
 move=>Bound Nonzero.
 have Member:List.In tag(iota 1 15).
 { apply DUTQueuePacketWrite.DUTQueuePacketWrite.member_list.
   rewrite mem_iota. apply/andP;split;last exact Bound.
   change (0 < tag). by rewrite lt0n Nonzero. }
 exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ certificates Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Theorem actual_nonzero_class_clear {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) tag :
 tag < 16 -> tag != 0 ->
 DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false (ActualRegisterLane.ActualRegisterLane.lane_store view)=tag ->
 Store.acc 49924%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Bound Nonzero Class.
 have Value:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false.
 change (Store.acc 49965%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 (DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false (ActualRegisterLane.ActualRegisterLane.lane_store view))) in Value.
 rewrite Class in Value.
 have Head:=DUTClassBitPatternTags.DUTClassBitPatternTags.head_type view false.
 change (TE.vtyp 50658%num (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4) in Head.
 have EClass:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 49965%num (@Emux VarOrder.T (@Eref VarOrder.T 50659%num) (@Econst VarOrder.T (Fuint 1)[::false]) (@Eref VarOrder.T 50658%num)) ltac:(apply CSRExceptionCaptureLegalBindings.CSRExceptionCaptureLegalBindings.pending;unfold CSRExceptionCaptureLegalBindings.CSRExceptionCaptureLegalBindings.statements;do 0 right;left;reflexivity).
 have TClass:=proj1 EClass. cbn [LoFirrtl.type_of_fexpr] in TClass. rewrite Head in TClass.
 change (TE.vtyp 49965%num (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4) in TClass.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view) (frontier tag).
 { constructor;first exact(conj TClass Value). constructor. }
 have E63:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 49963%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T 49965%num) (@Econst VarOrder.T(Fuint 1)[::false])) ltac:(apply CSRExceptionCaptureLegalBindings.CSRExceptionCaptureLegalBindings.pending;unfold CSRExceptionCaptureLegalBindings.CSRExceptionCaptureLegalBindings.statements;do 1 right;left;reflexivity).
 have Equations:List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)) class_test.
 { constructor;first exact E63. constructor. }
 have [T63 Zero]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Front Equations (certificate tag Bound Nonzero).
 have E62:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 49962%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T 49964%num) (@Econst VarOrder.T(Fuint 1)[::false])) ltac:(apply CSRExceptionCaptureLegalBindings.CSRExceptionCaptureLegalBindings.pending;unfold CSRExceptionCaptureLegalBindings.CSRExceptionCaptureLegalBindings.statements;do 2 right;left;reflexivity).
 have T62:=proj1 E62.
 change (TE.vtyp 49962%num (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T62.
 have E61:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 49961%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 49963%num) (@Eref VarOrder.T 49962%num)) ltac:(apply CSRExceptionCaptureLegalBindings.CSRExceptionCaptureLegalBindings.pending;unfold CSRExceptionCaptureLegalBindings.CSRExceptionCaptureLegalBindings.statements;do 3 right;left;reflexivity).
 have Z61:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] _ _ 49961%num 49963%num 49962%num T63 T62 (or_introl Zero) E61.
 have T61:=proj1 E61. cbn [LoFirrtl.type_of_fexpr] in T61. rewrite T63 T62 in T61.
 change (TE.vtyp 49961%num (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T61.
 have TInput:=CSRExceptionCaptureLegalBindings.CSRExceptionCaptureLegalBindings.field_type view 48391%num (Fuint 1) (or_introl (erefl _)).
 exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] _ _ 49924%num 49961%num 48391%num T61 TInput (or_introl Z61) (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ ltac:(apply CSRExceptionCaptureLegalBindings.CSRExceptionCaptureLegalBindings.pending;unfold CSRExceptionCaptureLegalBindings.CSRExceptionCaptureLegalBindings.statements;do 4 right;left;reflexivity))).
Qed.
Print Assumptions actual_nonzero_class_clear.
End DUTLSUExceptionCaptureLegal.
