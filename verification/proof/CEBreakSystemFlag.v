From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRInstructionValidPortGate CSRInstructionValidBindings EffectiveWriteIntent CSROperand2AddressBindings CEBreakSystemFlagBindings ValueFlowCertificates ValueFlowTypedTargets.
Module CEBreakSystemFlag.
Definition frontier:seq(VarOrder.T*(fgtyp*bits)):=[::(43683%num,(Fuint 12,from_N 12 1));(41539%num,(Fuint 7,from_nat 7 0));(41494%num,(Fuint 1,[::false]));(41543%num,(Fuint 1,[::true]))].
Lemma certificate:ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 43311%num(Fuint 1)[::true](ValueFlowCertificates.ValueFlowCertificates.run_value_flow frontier CEBreakSystemFlagBindings.CEBreakSystemFlagBindings.statements)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids TE.vtyp.
Theorem actual_flag{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 43683%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_N 12 1 ->
 Store.acc 41539%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0 ->
 Store.acc 41494%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 41543%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 43311%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Address Function Flush Valid.
 have T41540:=CEBreakSystemFlagBindings.CEBreakSystemFlagBindings.field_type view 41540%num(Fuint 64)ltac:(cbn[CEBreakSystemFlagBindings.CEBreakSystemFlagBindings.fields List.In];tauto).
 have NAddress:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43683%num _ ltac:(apply CSROperand2AddressBindings.CSROperand2AddressBindings.pending;cbn[CSROperand2AddressBindings.CSROperand2AddressBindings.statements List.In];tauto).
 have TAddress:=proj1 NAddress. cbn[LoFirrtl.type_of_fexpr]in TAddress.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)frontier.
 { repeat constructor; first [exact TAddress|exact Address|exact Function|exact Flush|exact Valid|apply CEBreakSystemFlagBindings.CEBreakSystemFlagBindings.field_type;cbn[CEBreakSystemFlagBindings.CEBreakSystemFlagBindings.fields List.In];tauto]. }
 have Equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))CEBreakSystemFlagBindings.CEBreakSystemFlagBindings.statements.
 { constructor;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43699%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (43683%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) ltac:(apply CEBreakSystemFlagBindings.CEBreakSystemFlagBindings.pending;cbn[CEBreakSystemFlagBindings.CEBreakSystemFlagBindings.statements List.In];tauto)).
constructor;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43698%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41539%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(apply CEBreakSystemFlagBindings.CEBreakSystemFlagBindings.pending;cbn[CEBreakSystemFlagBindings.CEBreakSystemFlagBindings.statements List.In];tauto)).
constructor;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43697%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43699%num)) (@Eref VarOrder.T (43698%num))) ltac:(apply CEBreakSystemFlagBindings.CEBreakSystemFlagBindings.pending;cbn[CEBreakSystemFlagBindings.CEBreakSystemFlagBindings.statements List.In];tauto)).
constructor;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43696%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41494%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(apply CEBreakSystemFlagBindings.CEBreakSystemFlagBindings.pending;cbn[CEBreakSystemFlagBindings.CEBreakSystemFlagBindings.statements List.In];tauto)).
constructor;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43326%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43697%num)) (@Eref VarOrder.T (43696%num))) ltac:(apply CEBreakSystemFlagBindings.CEBreakSystemFlagBindings.pending;cbn[CEBreakSystemFlagBindings.CEBreakSystemFlagBindings.statements List.In];tauto)).
constructor;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43311%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41543%num)) (@Eref VarOrder.T (43326%num))) ltac:(apply CEBreakSystemFlagBindings.CEBreakSystemFlagBindings.pending;cbn[CEBreakSystemFlagBindings.CEBreakSystemFlagBindings.statements List.In];tauto)).
constructor. }
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::] _ _ Front Equations certificate)).
Qed.
Theorem active_unit3{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 41496%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 ->
 Store.acc 41543%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Active Unit.
 have[valid Valid]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 8009%num 7680%num ltac:(apply CSRInstructionValidBindings.CSRInstructionValidBindings.pending;cbn[CSRInstructionValidBindings.CSRInstructionValidBindings.statements List.In];tauto)ltac:(apply CSRInstructionValidBindings.CSRInstructionValidBindings.field_type;cbn[CSRInstructionValidBindings.CSRInstructionValidBindings.fields List.In];tauto).
 have[flush Flush]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 7951%num 7950%num ltac:(apply CSRInstructionValidBindings.CSRInstructionValidBindings.pending;cbn[CSRInstructionValidBindings.CSRInstructionValidBindings.statements List.In];tauto)ltac:(apply CSRInstructionValidBindings.CSRInstructionValidBindings.field_type;cbn[CSRInstructionValidBindings.CSRInstructionValidBindings.fields List.In];tauto).
 have EValid:=CSRInstructionValidPortGate.CSRInstructionValidPortGate.values view valid flush true true false Unit Valid Flush 41496%num[::valid&& ~~flush]ltac:(cbn[CSRInstructionValidPortGate.CSRInstructionValidPortGate.targets List.In];tauto).
 have ECSR:=CSRInstructionValidPortGate.CSRInstructionValidPortGate.values view valid flush true true false Unit Valid Flush 41543%num[::valid&& ~~flush]ltac:(cbn[CSRInstructionValidPortGate.CSRInstructionValidPortGate.targets List.In];tauto).
 rewrite EValid in Active. rewrite ECSR. destruct valid,flush;try discriminate Active;reflexivity.
Qed.
End CEBreakSystemFlag.
