From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CSRRegister ActualEdgeSnapshot.
Module ITLBMetadataRegisters.
Import ActualFlatEdgeView ActualRegisterLane.
Definition id (hi lo:bool):VarOrder.T:=if hi then(if lo then 5884%num else 5887%num)else(if lo then 5890%num else 5893%num).
Definition decl(hi lo:bool):nat:=if hi then(if lo then 96571 else 96570)else(if lo then 96569 else 96568).
Definition drive(hi lo:bool):nat:=if hi then(if lo then 96615 else 96614)else(if lo then 96613 else 96612).
Definition body(hi lo:bool):fexpr VarOrder.T:=@Emux VarOrder.T(@Eref VarOrder.T 5729%num)
 (@Eref VarOrder.T(if hi then(if lo then 5883%num else 5886%num)else(if lo then 5889%num else 5892%num)))
 (@Eref VarOrder.T(if hi then(if lo then 5882%num else 5885%num)else(if lo then 5888%num else 5891%num))).
Lemma binding hi lo:CSRRegister.CSRRegister.binding lo_module_0_stmts(id hi lo)121 5730%num(decl hi lo)(drive hi lo)(body hi lo).
Proof. destruct hi,lo; vm_compute; repeat split; reflexivity. Qed.
Lemma declaration_split hi lo:lo_module_0_stmts=take(decl hi lo)lo_module_0_stmts ++
 @Sreg VarOrder.T(LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register(id hi lo)121 5730%num)::drop(decl hi lo).+1 lo_module_0_stmts.
Proof. have[At[Bound _]]:=binding hi lo.
 rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound)At. reflexivity. Qed.
Lemma drive_split hi lo:lo_module_0_stmts=take(drive hi lo)lo_module_0_stmts ++
 @Sfcnct VarOrder.T(id hi lo)(body hi lo)::drop(drive hi lo).+1 lo_module_0_stmts.
Proof. have[_[_[At[Bound _]]]]:=binding hi lo.
 rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound)At. reflexivity. Qed.
Lemma pending_frame hi lo:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(id hi lo))nut_pending.
Proof. destruct hi,lo; rewrite /nut_pending -indexed_pending_exact; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Theorem next_driver hi lo {choices phase previous sample states}(view:edge_view choices phase previous sample states):
 exists word,LoFormalExpr.LoFormalExpr.formal_value choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody(id hi lo))(body hi lo)(lane_store view)(view_types view)=Some word /\
 Store.acc(id hi lo)(LoCircuit.LoCircuit.next_registers(view_state view))=LoCircuit.LoCircuit.fit(Fuint 121)word.
Proof.
 have[_[_[_[_[Member[Before[After Tail]]]]]]]:=binding hi lo.
 exact(lane_driver_value view(id hi lo)121 5730%num
 (take(decl hi lo)lo_module_0_stmts)(drop(decl hi lo).+1 lo_module_0_stmts)
 (take(drive hi lo)lo_module_0_stmts)(drop(drive hi lo).+1 lo_module_0_stmts)
 (body hi lo)(declaration_split hi lo)(drive_split hi lo)Member Before After Tail).
Qed.
Theorem carry hi lo {choices phase previous sample states}(view:edge_view choices phase previous sample states)old:
 LoCircuit.LoCircuit.state_at [::]previous=Some old ->
 Store.acc(id hi lo)(lane_store view)=Store.acc(id hi lo)(LoCircuit.LoCircuit.next_registers old).
Proof. move=> Root. have[_[_[_[_[_[_[After _]]]]]]]:=binding hi lo.
 exact(lane_current_carry view(id hi lo)121 5730%num
 (take(decl hi lo)lo_module_0_stmts)(drop(decl hi lo).+1 lo_module_0_stmts)old Root(declaration_split hi lo)After(pending_frame hi lo)).
Qed.
Theorem initialized hi lo choices sample states:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]sample true=Some states ->
 exists old,LoCircuit.LoCircuit.state_at [::]states=Some old /\
 Store.acc(id hi lo)(LoCircuit.LoCircuit.current_values old)=zeros 121 /\
 Store.acc(id hi lo)(LoCircuit.LoCircuit.next_registers old)=zeros 121.
Proof.
 move=> Init. have[_[_[_[_[_[_[After _]]]]]]]:=binding hi lo.
 exact(TLBExecution.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1
 [::lo_module_0]0%num[::][::]sample states lo_module_0_ports lo_module_0_stmts
 (id hi lo)121 5730%num(take(decl hi lo)lo_module_0_stmts)(drop(decl hi lo).+1 lo_module_0_stmts)
 nutcore_top_lookup(declaration_split hi lo)After(pending_frame hi lo)Init).
Qed.
Print Assumptions next_driver.
Print Assumptions initialized.
End ITLBMetadataRegisters.
