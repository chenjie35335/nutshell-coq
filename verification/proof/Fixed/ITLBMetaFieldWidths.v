From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CSRRegister ActualEdgeSnapshot.
Module ITLBMetaFieldWidths.
Import ActualFlatEdgeView ActualRegisterLane.
Definition id (ppn:bool):VarOrder.T:=if ppn then 5953%num else 5951%num.
Definition width (ppn:bool):nat:=if ppn then 20 else 32.
Definition decl (ppn:bool):nat:=if ppn then 95902 else 95904.
Definition drive (ppn:bool):nat:=if ppn then 96520 else 96521.
Definition body (ppn:bool):fexpr VarOrder.T:=@Eref VarOrder.T (if ppn then 5952%num else 5950%num).
Lemma binding ppn:CSRRegister.CSRRegister.binding lo_module_0_stmts(id ppn)(width ppn)5767%num(decl ppn)(drive ppn)(body ppn).
Proof. destruct ppn; vm_compute; repeat split; reflexivity. Qed.
Lemma declaration_split ppn:lo_module_0_stmts=take(decl ppn)lo_module_0_stmts ++
 @Sreg VarOrder.T(LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register(id ppn)(width ppn)5767%num)::drop(decl ppn).+1 lo_module_0_stmts.
Proof. have[At[Bound _]]:=binding ppn.
 rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound)At. reflexivity. Qed.
Lemma drive_split ppn:lo_module_0_stmts=take(drive ppn)lo_module_0_stmts ++
 @Sfcnct VarOrder.T(id ppn)(body ppn)::drop(drive ppn).+1 lo_module_0_stmts.
Proof. have[_[_[At[Bound _]]]]:=binding ppn.
 rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound)At. reflexivity. Qed.
Lemma pending_frame ppn:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(id ppn))nut_pending.
Proof. destruct ppn; rewrite /nut_pending -indexed_pending_exact; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Theorem next_width ppn {choices phase previous sample states}(view:edge_view choices phase previous sample states):
 size(Store.acc(id ppn)(LoCircuit.LoCircuit.next_registers(view_state view)))=width ppn.
Proof.
 have[_[_[_[_[Member[Before[After Tail]]]]]]]:=binding ppn.
 have[word[Value Saved]]:=lane_driver_value view(id ppn)(width ppn)5767%num
 (take(decl ppn)lo_module_0_stmts)(drop(decl ppn).+1 lo_module_0_stmts)
 (take(drive ppn)lo_module_0_stmts)(drop(drive ppn).+1 lo_module_0_stmts)
 (body ppn)(declaration_split ppn)(drive_split ppn)Member Before After Tail.
 rewrite Saved ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Theorem carry ppn {choices phase previous sample states}(view:edge_view choices phase previous sample states)old:
 LoCircuit.LoCircuit.state_at [::]previous=Some old ->
 Store.acc(id ppn)(lane_store view)=Store.acc(id ppn)(LoCircuit.LoCircuit.next_registers old).
Proof. move=> Root. have[_[_[_[_[_[_[After _]]]]]]]:=binding ppn.
 exact(lane_current_carry view(id ppn)(width ppn)5767%num
 (take(decl ppn)lo_module_0_stmts)(drop(decl ppn).+1 lo_module_0_stmts)old Root(declaration_split ppn)After(pending_frame ppn)).
Qed.
Theorem prefix ppn choices init start xs:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 forall previous,ProtocolRun.execute choices start xs previous ->
 exists old,LoCircuit.LoCircuit.state_at [::]previous=Some old /\
 size(Store.acc(id ppn)(LoCircuit.LoCircuit.next_registers old))=width ppn.
Proof.
 move=> Init. elim/last_ind:xs=>[|xs sample IH]previous Trace.
 - have[_[_[_[_[_[_[After _]]]]]]]:=binding ppn.
   have[old[Root[_ Zero]]]:=TLBExecution.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1
    [::lo_module_0]0%num[::][::]init start lo_module_0_ports lo_module_0_stmts
    (id ppn)(width ppn)5767%num(take(decl ppn)lo_module_0_stmts)(drop(decl ppn).+1 lo_module_0_stmts)
    nutcore_top_lookup(declaration_split ppn)After(pending_frame ppn)Init.
   change(Some start=Some previous)in Trace. injection Trace as Same. subst previous.
   exists old. split; first exact Root. rewrite Zero. destruct ppn; reflexivity.
 - have[before[Earlier Eval]]:=ProtocolRun.split_last choices start xs sample previous Trace.
   have[view _]:=successful_edge_view _ _ _ _ _ Eval.
   exists(view_state view). split; first exact(view_root view). exact(next_width ppn view).
Qed.
Theorem current ppn choices init start xs phase previous sample states(view:edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->size(Store.acc(id ppn)(lane_store view))=width ppn.
Proof. move=> Init Trace. have[old[Root Width]]:=prefix ppn choices init start xs Init previous Trace.
 rewrite(carry ppn view old Root). exact Width. Qed.
Print Assumptions current.
End ITLBMetaFieldWidths.
