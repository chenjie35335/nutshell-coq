From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring
 ITLBRequestCommandRegister ITLBRequestCommandStep.
Module ITLBRequestCommandHistory.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem prefix choices init start xs :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 forall previous, ProtocolRun.execute choices start xs previous ->
 exists old, LoCircuit.LoCircuit.state_at [::] previous=Some old /\ Store.acc 5703%num(LoCircuit.LoCircuit.next_registers old)=zeros 4.
Proof.
 move=> Init. elim/last_ind:xs=>[|xs sample IH] previous Trace.
 - have[old[Root[_ Zero]]]:=ITLBRequestCommandRegister.ITLBRequestCommandRegister.initialized choices init start Init.
   change(Some start=Some previous)in Trace. injection Trace as Same. subst previous.
   exists old. exact(conj Root Zero).
 - have[before[Earlier Eval]]:=ProtocolRun.split_last choices start xs sample previous Trace.
   have[view _]:=successful_edge_view _ _ _ _ _ Eval.
   have[old[Root Zero]]:=IH before Earlier.
   have Carry:=ITLBRequestCommandRegister.ITLBRequestCommandRegister.current_carry view old Root.
   have Current:=Logic.eq_trans Carry Zero.
   have[Typ Selected]:=ITLBRequestCommandStep.ITLBRequestCommandStep.zero view Current.
   have Next:=ITLBRequestCommandRegister.ITLBRequestCommandRegister.next_value view Typ.
   exists(view_state view). split; first exact(view_root view).
   exact(Logic.eq_trans Next(f_equal(LoCircuit.LoCircuit.fit(Fuint 4))Selected)).
Qed.
Theorem current choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 5703%num(lane_store view)=zeros 4.
Proof.
 move=> Init Trace. have[old[Root Word]]:=prefix choices init start xs Init previous Trace.
 exact(Logic.eq_trans(ITLBRequestCommandRegister.ITLBRequestCommandRegister.current_carry view old Root)Word).
Qed.
Theorem actual choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs previous -> Store.acc 5762%num(lane_store view)=zeros 4.
Proof.
 move=> Init Trace. have Word:=current choices init start xs phase previous sample states view Init Trace.
 have Link:=CheckerWiring.path_value(ActualEdgeSnapshot.ActualEdgeSnapshot.snap view)4 5762%num 5703%num
 [::96768]ITLBRequestCommandStep.ITLBRequestCommandStep.output_path.
 exact(Logic.eq_trans Link(f_equal(LoCircuit.LoCircuit.fit(Fuint 4))Word)).
Qed.
Print Assumptions prefix.
Print Assumptions actual.
End ITLBRequestCommandHistory.
