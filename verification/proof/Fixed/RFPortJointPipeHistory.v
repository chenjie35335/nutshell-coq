From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 EdgeSnapshot MemoryQueueOccupancyCone MemoryQueueOccupancyStep MemoryQueueActualTransition
 MemoryQueueOrigin MemoryQueueRunHistory RFPortJointPipeCone RFPortJointPipe.
Module RFJointPipeHistory.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 MemoryQueueOccupancyCone.MemoryQueueOccupancyCone RFJointPipeCone.
Definition dut (read:bool):=if read then 9664%num else 9660%num.
Definition retire (read:bool):=if read then 10152%num else 10144%num.
Lemma paths read:
 chain S.table S.base regs 1 (valid read) (dut read) [::if read then 92355 else 92362] /\
 chain S.table S.base regs 1 (ready read) (retire read) [::if read then 92359 else 92366].
Proof. destruct read;vm_compute;split;reflexivity. Qed.
Definition high s n := ~~is_zero (Store.acc n s).
Lemma fitted a b : a=C.fit (Fuint 1) b -> a=[:: ~~is_zero a].
Proof.
 move=> Eq. have Len:size a = 1 by rewrite Eq ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 move:Len. clear Eq. by case:a=>[|[] [|x xs]].
Qed.
Definition occupied (filled v r:bool):=if r then filled && v else filled || v.
Lemma single (b:bool): ~~is_zero [::b]=b.
Proof. by destruct b. Qed.
Lemma evaluate filled v r reset:
 MemoryQueueOrigin.MemoryQueueOrigin.next filled (MemoryQueueOrigin.MemoryQueueOrigin.Event reset
 (~~is_zero [::captured filled v r]) (~~is_zero [::drained filled r])) =
 (if reset then false else occupied filled v r).
Proof. by destruct filled,v,r,reset. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending S.table S.base TE.vtyp.
Theorem actual {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) read init start xs :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
  1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 MemoryQueueRunHistory.MemoryQueueRunHistory.execute choices start xs=Some previous ->
 let s:=lane_store view in
 let f:=high s (full read) in let v:=high s (valid read) in let r:=high s (ready read) in
 Store.acc (push read) s=[::captured f v r] /\
 Store.acc (pop read) s=[::drained f r] /\
 Store.acc (full read) (C.next_registers (view_state view))=
 [::if high s (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.reset read) then false else occupied f v r].
Proof.
 move=> Init Trace s f v r.
 have [old [filled [Root [Saved _]]]]:=MemoryQueueRunHistory.MemoryQueueRunHistory.history choices read init start xs Init previous Trace.
 have Full:Store.acc (full read) s=[::filled] by rewrite /s (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.current_carry view read old Root) Saved.
 have F:f=filled by rewrite /f /high Full single.
 have [A B]:=paths read.
 have snap:=EdgeSnapshot.snapshot view.
 have Valid:=fitted _ _ (path_value snap _ _ _ _ A).
 have Ready:=fitted _ _ (path_value snap _ _ _ _ B).
 have [Push Pop]:=RFJointPipe.pulses snap read filled v r Full Valid Ready.
 rewrite F. split;first exact Push. split;first exact Pop.
 have Next:=MemoryQueueActualTransition.MemoryQueueActualTransition.next_exact view read filled Full.
 rewrite Next /MemoryQueueActualTransition.MemoryQueueActualTransition.event.
 change (Store.acc (push read) s=[::captured filled v r]) in Push.
 change (Store.acc (pop read) s=[::drained filled r]) in Pop.
 fold s. rewrite Push Pop.
 by rewrite evaluate.
Qed.
Print Assumptions actual.
End RFJointPipeHistory.
