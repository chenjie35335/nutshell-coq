From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring
 LSUResponseTransition LSUResponsePredecessor LSUResponseStateCone LSUResponseTypes LSUResponseCone LSUResponseFields LSUReportPhaseGuards.
Module LSUReportPhaseEquation.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Definition candidate s:=
 (Store.acc 80464%num s == [::false]) && (Store.acc 80187%num s == [::false]) &&
 (Store.acc 80186%num s == [::false]) &&
 (if is_zero(Store.acc 80519%num s) then
   ((~~is_zero(Store.acc 80190%num s) && ~~is_zero(Store.acc 80161%num s)) &&
    (Store.acc 80458%num s == [::false;true]))
  else Store.acc 80458%num s == [::true;true]).
Lemma controls pf lma sma part ready valid a b:
 (([::pf] == [::false]) && ([::lma] == [::false]) && ([::sma] == [::false]) &&
  ([::LSUResponseCone.LSUResponseCone.result pf lma sma part ready valid a b] == [::true])) =
 (([::pf] == [::false]) && ([::lma] == [::false]) && ([::sma] == [::false]) &&
  (if is_zero[::part] then ((~~is_zero[::ready] && ~~is_zero[::valid]) && ([::a;b] == [::false;true]))
   else [::a;b] == [::true;true])).
Proof. destruct pf,lma,sma,part,ready,valid,a,b;vm_compute;reflexivity. Qed.
Lemma lma_path:chain S.table S.base regs 1 80187%num 80463%num [::18225].
Proof. vm_compute;reflexivity. Qed.
Lemma sma_path:chain S.table S.base regs 1 80186%num 80462%num [::18226].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem actual choices init start xs phase previous sample states(view:edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 LSUReportPhaseGuards.LSUReportPhaseGuards.normal(lane_store view)=candidate(lane_store view).
Proof.
 move=> Init Trace. have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have[finish[enable[valid[reqready[ready[reqvalid[pf[part[a[b[Front Next]]]]]]]]]]]:=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs phase previous sample states view Init Trace.
 have PF:=LSUResponsePredecessor.LSUResponsePredecessor.frontier_value _ _ _ 80464%num(Fuint 1)[::pf] Front
 ltac:(unfold LSUResponseStateCone.LSUResponseStateCone.frontier; do 6 right; by left).
 have Part:=LSUResponsePredecessor.LSUResponsePredecessor.frontier_value _ _ _ 80519%num(Fuint 1)[::part] Front
 ltac:(unfold LSUResponseStateCone.LSUResponseStateCone.frontier; do 7 right; by left).
 have Ready:=LSUResponsePredecessor.LSUResponsePredecessor.frontier_value _ _ _ 80190%num(Fuint 1)[::ready] Front
 ltac:(unfold LSUResponseStateCone.LSUResponseStateCone.frontier; do 4 right; by left).
 have Valid:=LSUResponsePredecessor.LSUResponsePredecessor.frontier_value _ _ _ 80161%num(Fuint 1)[::valid] Front
 ltac:(unfold LSUResponseStateCone.LSUResponseStateCone.frontier; do 2 right; by left).
 have State:=LSUResponsePredecessor.LSUResponsePredecessor.frontier_value _ _ _ 80458%num(Fuint 2)[::a;b] Front
 ltac:(unfold LSUResponseStateCone.LSUResponseStateCone.frontier; do 8 right; by left).
 have[lma LMA0]:=ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit(Store.acc 80463%num(lane_store view)).
 have[sma SMA0]:=ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit(Store.acc 80462%num(lane_store view)).
 have LMA:Store.acc 80187%num(lane_store view)=[::lma] by rewrite(path_value Snap _ _ _ _ lma_path)LMA0.
 have SMA:Store.acc 80186%num(lane_store view)=[::sma] by rewrite(path_value Snap _ _ _ _ sma_path)SMA0.
 have Facts:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(view_types view)(lane_store view)
 (LSUResponseCone.LSUResponseCone.frontier pf lma sma part ready valid a b).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts, LSUResponseCone.LSUResponseCone.frontier.
   constructor;first exact(conj(LSUResponseTypes.LSUResponseTypes.typed Snap 80464%num(Fuint 1)
     ltac:(unfold LSUResponseTypes.LSUResponseTypes.targets;cbn[List.In];tauto))PF).
   constructor;first exact(conj(LSUResponseTypes.LSUResponseTypes.typed Snap 80187%num(Fuint 1)
     ltac:(unfold LSUResponseTypes.LSUResponseTypes.targets;cbn[List.In];tauto))LMA).
   constructor;first exact(conj(LSUResponseTypes.LSUResponseTypes.typed Snap 80186%num(Fuint 1)
     ltac:(unfold LSUResponseTypes.LSUResponseTypes.targets;cbn[List.In];tauto))SMA).
   constructor;first exact(conj(LSUResponseTypes.LSUResponseTypes.typed Snap 80519%num(Fuint 1)
     ltac:(unfold LSUResponseTypes.LSUResponseTypes.targets;cbn[List.In];tauto))Part).
   constructor;first exact(conj(LSUResponseTypes.LSUResponseTypes.typed Snap 80190%num(Fuint 1)
     ltac:(unfold LSUResponseTypes.LSUResponseTypes.targets;cbn[List.In];tauto))Ready).
   constructor;first exact(conj(LSUResponseTypes.LSUResponseTypes.typed Snap 80161%num(Fuint 1)
     ltac:(unfold LSUResponseTypes.LSUResponseTypes.targets;cbn[List.In];tauto))Valid).
   constructor;first exact(conj(LSUResponseTypes.LSUResponseTypes.typed Snap 80458%num(Fuint 2)
     ltac:(unfold LSUResponseTypes.LSUResponseTypes.targets;cbn[List.In];tauto))State).
   constructor. }
 have[_ Out]:=LSUResponseCone.LSUResponseCone.control_value view pf lma sma part ready valid a b
 80472%num(Fuint 1)[::LSUResponseCone.LSUResponseCone.result pf lma sma part ready valid a b]Facts
 ltac:(unfold LSUResponseCone.LSUResponseCone.targets;by left).
 unfold LSUReportPhaseGuards.LSUReportPhaseGuards.normal,candidate.
 rewrite PF LMA SMA Part Ready Valid State Out. exact(controls pf lma sma part ready valid a b).
Qed.
Lemma partial_controls reset finish enable valid reqready ready reqvalid pf part a b:
 ((if reset then C.fit(Fuint 2)(from_nat 2
  (LSUResponseStateCone.LSUResponseStateCone.next finish enable valid reqready ready reqvalid pf part a b))
  else zeros 2) == [::true;true]) =
 (reset && ([::a;b] == [::false;true]) && ~~is_zero[::valid] && ~~is_zero[::ready] && ~~is_zero[::part]).
Proof.
 destruct reset,finish,enable,valid,reqready,ready,reqvalid,pf,part,a,b;vm_compute;reflexivity.
Qed.
Theorem partial_next choices init start xs phase previous sample states(view:edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 (Store.acc 80458%num(C.next_registers(view_state view)) == [::true;true]) =
 (is_zero(Store.acc 80175%num(lane_store view)) &&
  (Store.acc 80458%num(lane_store view) == [::false;true]) &&
  ~~is_zero(Store.acc 80161%num(lane_store view)) &&
  ~~is_zero(Store.acc 80190%num(lane_store view)) &&
  ~~is_zero(Store.acc 80519%num(lane_store view))).
Proof.
 move=> Init Trace.
 have[finish[enable[valid[reqready[ready[reqvalid[pf[part[a[b[Front Next]]]]]]]]]]]:=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs phase previous sample states view Init Trace.
 have Part:=LSUResponsePredecessor.LSUResponsePredecessor.frontier_value _ _ _ 80519%num(Fuint 1)[::part]Front
 ltac:(unfold LSUResponseStateCone.LSUResponseStateCone.frontier;do 7 right;by left).
 have Ready:=LSUResponsePredecessor.LSUResponsePredecessor.frontier_value _ _ _ 80190%num(Fuint 1)[::ready]Front
 ltac:(unfold LSUResponseStateCone.LSUResponseStateCone.frontier;do 4 right;by left).
 have Valid:=LSUResponsePredecessor.LSUResponsePredecessor.frontier_value _ _ _ 80161%num(Fuint 1)[::valid]Front
 ltac:(unfold LSUResponseStateCone.LSUResponseStateCone.frontier;do 2 right;by left).
 have State:=LSUResponsePredecessor.LSUResponsePredecessor.frontier_value _ _ _ 80458%num(Fuint 2)[::a;b]Front
 ltac:(unfold LSUResponseStateCone.LSUResponseStateCone.frontier;do 8 right;by left).
 rewrite Next State Valid Ready Part.
 exact(partial_controls _ finish enable valid reqready ready reqvalid pf part a b).
Qed.
Theorem ready {choices phase previous sample states}(view:edge_view choices phase previous sample states):
 Store.acc 80190%num(lane_store view)=[::true].
Proof.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have Ty:=LSUResponseTypes.LSUResponseTypes.typed Snap 80190%num(Fuint 1)
 ltac:(unfold LSUResponseTypes.LSUResponseTypes.targets;cbn[List.In];tauto).
 have Present:List.In (@Sfcnct VarOrder.T 80190%num(@Econst VarOrder.T(Fuint 1)[::true]))(C.pending lo_module_0_stmts).
 { exact(LSUResponseFields.LSUResponseFields.member lo_module_0_stmt_18222
   (or_intror(or_intror(or_intror(or_introl Logic.eq_refl))))). }
 have[word[Value Sink]]:=view_connections view 80190%num(@Econst VarOrder.T(Fuint 1)[::true])Present.
 cbn[F.formal_value F.formal_value_at]in Value.
 change(Some[::true]=Some word)in Value. injection Value as Eq. subst word.
 rewrite Ty in Sink. change(Store.acc 80190%num(lane_store view)=[::true])in Sink. exact Sink.
Qed.
Print Assumptions actual.
Print Assumptions partial_next.
Print Assumptions ready.
End LSUReportPhaseEquation.
