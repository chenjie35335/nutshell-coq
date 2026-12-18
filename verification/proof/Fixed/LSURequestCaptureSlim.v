From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerWiring CheckerRows LSUNoRequest LSURequestCone LSUResponseStateBits LSUResponseFields LSUResponseStateTypes.
Module LSURequestCaptureSlim.
Import ActualFlatEdgeView ActualRegisterLane.
Lemma result_parts valid lma sma a b : LSURequestCone.LSURequestCone.result valid lma sma a b = true ->
 valid = true /\ lma = false /\ sma = false /\ a = false /\ b = false.
Proof.
 destruct valid,lma,sma,a,b; cbn [LSURequestCone.LSURequestCone.result]; intros H; try discriminate; repeat split; reflexivity.
Qed.
Lemma request_path : CheckerWiring.chain CheckerRows.CheckerRows.S.table
 CheckerRows.CheckerRows.S.base CheckerWiring.regs 1 80196%num 80470%num [::18216].
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem source choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 80196%num (lane_store view) = [::true] ->
 Store.acc 80174%num (lane_store view) = [::true] /\
 Store.acc 80187%num (lane_store view) = [::false] /\
 Store.acc 80186%num (lane_store view) = [::false] /\
 Store.acc 80458%num (lane_store view) = [::false;false].
Proof.
 move=> Init Trace Sent.
 have [a [b State]] := LSUResponseStateBits.LSUResponseStateBits.current
 choices init start xs phase previous sample states view Init Trace.
 have [valid Valid] := LSUNoRequest.LSUNoRequest.connection_bit view 80174%num (@Eref VarOrder.T 80173%num)
 ltac:(unfold LSUNoRequest.LSUNoRequest.statements; cbn [List.In]; tauto) ltac:(unfold LSUNoRequest.LSUNoRequest.fields; cbn [List.In]; tauto).
 have [lma Lma] := LSUNoRequest.LSUNoRequest.connection_bit view 80187%num (@Eref VarOrder.T 80463%num)
 ltac:(unfold LSUNoRequest.LSUNoRequest.statements; cbn [List.In]; tauto) ltac:(unfold LSUNoRequest.LSUNoRequest.fields; cbn [List.In]; tauto).
 have [sma Sma] := LSUNoRequest.LSUNoRequest.connection_bit view 80186%num (@Eref VarOrder.T 80462%num)
 ltac:(unfold LSUNoRequest.LSUNoRequest.statements; cbn [List.In]; tauto) ltac:(unfold LSUNoRequest.LSUNoRequest.fields; cbn [List.In]; tauto).
 have Front : ValueFlowCertificates.ValueFlowCertificates.frontier_facts (view_types view) (lane_store view) (LSURequestCone.LSURequestCone.frontier valid lma sma a b).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,LSURequestCone.LSURequestCone.frontier.
   constructor; first (split; [exact (LSUNoRequest.LSUNoRequest.typed view 80458%num 2 ltac:(unfold LSUNoRequest.LSUNoRequest.fields; cbn [List.In]; tauto))|exact State]).
   constructor; first (split; [exact (LSUNoRequest.LSUNoRequest.typed view 80174%num 1 ltac:(unfold LSUNoRequest.LSUNoRequest.fields; cbn [List.In]; tauto))|exact Valid]).
   constructor; first (split; [exact (LSUNoRequest.LSUNoRequest.typed view 80187%num 1 ltac:(unfold LSUNoRequest.LSUNoRequest.fields; cbn [List.In]; tauto))|exact Lma]).
   constructor; first (split; [exact (LSUNoRequest.LSUNoRequest.typed view 80186%num 1 ltac:(unfold LSUNoRequest.LSUNoRequest.fields; cbn [List.In]; tauto))|exact Sma]).
   constructor. }
 have [_ Word] := LSURequestCone.LSURequestCone.control_value view valid lma sma a b 80470%num (Fuint 1)
 [::LSURequestCone.LSURequestCone.result valid lma sma a b] Front ltac:(unfold LSURequestCone.LSURequestCone.targets; by left).
 have Link := CheckerWiring.path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view)
 1 80196%num 80470%num [::18216] request_path.
 have E := f_equal (LoCircuit.LoCircuit.fit (Fuint 1)) Word.
 have Re := Logic.eq_trans (Logic.eq_sym E) (Logic.eq_trans (Logic.eq_sym Link) Sent).
 have Fit : LoCircuit.LoCircuit.fit (Fuint 1) [::LSURequestCone.LSURequestCone.result valid lma sma a b] = [::LSURequestCone.LSURequestCone.result valid lma sma a b].
 { by case: (LSURequestCone.LSURequestCone.result valid lma sma a b). }
 have Seen := Logic.eq_trans (Logic.eq_sym Fit) Re. injection Seen as Eq.
 have [VTrue [LFalse [SFalse [AFalse BFalse]]]] := result_parts valid lma sma a b Eq.
 rewrite VTrue in Valid. rewrite LFalse in Lma. rewrite SFalse in Sma. rewrite AFalse BFalse in State.
 exact (conj Valid (conj Lma (conj Sma State))).
Qed.
Print Assumptions source.
End LSURequestCaptureSlim.
