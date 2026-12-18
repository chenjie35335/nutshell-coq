From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 LSUResponseTypes LSUResponseFields LSUResponseStateBits LSUResponseCone LSUResponseCases.
Module LSUResponseOutput.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module T := LSUResponseTypes.LSUResponseTypes.
Module D := LSUResponseFields.LSUResponseFields.
Module O := LSUResponseCone.LSUResponseCone.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem normal choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) (partial:bool) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 80464%num (lane_store view) = [::false] ->
 Store.acc 80187%num (lane_store view) = [::false] ->
 Store.acc 80186%num (lane_store view) = [::false] ->
 Store.acc 80519%num (lane_store view) = [::partial] ->
 Store.acc 80472%num (lane_store view) = [::true] ->
 if partial then Store.acc 80458%num (lane_store view) = [::true;true]
 else Store.acc 80161%num (lane_store view) = [::true] /\
 Store.acc 80190%num (lane_store view) = [::true] /\
 Store.acc 80458%num (lane_store view) = [::false;true].
Proof.
 move=> Init Trace PF LMA SMA Part Live.
 have Snap := ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have [a [b State]] := LSUResponseStateBits.LSUResponseStateBits.current
 choices init start xs phase previous sample states view Init Trace.
 have [ready Ready] := D.connection_bit view 80190%num (@Econst VarOrder.T (Fuint 1) [::true])
 ltac:(unfold D.statements; cbn [List.In]; tauto)
 ltac:(unfold LSUResponseStateTypes.LSUResponseStateTypes.targets; cbn [List.In]; tauto).
 have [valid Valid] := D.connection_bit view 80161%num (@Eref VarOrder.T 76062%num)
 ltac:(unfold D.statements; cbn [List.In]; tauto)
 ltac:(unfold LSUResponseStateTypes.LSUResponseStateTypes.targets; cbn [List.In]; tauto).
 have Front : V.frontier_facts (view_types view) (lane_store view)
 (O.frontier false false false partial ready valid a b).
 { unfold V.frontier_facts,O.frontier.
   constructor; first (split; [exact (T.typed Snap 80464%num (Fuint 1) ltac:(unfold T.targets; cbn [List.In]; tauto))|exact PF]).
   constructor; first (split; [exact (T.typed Snap 80187%num (Fuint 1) ltac:(unfold T.targets; cbn [List.In]; tauto))|exact LMA]).
   constructor; first (split; [exact (T.typed Snap 80186%num (Fuint 1) ltac:(unfold T.targets; cbn [List.In]; tauto))|exact SMA]).
   constructor; first (split; [exact (T.typed Snap 80519%num (Fuint 1) ltac:(unfold T.targets; cbn [List.In]; tauto))|exact Part]).
   constructor; first (split; [exact (T.typed Snap 80190%num (Fuint 1) ltac:(unfold T.targets; cbn [List.In]; tauto))|exact Ready]).
   constructor; first (split; [exact (T.typed Snap 80161%num (Fuint 1) ltac:(unfold T.targets; cbn [List.In]; tauto))|exact Valid]).
   constructor; first (split; [exact (T.typed Snap 80458%num (Fuint 2) ltac:(unfold T.targets; cbn [List.In]; tauto))|exact State]).
   constructor. }
 have [_ Word] := O.control_value view false false false partial ready valid a b
 80472%num (Fuint 1) [::O.result false false false partial ready valid a b]
 Front ltac:(unfold O.targets; by left).
 rewrite Live in Word. injection Word as Eq.
 have Cases := LSUResponseCases.LSUResponseCases.normal partial ready valid a b (Logic.eq_sym Eq).
 destruct partial; cbn in Cases |- *.
 - destruct Cases as [A B]. by rewrite State A B.
 - destruct Cases as [ReadyTrue [ValidTrue [A B]]].
   rewrite ValidTrue in Valid. rewrite ReadyTrue in Ready. rewrite A B in State.
   exact (conj Valid (conj Ready State)).
Qed.
Print Assumptions normal.
End LSUResponseOutput.
