From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 LSUResponseStateTypes LSUResponseFields LSUResponseStateCone LSUResponseRegister.
Module LSUResponseStep.
Export SharedCircuitAliases.ExportCircuit.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module T := LSUResponseStateTypes.LSUResponseStateTypes.
Module K := LSUResponseStateCone.LSUResponseStateCone.
Module D := LSUResponseFields.LSUResponseFields.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env.
Theorem frontier {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) a b :
 Store.acc 80458%num (lane_store view) = [::a;b] ->
 exists finish enable valid reqready ready reqvalid pf partial,
 V.frontier_facts (view_types view) (lane_store view)
 (K.frontier finish enable valid reqready ready reqvalid pf partial a b).
Proof.
 move=> State. have Snap := ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have [finish Finish] := D.connection_bit view 80154%num ((@Eref VarOrder.T (76054%num))) ltac:(unfold D.statements; cbn [List.In]; tauto) ltac:(unfold T.targets; cbn [List.In]; tauto).
 have [enable Enable] := D.connection_bit view 80157%num ((@Eref VarOrder.T (76055%num))) ltac:(unfold D.statements; cbn [List.In]; tauto) ltac:(unfold T.targets; cbn [List.In]; tauto).
 have [valid Valid] := D.connection_bit view 80161%num ((@Eref VarOrder.T (76062%num))) ltac:(unfold D.statements; cbn [List.In]; tauto) ltac:(unfold T.targets; cbn [List.In]; tauto).
 have [reqready Reqready] := D.connection_bit view 80162%num ((@Eref VarOrder.T (76063%num))) ltac:(unfold D.statements; cbn [List.In]; tauto) ltac:(unfold T.targets; cbn [List.In]; tauto).
 have [ready Ready] := D.connection_bit view 80190%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ltac:(unfold D.statements; cbn [List.In]; tauto) ltac:(unfold T.targets; cbn [List.In]; tauto).
 have [reqvalid Reqvalid] := D.connection_bit view 80196%num ((@Eref VarOrder.T (80470%num))) ltac:(unfold D.statements; cbn [List.In]; tauto) ltac:(unfold T.targets; cbn [List.In]; tauto).
 have [pf Pf] := D.node_bit view 80464%num ((@Eref VarOrder.T (80158%num))) ltac:(unfold D.statements; cbn [List.In]; tauto) ltac:(unfold T.targets; cbn [List.In]; tauto).
 have [partial Partial] := D.node_bit view 80519%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (80733%num)) (@Eref VarOrder.T (80732%num)))) ltac:(unfold D.statements; cbn [List.In]; tauto) ltac:(unfold T.targets; cbn [List.In]; tauto).
 exists finish,enable,valid,reqready,ready,reqvalid,pf,partial.
 unfold V.frontier_facts,K.frontier.
 constructor; first (split; [exact (T.typed Snap 80154%num (Fuint 1) ltac:(unfold T.targets; cbn [List.In]; tauto))|exact Finish]).
 constructor; first (split; [exact (T.typed Snap 80157%num (Fuint 1) ltac:(unfold T.targets; cbn [List.In]; tauto))|exact Enable]).
 constructor; first (split; [exact (T.typed Snap 80161%num (Fuint 1) ltac:(unfold T.targets; cbn [List.In]; tauto))|exact Valid]).
 constructor; first (split; [exact (T.typed Snap 80162%num (Fuint 1) ltac:(unfold T.targets; cbn [List.In]; tauto))|exact Reqready]).
 constructor; first (split; [exact (T.typed Snap 80190%num (Fuint 1) ltac:(unfold T.targets; cbn [List.In]; tauto))|exact Ready]).
 constructor; first (split; [exact (T.typed Snap 80196%num (Fuint 1) ltac:(unfold T.targets; cbn [List.In]; tauto))|exact Reqvalid]).
 constructor; first (split; [exact (T.typed Snap 80464%num (Fuint 1) ltac:(unfold T.targets; cbn [List.In]; tauto))|exact Pf]).
 constructor; first (split; [exact (T.typed Snap 80519%num (Fuint 1) ltac:(unfold T.targets; cbn [List.In]; tauto))|exact Partial]).
 constructor; last constructor.
 split; [exact (T.typed Snap 80458%num (Fuint 2) ltac:(unfold T.targets; cbn [List.In]; tauto))|exact State].
Qed.
Print Assumptions frontier.
End LSUResponseStep.
