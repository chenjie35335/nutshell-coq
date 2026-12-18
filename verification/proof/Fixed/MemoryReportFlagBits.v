From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 MemoryReportFlagTypes MemoryReportFlagCone MemoryReportFlagBoolean.
Module MemoryReportFlagBits.
Module T := MemoryReportFlagTypes.MemoryReportFlagTypes.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane.
Inductive gate := RequestRead | RequestWrite | Response.
Definition id g := match g with RequestRead=>1835%num | RequestWrite=>1852%num | Response=>1808%num end.
Definition body g := match g with
 | RequestRead=>@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 105%num) (@Eref VarOrder.T 1846%num)
 | RequestWrite=>@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 105%num) (@Eref VarOrder.T 1860%num)
 | Response=>@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 93%num) (@Eref VarOrder.T 1068%num) end.
Lemma selected g : List.In (@Snode VarOrder.T (id g) (body g)) T.nodes.
Proof. destruct g; vm_compute; repeat (first [left;reflexivity|right]). Qed.
Lemma listed g : List.In (id g) T.targets.
Proof. destruct g; vm_compute; repeat (first [left;reflexivity|right]). Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env.
Theorem bit {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) g :
 exists b, Store.acc (id g) (lane_store view) = [::b].
Proof.
 apply (ActualEdgeSnapshot.ActualEdgeSnapshot.node_bit view (id g) (body g)).
 - apply snode_is_pending. exact (T.member _ (selected g)).
 - exact (T.typed (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) _ (listed g)).
Qed.
Theorem frontier choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall phase previous sample states (view:edge_view choices phase previous sample states),
 ProtocolRun.execute choices start xs previous ->
 exists r w rr wr response, V.frontier_facts (view_types view) (lane_store view)
 (MemoryReportFlagCone.MemoryReportFlagCone.frontier r w rr wr response).
Proof.
 move=> Init phase previous sample states view Trace.
 have [r Read] := MemoryReportFlagBoolean.MemoryReportFlagBoolean.current_bit choices true init start xs Init _ _ _ _ view Trace.
 have [w Write] := MemoryReportFlagBoolean.MemoryReportFlagBoolean.current_bit choices false init start xs Init _ _ _ _ view Trace.
 have [rr RReq] := bit view RequestRead.
 have [wr WReq] := bit view RequestWrite.
 have [response Resp] := bit view Response.
 have Snap := ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 exists r,w,rr,wr,response.
 unfold V.frontier_facts,MemoryReportFlagCone.MemoryReportFlagCone.frontier.
 constructor.
 - split; [exact (T.typed Snap 13%num ltac:(by left))|exact Read].
 - constructor.
   + split; [exact (T.typed Snap 11%num ltac:(right;by left))|exact Write].
   + constructor.
     * split; [exact (T.typed Snap (id RequestRead) (listed RequestRead))|exact RReq].
     * constructor.
       -- split; [exact (T.typed Snap (id RequestWrite) (listed RequestWrite))|exact WReq].
       -- constructor; last constructor.
          split; [exact (T.typed Snap (id Response) (listed Response))|exact Resp].
Qed.
Print Assumptions bit.
Print Assumptions frontier.
End MemoryReportFlagBits.
