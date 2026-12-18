From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CSRPortIFUCacheTypes CSRPortIFUCacheStateBits CSRPortIFUCacheStateCone CSRPortIFUCacheStateRegister.
Module CSRPortIFUCacheStep.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module T := CSRPortIFUCacheTypes.CSRPortIFUCacheTypes.
Module K := CSRPortIFUCacheStateCone.CSRPortIFUCacheStateCone.
Import ActualFlatEdgeView ActualRegisterLane.
Inductive gate := Accept | MMIO | MemReq | MemResp | MMIOReq | MMIODone | Release.
Definition id g : VarOrder.T := match g with | Accept=>5669%num | MMIO=>5670%num | MemReq=>5667%num | MemResp=>5666%num | MMIOReq=>5665%num | MMIODone=>5663%num | Release=>5660%num end.
Definition body g : fexpr VarOrder.T := match g with
 | Accept => (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5672%num)) (@Eref VarOrder.T (5671%num)))
 | MMIO => (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5683%num)) (@Eref VarOrder.T (5682%num)))
 | MemReq => (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (138%num)) (@Eref VarOrder.T (1409%num)))
 | MemResp => (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (1397%num)) (@Eref VarOrder.T (136%num)))
 | MMIOReq => (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (116%num)) (@Eref VarOrder.T (307%num)))
 | MMIODone => (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5664%num)) (@Eref VarOrder.T (5585%num)))
 | Release => (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5661%num)) (@Eref VarOrder.T (5585%num)))
 end.
Lemma selected g : List.In (@Snode VarOrder.T (id g) (body g)) T.nodes.
Proof. destruct g; vm_compute; repeat (first [left;reflexivity|right]). Qed.
Lemma listed g : List.In (id g,Fuint 1) T.targets.
Proof. destruct g; vm_compute; repeat (first [left;reflexivity|right]). Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Lemma bit {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) g : exists b, Store.acc (id g) (lane_store view) = [::b].
Proof.
 exact (ActualEdgeSnapshot.ActualEdgeSnapshot.node_bit view (id g) (body g)
 (snode_is_pending _ _ _ (T.member _ (selected g)))
 (T.typed (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) (id g) (Fuint 1) (listed g))).
Qed.
Theorem frontier choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 exists accepted mmio memreq memresp mmioreq mmiodone released a b c,
 V.frontier_facts (view_types view) (lane_store view)
 (K.frontier accepted mmio memreq memresp mmioreq mmiodone released a b c).
Proof.
 move=> Init Trace.
 have [a [b [c State]]] := CSRPortIFUCacheStateBits.CSRPortIFUCacheStateBits.current
 choices init start xs phase previous sample states view Init Trace.
 have [accepted Accepted] := bit view Accept.
 have [mmio Mmio] := bit view MMIO.
 have [memreq Memreq] := bit view MemReq.
 have [memresp Memresp] := bit view MemResp.
 have [mmioreq Mmioreq] := bit view MMIOReq.
 have [mmiodone Mmiodone] := bit view MMIODone.
 have [released Released] := bit view Release.
 exists accepted,mmio,memreq,memresp,mmioreq,mmiodone,released,a,b,c.
 have Snap := ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 unfold V.frontier_facts,K.frontier.
 constructor; first (split; [exact (T.typed Snap 5591%num (Fuint 3) ltac:(unfold T.targets; by left))|exact State]).
 constructor; first (split; [exact (T.typed Snap (id Accept) (Fuint 1) (listed Accept))|exact Accepted]).
 constructor; first (split; [exact (T.typed Snap (id MMIO) (Fuint 1) (listed MMIO))|exact Mmio]).
 constructor; first (split; [exact (T.typed Snap (id MemReq) (Fuint 1) (listed MemReq))|exact Memreq]).
 constructor; first (split; [exact (T.typed Snap (id MemResp) (Fuint 1) (listed MemResp))|exact Memresp]).
 constructor; first (split; [exact (T.typed Snap (id MMIOReq) (Fuint 1) (listed MMIOReq))|exact Mmioreq]).
 constructor; first (split; [exact (T.typed Snap (id MMIODone) (Fuint 1) (listed MMIODone))|exact Mmiodone]).
 constructor; first (split; [exact (T.typed Snap (id Release) (Fuint 1) (listed Release))|exact Released]).
 constructor.
Qed.
Theorem actual choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 exists accepted mmio memreq memresp mmioreq mmiodone released a b c,
 V.frontier_facts (view_types view) (lane_store view)
 (K.frontier accepted mmio memreq memresp mmioreq mmiodone released a b c) /\
 Store.acc 5591%num (C.next_registers (view_state view)) =
 if is_zero (Store.acc 157%num (lane_store view))
 then C.fit (Fuint 3) (from_nat 3 (K.next accepted mmio memreq memresp mmioreq mmiodone released a b c)) else zeros 3.
Proof.
 move=> Init Trace.
 have [accepted [mmio [memreq [memresp [mmioreq [mmiodone [released [a [b [c Front]]]]]]]]]] :=
 frontier choices init start xs phase previous sample states view Init Trace.
 have [Typ Word] := K.control_value view accepted mmio memreq memresp mmioreq mmiodone released a b c
 5590%num (Fuint 3) (from_nat 3 (K.next accepted mmio memreq memresp mmioreq mmiodone released a b c))
 Front ltac:(unfold K.targets; by left).
 exists accepted,mmio,memreq,memresp,mmioreq,mmiodone,released,a,b,c.
 split; first exact Front.
 have Next := CSRPortIFUCacheStateRegister.CSRPortIFUCacheStateRegister.next_value view Typ.
 by rewrite Word in Next.
Qed.
Print Assumptions frontier.
Print Assumptions actual.
End CSRPortIFUCacheStep.
