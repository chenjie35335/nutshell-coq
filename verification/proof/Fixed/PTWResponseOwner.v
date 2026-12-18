From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot ActualWireNonzero
 CheckerRows CheckerWiring NonzeroBand XbarTags XbarResponseTagsActive XbarCacheResponse
 FakeCacheResponseState FakeCacheSourceOrigin.
Module PTWResponseOwner.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Inductive walker := Instruction | Data.
Definition client k := match k with Instruction=>XbarTags.XbarTags.IWalk|Data=>XbarTags.XbarTags.DWalk end.
Definition fire k : VarOrder.T := match k with Instruction=>5984%num|Data=>4282%num end.
Definition ready k : VarOrder.T := match k with Instruction=>5784%num|Data=>3644%num end.
Definition valid k : VarOrder.T := match k with Instruction=>5749%num|Data=>3607%num end.
Definition path k := match k with Instruction=>[::96779;102788;95018]|Data=>[::99331;102838;95022] end.
Definition positions := [::95581;97685].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_95581;lo_module_0_stmt_97685].
Definition fields : seq(VarOrder.T*nat):=[::(5784%num,1);(5749%num,1);(3644%num,1);(3607%num,1)].
Lemma selected : map(nth (@Sskip VarOrder.T)lo_module_0_stmts)positions=nodes.
Proof. vm_compute; reflexivity. Qed.
Lemma bounds : all(fun i=>i<size lo_module_0_stmts)positions.
Proof. vm_compute; reflexivity. Qed.
Lemma wires : all(fun p=>check_wire S.table S.base p.1 p.2)fields.
Proof. vm_compute; reflexivity. Qed.
Lemma response_path k : chain S.table S.base regs 1 (valid k) (XbarTags.XbarTags.response_id(client k)) (path k).
Proof. destruct k; vm_compute; reflexivity. Qed.
Lemma fire_member k : List.In (@Snode VarOrder.T (fire k)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T(ready k))(@Eref VarOrder.T(valid k)))) nodes.
Proof. destruct k; unfold nodes; [left|right;left]; reflexivity. Qed.
Lemma ready_member k : List.In (ready k,1) fields.
Proof. destruct k; unfold fields; [left|right;right;left]; reflexivity. Qed.
Lemma valid_member k : List.In (valid k,1) fields.
Proof. destruct k; unfold fields; [right;left|right;right;right;left]; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Lemma member st : List.In st nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -selected. apply(selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i M. exact(N.all_list_member _ _ _ _ bounds M).
Qed.
Theorem current k choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero(Store.acc(fire k)(lane_store view))=false ->
 is_zero(Store.acc 3436%num(lane_store view))=false /\
 Store.acc 7196%num(lane_store view)=XbarTags.XbarTags.word(client k).
Proof.
 move=> Init Trace Live.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have Left:=wire Snap (ready k) 1 (N.all_list_member _ _ _ _ wires (ready_member k)).
 have Right:=wire Snap (valid k) 1 (N.all_list_member _ _ _ _ wires (valid_member k)).
 have Node:=view_nodes view (fire k)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T(ready k))(@Eref VarOrder.T(valid k)))
 (snode_is_pending _ _ _ (member _ (fire_member k))).
 have[_ Valid]:=NonzeroBand.NonzeroBand.operands choices phase [::](view_types view)(lane_store view)
 (fire k)(ready k)(valid k) 1 1 Left Right Node Live.
 have Active:=ActualWireNonzero.ActualWireNonzero.upstream view 1 (valid k)
 (XbarTags.XbarTags.response_id(client k)) (path k) (response_path k) Valid.
 have[Source Inner]:=XbarResponseTagsActive.XbarResponseTagsActive.nonzero (client k) choices init start xs
 phase previous sample states view Init Trace Active.
 have Response:=XbarCacheResponse.XbarCacheResponse.relay view Inner.
 have[State _]:=FakeCacheResponseState.FakeCacheResponseState.actual choices init start xs
 phase previous sample states view Init Trace Response.
 split; last exact Source. by rewrite State.
Qed.
Theorem accepted k choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero(Store.acc(fire k)(lane_store view))=false ->
 FakeCacheSourceOrigin.FakeCacheSourceOrigin.captured choices start xs (XbarTags.XbarTags.word(client k)).
Proof.
 move=> Init Trace Live.
 have[Busy Source]:=current k choices init start xs phase previous sample states view Init Trace Live.
 have Origin:=FakeCacheSourceOrigin.FakeCacheSourceOrigin.observed choices init start xs
 phase previous sample states view Init Trace Busy.
 by rewrite Source in Origin.
Qed.
Print Assumptions current.
Print Assumptions accepted.
End PTWResponseOwner.
