From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts TypeFlowCertificates.
From NutProof Require DUTTValCSRBindings MscratchWriteOwnerSignal NutCoreValidIfEdgeTypes.
From NutProof Require IMCExceptionTrapBindings IMCExceptionTrapUpdate IMCExceptionTrapNext.
Module IMCExceptionTvalHold.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionTrapBindings.IMCExceptionTrapBindings.
Import IMCExceptionTrapNext.IMCExceptionTrapNext.
Definition retained_fields : seq (VarOrder.T*fgtyp) :=
 [::(43819%num,Fuint 64);(41881%num,Fuint 64);
    (43620%num,Fuint 64);(43619%num,Fuint 64);
    (43597%num,Fuint 64);(43596%num,Fuint 64);
    (42682%num,Fuint 64);(42681%num,Fuint 64)].
Definition checked := match result with
 | Some table => all (fun f=>TE.find f.1 table==Some f.2) retained_fields
 | None=>false end.
Lemma certificate : checked=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending
 TE.vtyp IMCExceptionTrapBindings.IMCExceptionTrapBindings.nodes
 NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table.
Ltac member := apply DUTTValCSRBindings.DUTTValCSRBindings.pending;
 cbn[DUTTValCSRBindings.DUTTValCSRBindings.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation wires := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Local Notation nextregs := (LoCircuit.LoCircuit.next_registers
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Lemma retained_type id : (id,Fuint 64) \in retained_fields ->
 TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have Check:=certificate. unfold checked in Check.
 case Run:result=>[table|] in Check;last discriminate.
 unfold result in Run.
 have Agree:=propagated_types_agree nodes
   (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (equations view)
   NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table table
   (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_initial_agreement view) Run.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ (id,Fuint 64) Check.
 apply Agree. apply/eqP. apply Found.
 move:Member. clear. elim: retained_fields=>[|a tail IH];first by [].
 rewrite in_cons. move/orP=>[/eqP E|H];first by subst a;left.
 right. exact(IH H).
Qed.
Lemma mux_retains dst guard written old :
 List.In (@Snode VarOrder.T dst (@Emux VarOrder.T (@Eref VarOrder.T guard)
   (@Eref VarOrder.T written) (@Eref VarOrder.T old)))
   (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 (written,Fuint 64) \in retained_fields -> (old,Fuint 64) \in retained_fields ->
 is_zero (Store.acc guard wires)=true ->
 Store.acc dst wires=low 64 (Store.acc old wires).
Proof.
 move=>In Written Old Guard.
 have [_ Value]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ In) Logic.eq_refl.
 rewrite value_mux !value_ref Guard in Value.
 cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (retained_type _ Written) (retained_type _ Old) in Value.
 change (Store.acc dst wires=LoCircuit.LoCircuit.fit (Fuint 64)
   (zext 0 (Store.acc old wires))) in Value.
 by rewrite Value zext0 fit_uint_low.
Qed.
(* Nontrapping branch of the local CSR transition. PF and misalignment
   facts are internal obligations on the actual upstream gates, not a new
   whole-run exception exclusion. The retained MTVAL is arbitrary. *)
Theorem machine_tval_hold :
 is_zero (Store.acc 41544%num wires)=true ->
 is_zero (Store.acc 42680%num wires)=true ->
 is_zero (Store.acc 43804%num wires)=true ->
 is_zero (Store.acc 43618%num wires)=true ->
 is_zero (Store.acc 43598%num wires)=true ->
 Store.acc 41881%num nextregs=low 64 (Store.acc 41881%num wires).
Proof.
 move=>Reset NoTrap NoWrite NoPF NoMis.
 have Guard:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left
   view 43820%num 43804%num 43825%num ltac:(member) NoWrite.
 have Soft:=mux_retains 43619%num 43820%num 43819%num 41881%num
   ltac:(member) Logic.eq_refl Logic.eq_refl Guard.
 have Page:=mux_retains 43596%num 43618%num 43620%num 43619%num
   ltac:(member) Logic.eq_refl Logic.eq_refl NoPF.
 have Mis:=mux_retains 42681%num 43598%num 43597%num 43596%num
   ltac:(member) Logic.eq_refl Logic.eq_refl NoMis.
 have Update:=mux_retains 41991%num 42680%num 42682%num 42681%num
   ltac:(member) Logic.eq_refl Logic.eq_refl NoTrap.
 have Next:=update_next view 41991%num 41881%num Reset
   (field_type view 41991%num 64 Logic.eq_refl)
   (ActualRegisterLane.ActualRegisterLane.lane_driver_value view
   (DUTTValCSRBindings.DUTTValCSRBindings.target DUTTValCSRBindings.DUTTValCSRBindings.MTVal false) 64 41545%num
   (DUTTValCSRBindings.DUTTValCSRBindings.decl_prefix DUTTValCSRBindings.DUTTValCSRBindings.MTVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.decl_suffix DUTTValCSRBindings.DUTTValCSRBindings.MTVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.drive_prefix DUTTValCSRBindings.DUTTValCSRBindings.MTVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.drive_suffix DUTTValCSRBindings.DUTTValCSRBindings.MTVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.driver DUTTValCSRBindings.DUTTValCSRBindings.MTVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.decl_split DUTTValCSRBindings.DUTTValCSRBindings.MTVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.drive_split DUTTValCSRBindings.DUTTValCSRBindings.MTVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.is_reg DUTTValCSRBindings.DUTTValCSRBindings.MTVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.decl_before DUTTValCSRBindings.DUTTValCSRBindings.MTVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.decl_after DUTTValCSRBindings.DUTTValCSRBindings.MTVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.drive_after DUTTValCSRBindings.DUTTValCSRBindings.MTVal false)).
 by rewrite Next Update Mis Page Soft !(low_low _ (leqnn 64)).
Qed.
End Actual.
Print Assumptions machine_tval_hold.
End IMCExceptionTvalHold.
