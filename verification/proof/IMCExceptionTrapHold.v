From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts TypeFlowCertificates.
From NutProof Require DUTMTrapCSRBindings MscratchWriteOwnerSignal NutCoreValidIfEdgeTypes.
From NutProof Require IMCExceptionTrapBindings IMCExceptionTrapUpdate IMCExceptionTrapNext.
Module IMCExceptionTrapHold.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionTrapBindings.IMCExceptionTrapBindings.
Import IMCExceptionTrapNext.IMCExceptionTrapNext.
Definition retained_fields : seq (VarOrder.T*fgtyp) :=
 [::(43826%num,Fuint 64);(41885%num,Fuint 64);
    (43971%num,Fuint 64);(41883%num,Fuint 64)].
Definition checked := match result with
 | Some table => all (fun f=>TE.find f.1 table==Some f.2) retained_fields
 | None=>false end.
Lemma certificate : checked=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending
 TE.vtyp IMCExceptionTrapBindings.IMCExceptionTrapBindings.nodes
 NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table.
Ltac member := apply DUTMTrapCSRBindings.DUTMTrapCSRBindings.pending;
 cbn[DUTMTrapCSRBindings.DUTMTrapCSRBindings.statements List.In];tauto.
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
(* The old CSR values are arbitrary. In particular this applies after a trap
   has stored a nonzero MEPC or MCAUSE, without resetting the machine. *)
Theorem machine_hold :
 is_zero (Store.acc 41544%num wires)=true ->
 is_zero (Store.acc 42680%num wires)=true ->
 is_zero (Store.acc 43804%num wires)=true ->
 Store.acc 41885%num nextregs=low 64 (Store.acc 41885%num wires) /\
 Store.acc 41883%num nextregs=low 64 (Store.acc 41883%num wires).
Proof.
 move=>Reset NoTrap NoWrite.
 have EPCGuard:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left
   view 43827%num 43804%num 43832%num ltac:(member) NoWrite.
 have CauseGuard:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left
   view 43972%num 43804%num 43977%num ltac:(member) NoWrite.
 have EPC:=mux_retains 42683%num 43827%num 43826%num 41885%num
   ltac:(member) Logic.eq_refl Logic.eq_refl EPCGuard.
 have Cause:=mux_retains 42685%num 43972%num 43971%num 41883%num
   ltac:(member) Logic.eq_refl Logic.eq_refl CauseGuard.
 have [E C]:=IMCExceptionTrapUpdate.IMCExceptionTrapUpdate.mepc_mcause_arbitration view.
 cbv beta zeta in E, C. rewrite NoTrap in E C. cbn[negb andb] in E, C.
 have Next k := update_next view (DUTMTrapCSRBindings.DUTMTrapCSRBindings.update k)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.reg k) Reset.
 have Driver k:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k false) 64 41545%num
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_prefix k false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_suffix k false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_prefix k false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_suffix k false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.driver k false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_split k false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_split k false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.is_reg k false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_before k false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_after k false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_after k false).
 have EN:=Next DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC
   (field_type view 41990%num 64 Logic.eq_refl)
   (Driver DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC).
 have CN:=Next DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause
   (field_type view 41992%num 64 Logic.eq_refl)
   (Driver DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause).
 rewrite EN CN E C EPC Cause !(low_low _ (leqnn 64)).
 split;reflexivity.
Qed.
End Actual.
Print Assumptions machine_hold.
End IMCExceptionTrapHold.
