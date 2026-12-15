From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMTrapCSRBindings DUTTValCSRBindings.
From NutProof Require IMCExceptionTrapBindings IMCExceptionTrapUpdate IMCExceptionTrapMachine.
Import IMCExceptionTrapMachine.IMCExceptionTrapMachine.
Module IMCExceptionTrapNext.
Import IMCExceptionTrapBindings.IMCExceptionTrapBindings.
Import IMCExceptionTrapUpdate.IMCExceptionTrapUpdate.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque LoCircuit.LoCircuit.reg_ids lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation wires := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Local Notation nextregs := (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Local Notation typed := (field_type view).
Definition reset_mux (src: VarOrder.T) : fexpr VarOrder.T :=
 @Emux VarOrder.T (@Eref VarOrder.T 41544%num)
   (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T src).
Lemma update_next src dst :
 is_zero (Store.acc 41544%num wires)=true ->
 TE.vtyp src (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->
 (exists word, LoFormalExpr.LoFormalExpr.formal_value choices phase [::]
    (LoFormalExpr.LoFormalExpr.ConnectionBody dst) (reset_mux src) wires
    (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some word /\
    Store.acc dst nextregs=LoCircuit.LoCircuit.fit (Fuint 64) word) ->
 Store.acc dst nextregs = low 64 (Store.acc src wires).
Proof.
 move=>Reset Typ [word [Value Next]].
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (reset_mux src) choices phase [::]
   (LoFormalExpr.LoFormalExpr.ConnectionBody dst) wires
   (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 injection Value as Same. rewrite -Same in Next.
 unfold reset_mux in Next. rewrite value_mux !value_ref Reset in Next.
 cbn[LoFirrtl.type_of_fexpr] in Next. rewrite Typ in Next.
 change (Store.acc dst nextregs=LoCircuit.LoCircuit.fit (Fuint 64) (zext 0 (Store.acc src wires))) in Next.
 by rewrite Next zext0 fit_uint_low.
Qed.

Theorem machine_registers :
 is_zero (Store.acc 41544%num wires)=true -> is_zero (Store.acc 42680%num wires)=false ->
 is_zero (Store.acc 42784%num wires)=true -> Store.acc 42657%num wires=[::false] ->
 Store.acc 41885%num nextregs = low 64 (Store.acc 42794%num wires) /\
 Store.acc 41883%num nextregs = zext 60 (low 4 (Store.acc 42652%num wires)).
Proof.
 move=>Reset Trap Machine Irq.
 have EPC:=update_next 41990%num 41885%num Reset (typed 41990%num 64 Logic.eq_refl)
   (ActualRegisterLane.ActualRegisterLane.lane_driver_value view 41885%num 64 41545%num
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_prefix DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_suffix DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_prefix DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_suffix DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.driver DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_split DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_split DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.is_reg DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_before DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_after DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_after DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC false)).
 have Cause:=update_next 41992%num 41883%num Reset (typed 41992%num 64 Logic.eq_refl)
   (ActualRegisterLane.ActualRegisterLane.lane_driver_value view 41883%num 64 41545%num
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_prefix DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_suffix DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_prefix DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_suffix DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.driver DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_split DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_split DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.is_reg DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_before DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_after DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause false)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_after DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause false)).
 have [E C]:=mepc_mcause_arbitration view.
 rewrite Trap Machine in E C.
 rewrite EPC Cause E C !(low_low _ (leqnn 64)) (synchronous_cause view Irq).
 split;first reflexivity.
 have Size:size (zext 60 (low 4 (Store.acc 42652%num wires)))=64 by rewrite size_zext size_low.
 by rewrite -Size low_size.
Qed.
(* Reset also controls the mtval register. When clear is disabled,
   preserve the exact selected address including a misaligned LSU payload. *)
Theorem machine_tval_register :
 is_zero (Store.acc 41544%num wires)=true ->
 is_zero (Store.acc 42680%num wires)=false ->
 is_zero (Store.acc 42784%num wires)=true ->
 Store.acc 41881%num nextregs =
   if is_zero (Store.acc 42807%num wires)
   then low 64 (if is_zero (Store.acc 43598%num wires)
                then Store.acc 43596%num wires else Store.acc 43597%num wires)
   else zeros 64.
Proof.
 move=>Reset Trap Machine.
 have V:=update_next 41991%num 41881%num Reset (typed 41991%num 64 Logic.eq_refl)
   (ActualRegisterLane.ActualRegisterLane.lane_driver_value view 41881%num 64 41545%num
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
 have Update:=mtval_arbitration view. cbv beta zeta in Update.
 rewrite V Update Trap Machine.
 case:(is_zero (Store.acc 42807%num wires));last reflexivity.
 exact(low_low _ (leqnn 64)).
Qed.
End Actual.
Print Assumptions machine_registers.
Print Assumptions machine_tval_register.
End IMCExceptionTrapNext.
