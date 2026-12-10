From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaReferenceActualChoice ReferenceMisaReadValues ReferenceMisaReadMath MscratchWDataReferenceMath MisaJointEffectHistory MisaPhysicalTimeline MisaPendingEffect MisaLowPrivilegeHold MscratchPendingEffect ParameterizedRFTransitionCone.
Module MisaActualNoChangeCompatibility.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=MscratchWDataReferenceMath.MscratchWDataReferenceMath.
Definition operand op store:=match op with S.RW|S.RS|S.RC=>Store.acc 20102%num store|_=>zext 59(Store.acc 21679%num store)end.
Definition read_old store:=ReferenceMisaReadMath.ReferenceMisaReadMath.read_value(Store.acc 14551%num store)(Store.acc 14662%num store).
Definition update_operand op store:=match op with
 |S.RW|S.RWI=>operand op store
 |S.RS|S.RSI=>orB(read_old store)(operand op store)
 |S.RC|S.RCI=>andB(read_old store)(invB(operand op store))end.
(* The actual path includes permission, address, zero-source and checker
   gates. A disabled write has no operand restriction. No final DUT/Ref
   equality is used to define the compatibility test. *)
Definition compatible store:=match S.choice_10205 store with
 |None=>true
 |Some op=>low 64(update_operand op store)==low 64(Store.acc 14662%num store)end.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem actual_operand_payload {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states)op:
 Store.acc 15513%num(A.lane_store view)=from_nat 12 769 ->
 Store.acc(S.data_id op)(A.lane_store view)=update_operand op(A.lane_store view).
Proof.
 move=>Address.
 have[ReadCI[ReadSI[ReadC ReadS]]]:=ReferenceMisaReadValues.ReferenceMisaReadValues.actual_read_values view Address.
 destruct op.
 - reflexivity.
 - rewrite(M.reference_csrrs view)ReadS. reflexivity.
 - rewrite(M.reference_csrrc view)ReadC. reflexivity.
 - exact(M.reference_csrrwi view).
 - rewrite(M.reference_csrrsi view)ReadSI. reflexivity.
 - rewrite(M.reference_csrrci view)ReadCI. reflexivity.
Qed.
(* Necessary and sufficient for this actual reference side effect to hold.
   It is an output characterization, not a new environment assumption. *)
Theorem actual_no_change_iff {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc 15513%num(A.lane_store view)=from_nat 12 769 ->
 (Store.acc 9848%num(A.lane_store view)=low 64(Store.acc 14662%num(A.lane_store view)) <->compatible(A.lane_store view)=true).
Proof.
 move=>Address.
 rewrite(S.actual_output_payload view)P.fit_uint_low.
 unfold compatible.
 case Choice:(S.choice_10205(A.lane_store view))=>[op|].
 - cbn[S.payload]. rewrite(actual_operand_payload view op Address).
   split;[move=>Equal;apply/eqP;exact Equal|move/eqP=>Equal;exact Equal].
 - cbn[S.payload]. by split.
Qed.
(* Reuse the real same-owner history alignment. Low privilege holds the DUT
   register while the complete six-operation reference path above supplies
   its exact maximal no-change test, without requiring machine mode. *)
Theorem same_owner_low_privilege_compatibility choices cycle states tokens origin events previous inputs
 (checker:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 oldphase oldprevious oldinputs oldstates
 (dut:V.edge_view choices oldphase oldprevious oldinputs oldstates)
 oldcycle exslot wbslot checkerslot id priv newest tail:
 MisaJointEffectHistory.MisaJointEffectHistory.history choices cycle states tokens origin events ->
 events=newest::MisaPendingEffect.MisaPendingEffect.actual_effect dut oldcycle exslot wbslot checkerslot::tail ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some id ->
 List.In priv[::0;1;2] ->Store.acc 41960%num(A.lane_store dut)=from_nat 2 priv ->
 Store.acc 15513%num(A.lane_store checker)=from_nat 12 769 ->
 exslot=Some id /\
 Store.acc 41912%num(A.lane_store checker)=C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store dut)) /\
 (Store.acc 9848%num(A.lane_store checker)=low 64(Store.acc 14662%num(A.lane_store checker)) <->compatible(A.lane_store checker)=true).
Proof.
 move=>History Events Checker Class Mode Address.
 have[foundNewest[target[foundTail[Shape[Owner[NoReset[Data[Delayed[Raw Valid]]]]]]]]]:=MisaPhysicalTimeline.MisaPhysicalTimeline.checker_effect_state choices cycle states tokens origin events previous inputs checker id History Checker.
 rewrite Events in Shape.
 have Same:=f_equal(fun xs:seq MscratchPendingEffect.MscratchPendingEffect.effect=>nth(MisaPendingEffect.MisaPendingEffect.actual_effect dut oldcycle exslot wbslot checkerslot)xs 1)Shape.
 cbn[nth]in Same. rewrite <-Same in Owner,NoReset,Delayed.
 change(exslot=Some id)in Owner.
 change((~~is_zero(Store.acc 41544%num(A.lane_store dut)))=false)in NoReset.
 have Reset:is_zero(Store.acc 41544%num(A.lane_store dut))=true.
 { case Zero:(is_zero(Store.acc 41544%num(A.lane_store dut)))in NoReset;first exact Zero. discriminate NoReset. }
 have Held:=MisaLowPrivilegeHold.MisaLowPrivilegeHold.low_mode_hold_any_address dut priv Class Mode Reset.
 change(Store.acc 41912%num(A.lane_store checker)=C.fit(Fuint 64)(Store.acc 41911%num(C.next_registers(V.view_state dut))))in Delayed.
 rewrite Held P.fit_idempotent in Delayed.
 exact(conj Owner(conj Delayed(actual_no_change_iff checker Address))).
Qed.
Print Assumptions actual_no_change_iff.
Print Assumptions same_owner_low_privilege_compatibility.
End MisaActualNoChangeCompatibility.
