From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 DUTIssueCaptureProgress EffectiveWriteIntent EXConsumeCaptureBindings.
Module EXConsumeCapture.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module C := LoCircuit.LoCircuit.
Module I := DUTIssueCaptureProgress.ICP.
Module E := EffectiveWriteIntent.EffectiveWriteIntent.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member := apply I.member_pending; cbn [I.statements List.In]; tauto.
Ltac typ := apply I.wire_type; cbn [I.wires List.In]; tauto.
(* Actual EX output fire and actual WB input capture are the same event.
   This equation is independent of reset/flush validity priority. *)
Theorem consume_capture_equal {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc (8384%num) (L.lane_store view) =
 Store.acc (8256%num) (L.lane_store view).
Proof.
 have T52 : TE.vtyp (7952%num) (V.view_types view) = Fuint 1 by typ.
 have T53 : TE.vtyp (7953%num) (V.view_types view) = Fuint 1 by typ.
 have TO : TE.vtyp (8318%num) (V.view_types view) = Fuint 1 by typ.
 have [ready Ready] := I.connection_bit choices phase previous inputs states view
   (7952%num) (@Econst VarOrder.T (Fuint 1) [::true])
   ltac:(cbn [I.wires List.In]; tauto) ltac:(cbn [I.statements List.In]; tauto).
 have Alias := L.lane_reference_connection view (7953%num) (7952%num) 1 ltac:(member) T53.
 have ReadyAlias : Store.acc (7953%num) (L.lane_store view) = [::ready].
 { rewrite Alias Ready. by destruct ready. }
 have [output Output] := E.connection_bit view (8318%num) (41702%num) ltac:(member) TO.
 have Consume := E.band_value view (8384%num) (7953%num) (8318%num) ready output
   EXConsumeCaptureBindings.EXConsumeCaptureBindings.consume_pending T53 TO ReadyAlias Output.
 have Capture := E.band_value view (8256%num) (8318%num) (7952%num) output ready
   ltac:(member) TO T52 Output Ready.
 by rewrite Consume Capture andbC.
Qed.
Theorem consume_capture_zero_equal {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (8384%num) (L.lane_store view)) =
 is_zero (Store.acc (8256%num) (L.lane_store view)).
Proof. by rewrite (consume_capture_equal view). Qed.
Print Assumptions consume_capture_equal.
Print Assumptions consume_capture_zero_equal.
End EXConsumeCapture.
