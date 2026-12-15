From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 DUTIssueCaptureProgress EffectiveWriteIntent EXConsumeCaptureBindings.
Module EXConsumeCapture.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply NutProof.DUTIssueCaptureProgress.ICP.member_pending; cbn [NutProof.DUTIssueCaptureProgress.ICP.statements List.In]; tauto.
Ltac typ := apply NutProof.DUTIssueCaptureProgress.ICP.wire_type; cbn [NutProof.DUTIssueCaptureProgress.ICP.wires List.In]; tauto.
(* Actual EX output fire and actual WB input capture are the same event.
   This equation is independent of reset/flush validity priority. *)
Theorem consume_capture_equal {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8384%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
 Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have T52 : TE.vtyp (7952%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 by typ.
 have T53 : TE.vtyp (7953%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 by typ.
 have TO : TE.vtyp (8318%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 by typ.
 have [ready Ready] := NutProof.DUTIssueCaptureProgress.ICP.connection_bit choices phase previous inputs states view
   (7952%num) (@Econst VarOrder.T (Fuint 1) [::true])
   ltac:(cbn [NutProof.DUTIssueCaptureProgress.ICP.wires List.In]; tauto) ltac:(cbn [NutProof.DUTIssueCaptureProgress.ICP.statements List.In]; tauto).
 have Alias := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (7953%num) (7952%num) 1 ltac:(member) T53.
 have ReadyAlias : Store.acc (7953%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::ready].
 { rewrite Alias Ready. by destruct ready. }
 have [output Output] := NutProof.EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view (8318%num) (41702%num) ltac:(member) TO.
 have Consume := NutProof.EffectiveWriteIntent.EffectiveWriteIntent.band_value view (8384%num) (7953%num) (8318%num) ready output
   EXConsumeCaptureBindings.EXConsumeCaptureBindings.consume_pending T53 TO ReadyAlias Output.
 have Capture := NutProof.EffectiveWriteIntent.EffectiveWriteIntent.band_value view (8256%num) (8318%num) (7952%num) output ready
   ltac:(member) TO T52 Output Ready.
 by rewrite Consume Capture andbC.
Qed.
Theorem consume_capture_zero_equal {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (8384%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) =
 is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. by rewrite (consume_capture_equal view). Qed.
Print Assumptions consume_capture_equal.
Print Assumptions consume_capture_zero_equal.
End EXConsumeCapture.
