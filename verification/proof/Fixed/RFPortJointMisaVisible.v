From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CSRZero CSRPortData CSRPortWindow CSRPortCursorBase CSRPortResetWarm
 RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow.
(* IRQPorts slice copied at SHA256 213282fd966e304134219f68d53f2cbc41716086ccc07cb8fcab598281b10fe3. *)
From NutFixed Require LatestVisibleWrite.
From NutFixed Require Import CSRPortIRQPorts CSRPortMisaStep CSRPortMisaHistory CSRPortIRQTrace
 CSRPortIRQCones CSRPortMisaPath CSRPortIRQMasks RegisterEdge CSRPortPCResolved77 CSRPortResetFacts.
From NutProof Require Import LoExpressionFacts.
Module RFJointMisaPaths.
Import CSRPortIRQWriteCones CSRPortIRQPorts.CSRPortIRQPorts
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
(* Project the actual 76683 / 76684 wires and the two independent operands
   from misa_paths. No anchor, compatible pair, or previous read relation. *)
Lemma reference_output choices phase te s c yes no a out :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s out
    (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T yes) (@Eref VarOrder.T no)) ->
 TE.vtyp yes te=Fuint 64 -> TE.vtyp no te=Fuint 64 -> active s c=false ->
 wire te s out a -> norm (Store.acc no s)=norm a.
Proof.
 move=> Eq Ty Tn Off [_ Out].
 have [_ V]:=CSRZero.CSRZero.node choices phase [::] te s _ _ Eq Logic.eq_refl.
 have E : LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T yes)
   (@Eref VarOrder.T no)) s te = choose s c (Store.acc yes s) (Store.acc no s).
 { unfold LoCircuit.LoCircuit.value. simpl. rewrite Ty Tn. by rewrite /choose /active /= !zext0. }
 rewrite E /choose Off in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite Ty Tn in V.
 (* The disabled synchronization mux preserves the normalized value. *)
 change (Store.acc out s=norm (Store.acc no s)) in V.
 exact (Logic.eq_trans (Logic.eq_sym V) Out).
Qed.

Lemma outputs choices phase te s:
 equations choices phase te s misa_slice -> widths te misa_widths ->
 TE.vtyp 76609%num te=Fuint 64 -> TE.vtyp 76610%num te=Fuint 64 ->
 TE.vtyp 11521%num te=Fuint 64 ->
 (Store.acc 76609%num s=norm (Store.acc 76609%num s) ->
    wire te s 76683%num (resolve (misa_port s) (Store.acc 76609%num s)) /\ wire te s 76684%num misa_reset) /\
 (Store.acc 76610%num s=norm (Store.acc 76610%num s) ->
    Store.acc 9898%num s=Store.acc 76610%num s) /\
 (Store.acc 11521%num s=misa_reset -> active s 10430%num=false ->
    CSRPortIRQMasks.CSRPortIRQMasks.misa_effects s -> Store.acc 10559%num s=misa_reset).
Proof.
 move=> E T Tv Td Tr. have All:=E. have Widths:=T.
 destruct T as [T9898 T].
 destruct T as [T9524 T].
 destruct T as [T8158 T].
 destruct T as [T8846 T].
 destruct T as [T76340 T].
 destruct T as [T10559 T].
 destruct T as [T12583 T].
 destruct T as [T41659 T].
 destruct T as [T41665 T].
 destruct T as [T41670 T].
 destruct T as [T41676 T].
 destruct T as [T41682 T].
 destruct T as [T41703 T].
 destruct T as [T11522 T].
 destruct T as [T10388 T].
 destruct T as [T79105 T].
 destruct E as [E76911 E].
 destruct E as [E76340 E].
 destruct E as [E8846 E].
 destruct E as [E8157 E].
 destruct E as [E8158 E].
 destruct E as [E9523 E].
 destruct E as [E9524 E].
 destruct E as [E9898 E].
 destruct E as [E41659 E].
 destruct E as [E41665 E].
 destruct E as [E41670 E].
 destruct E as [E41676 E].
 destruct E as [E41682 E].
 destruct E as [E41703 E].
 destruct E as [E11522 E].
 destruct E as [E20533 E].
 destruct E as [E41685 E].
 destruct E as [E41684 E].
 destruct E as [E41683 E].
 destruct E as [E41677 E].
 destruct E as [E41681 E].
 destruct E as [E41680 E].
 destruct E as [E41679 E].
 destruct E as [E41678 E].
 destruct E as [E41671 E].
 destruct E as [E41675 E].
 destruct E as [E41674 E].
 destruct E as [E41673 E].
 destruct E as [E41672 E].
 destruct E as [E41666 E].
 destruct E as [E41669 E].
 destruct E as [E41668 E].
 destruct E as [E41667 E].
 destruct E as [E41660 E].
 destruct E as [E41664 E].
 destruct E as [E41663 E].
 destruct E as [E41662 E].
 destruct E as [E41661 E].
 destruct E as [E41654 E].
 destruct E as [E41658 E].
 destruct E as [E41657 E].
 destruct E as [E41656 E].
 destruct E as [E41655 E].
 destruct E as [E41653 E].
 destruct E as [E41652 E].
 destruct E as [E13764 E].
 destruct E as [E12583 E].
 destruct E as [E10559 E].
 destruct E as [E10024 E].
 destruct E as [E13503 E].
 destruct E as [E13514 E].
 destruct E as [E13513 E].
 destruct E as [E13512 E].
 destruct E as [E13511 E].
 destruct E as [E13510 E].
 destruct E as [E13509 E].
 destruct E as [E13508 E].
 destruct E as [E13507 E].
 destruct E as [E13506 E].
 destruct E as [E13505 E].
 destruct E as [E13504 E].
 destruct E as [E13502 E].
 destruct E as [E13487 E].
 destruct E as [E13486 E].
 destruct E as [E13485 E].
 destruct E as [E12071 E].
 destruct E as [E10388 E].
 destruct E as [E12070 E].
 destruct E as [E79105 E].
 destruct E as [E76671 E].
 destruct E as [E79513 E].
 destruct E as [E79524 E].
 destruct E as [E79523 E].
 destruct E as [E79522 E].
 destruct E as [E79521 E].
 destruct E as [E79520 E].
 destruct E as [E79519 E].
 destruct E as [E79518 E].
 destruct E as [E79517 E].
 destruct E as [E79516 E].
 destruct E as [E79515 E].
 destruct E as [E79514 E].
 destruct E as [E79512 E].
 destruct E as [E76672 E].
 split.
 - move=> Old.
   have H76597:wire te s 76609%num (Store.acc 76609%num s):=conj Tv Old.
 have H79105 := leaf choices phase te s (79117%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79120%num)) (@Eref VarOrder.T (79119%num))) E79105 T79105.
 have H76671 := select choices phase te s (76683%num) (79118%num) (79117%num) (76609%num) _ _ E76671 H79105 H76597.
 have [CT79513 CV79513] := CSRZero.CSRZero.node choices phase [::] te s (79525%num) _ E79513 Logic.eq_refl.
 change (TE.vtyp (79525%num) te = Fuint 64) in CT79513.
 change ((Store.acc (79525%num) s) = [::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV79513.
 have [CT79524 CV79524] := CSRZero.CSRZero.node choices phase [::] te s (79536%num) _ E79524 Logic.eq_refl.
 change (TE.vtyp (79536%num) te = Fuint 1) in CT79524.
 change ((Store.acc (79536%num) s) = [::true]) in CV79524.
 have [CT79523 CV79523] := CSRZero.CSRZero.node choices phase [::] te s (79535%num) _ E79523 Logic.eq_refl.
 rewrite value_binary in CV79523. cbn [LoFirrtl.type_of_fexpr] in CT79523,CV79523.
 rewrite CT79524 in CT79523,CV79523.
 rewrite !value_ref CV79524 in CV79523.
 change (TE.vtyp (79535%num) te = Fuint 1) in CT79523.
 change ((Store.acc (79535%num) s) = [::true]) in CV79523.
 have [CT79522 CV79522] := CSRZero.CSRZero.node choices phase [::] te s (79534%num) _ E79522 Logic.eq_refl.
 change (TE.vtyp (79534%num) te = Fuint 19) in CT79522.
 change ((Store.acc (79534%num) s) = [::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV79522.
 have [CT79521 CV79521] := CSRZero.CSRZero.node choices phase [::] te s (79533%num) _ E79521 Logic.eq_refl.
 rewrite value_binary in CV79521. cbn [LoFirrtl.type_of_fexpr] in CT79521,CV79521.
 rewrite CT79523 CT79522 in CT79521,CV79521.
 rewrite !value_ref CV79523 CV79522 in CV79521.
 change (TE.vtyp (79533%num) te = Fuint 19) in CT79521.
 change ((Store.acc (79533%num) s) = [::true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV79521.
 have [CT79520 CV79520] := CSRZero.CSRZero.node choices phase [::] te s (79532%num) _ E79520 Logic.eq_refl.
 change (TE.vtyp (79532%num) te = Fuint 9) in CT79520.
 change ((Store.acc (79532%num) s) = [::false;false;false;false;false;false;false;false;true]) in CV79520.
 have [CT79519 CV79519] := CSRZero.CSRZero.node choices phase [::] te s (79531%num) _ E79519 Logic.eq_refl.
 rewrite value_binary in CV79519. cbn [LoFirrtl.type_of_fexpr] in CT79519,CV79519.
 rewrite CT79521 CT79520 in CT79519,CV79519.
 rewrite !value_ref CV79521 CV79520 in CV79519.
 change (TE.vtyp (79531%num) te = Fuint 19) in CT79519.
 change ((Store.acc (79531%num) s) = [::true;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;true]) in CV79519.
 have [CT79518 CV79518] := CSRZero.CSRZero.node choices phase [::] te s (79530%num) _ E79518 Logic.eq_refl.
 change (TE.vtyp (79530%num) te = Fuint 21) in CT79518.
 change ((Store.acc (79530%num) s) = [::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV79518.
 have [CT79517 CV79517] := CSRZero.CSRZero.node choices phase [::] te s (79529%num) _ E79517 Logic.eq_refl.
 rewrite value_binary in CV79517. cbn [LoFirrtl.type_of_fexpr] in CT79517,CV79517.
 rewrite CT79519 CT79518 in CT79517,CV79517.
 rewrite !value_ref CV79519 CV79518 in CV79517.
 change (TE.vtyp (79529%num) te = Fuint 21) in CT79517.
 change ((Store.acc (79529%num) s) = [::true;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;true;false;true]) in CV79517.
 have [CT79516 CV79516] := CSRZero.CSRZero.node choices phase [::] te s (79528%num) _ E79516 Logic.eq_refl.
 change (TE.vtyp (79528%num) te = Fuint 13) in CT79516.
 change ((Store.acc (79528%num) s) = [::false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV79516.
 have [CT79515 CV79515] := CSRZero.CSRZero.node choices phase [::] te s (79527%num) _ E79515 Logic.eq_refl.
 rewrite value_binary in CV79515. cbn [LoFirrtl.type_of_fexpr] in CT79515,CV79515.
 rewrite CT79517 CT79516 in CT79515,CV79515.
 rewrite !value_ref CV79517 CV79516 in CV79515.
 change (TE.vtyp (79527%num) te = Fuint 21) in CT79515.
 change ((Store.acc (79527%num) s) = [::true;false;false;false;false;false;false;false;true;false;false;false;true;false;false;false;false;false;true;false;true]) in CV79515.
 have [CT79514 CV79514] := CSRZero.CSRZero.node choices phase [::] te s (79526%num) _ E79514 Logic.eq_refl.
 change (TE.vtyp (79526%num) te = Fuint 3) in CT79514.
 change ((Store.acc (79526%num) s) = [::false;false;true]) in CV79514.
 have [CT79512 CV79512] := CSRZero.CSRZero.node choices phase [::] te s (79524%num) _ E79512 Logic.eq_refl.
 rewrite value_binary in CV79512. cbn [LoFirrtl.type_of_fexpr] in CT79512,CV79512.
 rewrite CT79515 CT79514 in CT79512,CV79512.
 rewrite !value_ref CV79515 CV79514 in CV79512.
 change (TE.vtyp (79524%num) te = Fuint 21) in CT79512.
 change ((Store.acc (79524%num) s) = [::true;false;true;false;false;false;false;false;true;false;false;false;true;false;false;false;false;false;true;false;true]) in CV79512.
 have [CT76672 CV76672] := CSRZero.CSRZero.node choices phase [::] te s (76684%num) _ E76672 Logic.eq_refl.
 rewrite value_binary in CV76672. cbn [LoFirrtl.type_of_fexpr] in CT76672,CV76672.
 rewrite CT79513 CT79512 in CT76672,CV76672.
 rewrite !value_ref CV79513 CV79512 in CV76672.
 change (TE.vtyp (76684%num) te = Fuint 64) in CT76672.
 change ((Store.acc (76684%num) s) = [::true;false;true;false;false;false;false;false;true;false;false;false;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV76672.
 have H76672 : wire te s (76684%num) misa_reset := conj CT76672 CV76672.
   split;last exact H76672.
   unfold misa_port. rewrite !CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact H76671.
 split.
 - move=> Delayed.
   have H76598:wire te s 76610%num (Store.acc 76610%num s):=conj Td Delayed.
 have H76911 := alias choices phase te s (76923%num) (76610%num) _ E76911 H76598.
 have H76340 := connect choices phase te s (76352%num) (76923%num) _ E76340 T76340 H76911.
 have H8846 := connect choices phase te s (8846%num) (76352%num) _ E8846 T8846 H76340.
 have H8157 := alias choices phase te s (8157%num) (8846%num) _ E8157 H8846.
 have H8158 := connect choices phase te s (8158%num) (8157%num) _ E8158 T8158 H8157.
 have H9523 := alias choices phase te s (9523%num) (8158%num) _ E9523 H8158.
 have H9524 := connect choices phase te s (9524%num) (9523%num) _ E9524 T9524 H9523.
 have H9898 := connect choices phase te s (9898%num) (9524%num) _ E9898 T9898 H9524.
   exact (Logic.eq_trans (proj2 H9898) (Logic.eq_sym Delayed)).
 move=> Reset No Effect.
 have Full:Store.acc 11521%num s=norm (Store.acc 11521%num s) by rewrite Reset.
 have [_ [_ Hold]]:=CSRPortMisaPath.CSRPortMisaPath.paths choices phase te s All Widths Tr Full No Effect.
 have Same:=reference_output choices phase te s _ _ _ _ _ E12070 T10388 T12583 No Hold.
 destruct E10559 as [raw [Eraw D]].
 change (Some (Store.acc 12583%num s)=Some raw) in Eraw.
 rewrite -(Some_inj Eraw) T10559 in D.
 change (Store.acc 10559%num s=norm (Store.acc 12583%num s)) in D.
 by rewrite D Same Reset.
Qed.
End RFJointMisaPaths.
(* Audit RFJointMisaPaths.outputs. *)
Module RFJointMisaLedger.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortIRQBindings CSRPortIRQPorts.CSRPortIRQPorts CSRPortIRQTrace.CSRPortIRQTrace
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Definition issued x:=if reset x then Some misa_reset else misa_port x.
Definition visible past:=LatestVisibleWrite.final_writes_equal_reset issued norm misa_reset past.
Definition replay past:=LatestVisibleWrite.latest issued norm misa_reset past.
Lemma normalized past: norm (replay past)=replay past.
Proof.
 induction past as [|a past IH];first reflexivity.
 unfold replay in IH |- *. cbn [LatestVisibleWrite.latest]. case:(issued a)=>[word|];last exact IH.
 exact (twice _).
Qed.
Section Edge.
Context {choices phase prev sample state}
 (v:edge_view choices phase prev sample state)
 (Eval:R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state).
Local Notation x:=(lane_store v).
Local Notation te:=(view_types v).
Lemma input_view :
 CSRPortIRQWriteEvaluation.view choices phase te (view_initial_store v) x.
Proof.
 have Valid:=successful_eval_valid_sample choices phase 1 [::lo_module_0] 0%num [::]
   prev sample false state lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Eval.
 exact (CSRPortIRQWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid (view_settle v)).
Qed.
Lemma outputs :
 (Store.acc 76609%num x=norm (Store.acc 76609%num x) ->
    wire te x 76683%num (resolve (misa_port x) (Store.acc 76609%num x)) /\ wire te x 76684%num misa_reset) /\
 (Store.acc 76610%num x=norm (Store.acc 76610%num x) ->
    Store.acc 9898%num x=Store.acc 76610%num x) /\
 (Store.acc 11521%num x=misa_reset -> Store.acc 10559%num x=misa_reset).
Proof.
 have [_ [W [_ [E1 _]]]]:=input_view.
 have [Types Ws]:=widths_cat te CSRPortIRQWriteCertificate.reg_widths _ W.
 have [_ Rest]:=widths_cat te CSRPortIRQWriteCones.satp_widths _ Ws.
 have [W1 _]:=widths_cat te CSRPortIRQWriteCones.misa_widths _ Rest.
 have [D [L R0]]:=RFJointMisaPaths.outputs choices phase te x E1 W1
    (proj1 (proj2 (proj2 Types))) (proj1 (proj2 (proj2 (proj2 Types))))
    (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))))))).
 split;first exact D. split;first exact L.
 move=> S0.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have Good:=CSRPortIRQMasks.CSRPortIRQLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortIRQMasks.CSRPortIRQLocal.good (view_root v) in Good.
 exact (R0 S0 No (proj1 (proj2 (proj2 Good)))).
Qed.
Lemma carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76609%num x=Store.acc 76609%num (C.next_registers old) /\
 Store.acc 76610%num x=Store.acc 76610%num (C.next_registers old) /\
 Store.acc 11521%num x=Store.acc 11521%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 input_view.
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76609%num ltac:(do 2 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ misa_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76610%num ltac:(do 3 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ misa_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11521%num ltac:(do 9 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ misa_spec_binding Curr)).
Qed.
Lemma update :
 Store.acc 76609%num x=norm (Store.acc 76609%num x) ->
 Store.acc 76609%num (C.next_registers (view_state v)) =
    norm (resolve (issued x) (Store.acc 76609%num x)).
Proof.
 move=> Good. have [Data Boot]:=proj1 outputs Good.
 have Driver:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    misa_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Port:=Logic.eq_trans Driver (mux te x 76042%num 76684%num 76683%num _ _ Boot Data).
 rewrite Port /issued /reset. by case:(active x 76042%num).
Qed.
Lemma delay :
 Store.acc 76610%num (C.next_registers (view_state v))=norm (Store.acc 76609%num x).
Proof.
 exact (CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    misa_delay_binding (view_drives v) (view_fits v) Logic.eq_refl).
Qed.
End Edge.
(* Empty cycle history has not yet sampled reset. Every nonempty
   generated prefix does sample it. Thus an unselected port after the
   first sample holds the last effective write, including a reset. *)
Theorem history choices input initial xs final past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true=Some initial ->
 RFObservation.logged choices initial xs final past ->
 RFJointMode.high xs ->
 exists state,C.state_at [::] final=Some state /\
   Store.acc 76609%num (C.next_registers state)=
   match xs with [::]=>zeros 64 | _::_=>replay past end.
Proof.
 move=> Init Log. induction Log as [|p prev prior sample states st Log IH Eval Root].
 - move=> _. have [next [Here [s [i [env [Open [_ [_ Fin]]]]]]]]:=
      RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Init.
   have [_ [Z _]]:=CSRPortIRQStep.misa_initialize choices F.Initial None _ _ _ _ _ Logic.I Open.
   exists next. split;first exact Here. change (C.next_registers next = i) in Fin. by rewrite Fin.
 move=> High. have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 have Earlier:RFJointMode.high p by destruct p;[exact Logic.I|exact High].
 have [old [Top Held]]:=IH Earlier.
 have Read:=Logic.eq_trans (proj1 (carry v Eval old Top)) Held.
 have Fit:Store.acc 76609%num (lane_store v)=norm (Store.acc 76609%num (lane_store v)).
 { rewrite Read. destruct p as [|first rest];first reflexivity.
   exact (Logic.eq_sym (normalized prior)). }
 exists (view_state v). split;first exact (view_root v).
 rewrite (update v Eval Fit).
 change (norm (resolve (issued (lane_store v)) (Store.acc 76609%num (lane_store v)))=
    match rcons p sample with [::]=>zeros 64 | _::_=>replay (lane_store v::prior) end).
 destruct p as [|first rest].
 - have [current [Here [Reset _]]]:=CSRPortResetFacts.CSRPortResetFacts.sample_reset _ _ _ _ _ _ _ Eval High.
   rewrite (view_root v) in Here. have S0:=Some_inj Here. subst current.
   change (reset (lane_store v)=true) in Reset.
   unfold replay. cbn [LatestVisibleWrite.latest]. by rewrite /issued Reset.
 rewrite Read. unfold replay. cbn [LatestVisibleWrite.latest].
 case:(issued (lane_store v))=>[payload|];first reflexivity.
 exact (normalized prior).
Qed.
Lemma observed_row : List.In CSR_misa rows.
Proof. do 38 right; by left. Qed.
Lemma no_samples choices initial prev stores :
 RFObservation.logged choices initial [::] prev stores -> prev=initial.
Proof.
 move=> First. remember [::] as empty eqn:E in First.
 destruct First as [|prefix previous past sample states st Log Eval Root];first reflexivity.
 have Size:=f_equal (@size C.sample) E. rewrite size_rcons in Size. discriminate Size.
Qed.
Section Terminal.
Context {choices inputs result} (Run:generated_lo_run choices inputs=Some result).
Variable initial:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Variable state:C.module_state.
Variable te:TE.env.
Hypothesis Snap:S.snapshot choices (R.observation_phase inputs) (C.final_state result) state te.
Lemma observed past :
 RFObservation.logged choices initial (samples inputs) (C.final_state result) past ->
 enabled CSR_misa choices (R.observation_phase inputs) state ->
 Store.acc 9898%num (C.current_values state)=replay (behead (behead past)) /\
 Store.acc 10559%num (C.current_values state)=misa_reset.
Proof.
 move=> Log On.
 have Commit:=CSRPortResetFacts.CSRPortResetFacts.selected_commit CSR_misa 10025%num
   choices (R.observation_phase inputs) state Logic.eq_refl On.
 have Active:is_zero (Store.acc 8990%num (C.current_values state))=false.
 { case D:(is_zero (Store.acc 8990%num (C.current_values state)));last reflexivity.
   by rewrite (CSRPortResetFacts.CSRPortResetFacts.rooted Snap D) in Commit. }
 have [q [older Shape]]:=CSRPortPCResolved77.CSRPortPCResolved77.live _ _ _ _ _ _ _
    Init Log (S.root Snap) Active.
 subst past.
 have [ys [mid [k [u [Before [Here [Whole EndEval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [xs [prev [j [w [First [_ [Prefix MidEval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 have Tail:=view_root u. rewrite (S.root Snap) in Tail. have Same:=Some_inj Tail. rewrite Same in Active |- *.
 have Start:=RFJointMode.startup _ _ _ Run. rewrite Whole Prefix in Start.
 have Nonempty:xs<>[::].
 { move=> Nil. subst xs. have X:=no_samples _ _ _ _ First.
   subst prev. rewrite Prefix in EndEval.
   have [_ High]:=CSRPortResetWarm.CSRPortResetWarm.startup _ _ _ Init.
   have Off:=proj2 (High _ _ MidEval) _ _ EndEval.
   by rewrite (Off _ (view_root u)) in Active. }
 have H:RFJointMode.high xs by destruct xs;[exact Logic.I|exact Start].
 have [old [Top Read]]:=history _ _ _ _ _ _ Init First H.
 have Saved:=proj2 (RFJointMode.history _ _ _ _ _ _ Init First H).
 have Old:Store.acc 76609%num (C.next_registers old)=replay older /\
    CSRPortMisaStep.CSRPortMisaStep.saved misa_reset prev.
 { destruct xs as [|a rest];first exact (False_rect _ (Nonempty Logic.eq_refl)).
   exact (conj Read Saved). }
 have [spec [Root Reset]]:=proj1 (CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ (proj2 Old) MidEval).
 rewrite (view_root w) in Root. have R0:=Some_inj Root. subst spec.
 have [A _]:=carry w MidEval old Top.
 have [_ [B D]]:=carry u EndEval _ (view_root w).
 have Delay:Store.acc 76610%num (lane_store u)=replay older.
 { rewrite B (delay w) A (proj1 Old). exact (normalized _). }
 have Good:Store.acc 76610%num (lane_store u)=norm (Store.acc 76610%num (lane_store u))
    by rewrite Delay normalized.
 have [_ [Left Right]]:=outputs u EndEval.
 split;first exact (Logic.eq_trans (Left Good) Delay).
 exact (Right (Logic.eq_trans D Reset)).
Qed.
Lemma local_iff stores :
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 (property CSR_misa choices (R.observation_phase inputs) (C.final_state result) <->
   (enabled CSR_misa choices (R.observation_phase inputs) state ->
     visible (behead (behead stores)))).
Proof.
 move=> Log. split.
 - move=> Check On. have [A B]:=observed stores Log On.
   have L:size (Store.acc 9898%num (C.current_values state))=64.
   { rewrite A -(normalized (behead (behead stores))) /norm fit_uint_low size_low. reflexivity. }
   have W:size (Store.acc 10559%num (C.current_values state))=64 by rewrite B.
   have Matched:=CheckerRowsExact.CheckerRowsExact.operands_necessary Snap CSR_misa observed_row L W Check On.
   exact (proj1 (LatestVisibleWrite.latest_reset_iff issued norm misa_reset _)
      (Logic.eq_trans (Logic.eq_sym A) (Logic.eq_trans Matched B))).
 move=> Seen. apply (CheckerRows.CheckerRows.from_operands Snap CSR_misa observed_row).
 move=> On. have [A B]:=observed stores Log On.
 exact (Logic.eq_trans A (Logic.eq_trans
    (proj2 (LatestVisibleWrite.latest_reset_iff issued norm misa_reset _) (Seen On)) (Logic.eq_sym B))).
Qed.
End Terminal.
Definition scope choices inputs result:=
 forall initial stores state,ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 enabled CSR_misa choices (R.observation_phase inputs) state ->
 visible (behead (behead stores)).
Theorem run_iff choices inputs result :
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_43_44 choices
  (R.observation_phase inputs) (C.final_state result) <-> scope choices inputs result).
Proof.
 move=> Run. have [st [te Snap]]:=S.observed _ _ _ Run.
 split.
 - move=> Check initial stores state Init Log Root.
   rewrite (S.root Snap) in Root. have E:=Some_inj Root. subst state.
   exact (proj1 (local_iff Run initial Init st te Snap stores Log) Check).
 move=> Policy.
 have [state [stores [Here [[start [Init Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 exact (proj2 (local_iff Run start Init st te Snap stores Log) (Policy start stores st Init Log (S.root Snap))).
Qed.
(* Audit RFJointMisaLedger.history. *)
(* Audit RFJointMisaLedger.observed. *)
(* Audit RFJointMisaLedger.run_iff. *)
End RFJointMisaLedger.

Definition misa_visible_audit :=
 (@RFJointMisaPaths.outputs,
  @RFJointMisaLedger.history,
  @RFJointMisaLedger.observed,
  @RFJointMisaLedger.run_iff).
Print Assumptions misa_visible_audit.
