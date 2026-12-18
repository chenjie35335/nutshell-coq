From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 TLBExecution ActualEdgeSnapshot ForwardNodes RFPortJointZeroPath RFPortJointPipeHistory
 RFPortJointPipeCone MemoryQueueOccupancyCone MemoryDataQueuePorts MemoryWidthSignal MemoryWidthQueue.

From NutFixed Require Import MemoryWidthCapture RFPortJointNoAGates RFPortJointLaunch RFPortJointClockPins
 RFPortJointAlignFunc RFPortLoadHistoryControl.
Module MemoryWidthStorePulse.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes RFJointNoAGates CSRRead.
Definition fetch := controls (from_nat 3 1) [::true] [::false].
Lemma live:V.check_value_target 76070%num [::true] (V.run_value_flow fetch go).
Proof. vm_compute; reflexivity. Qed.
Definition selection:=[::lo_module_0_stmt_18305;lo_module_0_stmt_18306;lo_module_0_stmt_18332;
 lo_module_0_stmt_18336;lo_module_0_stmt_18337;lo_module_0_stmt_18482].
Definition part:=[::lo_module_0_stmt_17923;lo_module_0_stmt_17924;lo_module_0_stmt_17925;
 lo_module_0_stmt_17926;lo_module_0_stmt_17927].
Lemma selected:all (check_node dictionary) selection.
Proof. vm_compute;reflexivity. Qed.
Lemma test:all (check_node dictionary) part.
Proof. vm_compute;reflexivity. Qed.
Definition front x a:=[::(80153%num,(Fuint 3,zeros 3));(76071%num,(Fuint 1,[::true]));
 (76067%num,(Fuint 7,x));(80243%num,(Fuint 1,a))].
Definition final x:=[::(80169%num,(Fuint 7,x));(80174%num,(Fuint 1,[::true]))].
Lemma drive: all (fun x=>all (fun a=> ~~nth false x 5 ==>
 V.check_value_target 80173%num [::true] (V.run_value_flow (front x a) selection)) (words 1)) (words 7).
Proof. vm_compute;reflexivity. Qed.
Lemma width: all (fun x=>(extract 3 3 x == [::true]) ==>
 V.check_value_target 80519%num [::false] (V.run_value_flow (final x) part)) (words 7).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base dictionary TE.vtyp selection part go.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem whole: Store.acc 80153%num s=zeros 3 -> Store.acc 8367%num s=from_nat 3 1 ->
 is_zero (Store.acc 8409%num s)=false -> is_zero (Store.acc 8351%num s)=true ->
 nth false (Store.acc 8366%num s) 5=false ->
 extract 3 3 (C.fit (Fuint 7) (Store.acc 8366%num s))=[::true] ->
 Store.acc 80519%num s=[::false].
Proof.
 move=> Idle Unit Has Clear Safe Tag.
 have [v A]:=RFJointClockPins.bit _ (w8409 snap). rewrite A in Has. destruct v;last discriminate.
 have [f B]:=RFJointClockPins.bit _ (w8351 snap). rewrite B in Clear. destruct f;first discriminate.
 have G:V.frontier_facts te s fetch.
 { constructor;first exact (conj (wire snap _ _ t8367) Unit).
   constructor;first exact (conj (wire snap _ _ t8409) A).
   constructor;first exact (conj (wire snap _ _ t8351) B). constructor. }
 have Enable:Store.acc 76071%num s=[::true].
 { rewrite (path_value snap _ _ _ _ p76071) (V.checked_value_target_sound _ _ _ _ choices phase [::] te s G (equations snap _ go_ok) live). reflexivity. }
 have Size:=w8366 snap.
 have Fit:C.fit (Fuint 7) (Store.acc 8366%num s)=Store.acc 8366%num s.
 { by rewrite T.fit_uint_low -{1}Size low_size. }
 have Code:Store.acc 76067%num s=Store.acc 8366%num s by rewrite (path_value snap _ _ _ _ p76067) Fit.
 have [Ty Alt]:=RFJointLaunch.a80243 snap.
 have Sel:V.frontier_facts te s (front (Store.acc 8366%num s) (Store.acc 80243%num s)).
 { constructor;first exact (conj (wire snap _ _ RFJointLaunch.t80153) Idle).
   constructor;first exact (conj (wire snap _ _ t76071) Enable).
   constructor;first exact (conj (wire snap _ _ t76067) Code).
   constructor;first exact (conj Ty Logic.eq_refl). constructor. }
 have On:Store.acc 80174%num s=[::true].
 { have /implyP Q:=allP (allP drive _ (listed _ _ Size)) _ (listed _ _ Alt).
   rewrite (path_value snap _ _ _ _ RFJointLaunch.p80174)
    (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Sel (equations snap _ selected) (Q (negbT Safe))).
   reflexivity. }
 have F0:V.frontier_facts te s (final (Store.acc 8366%num s)).
 { constructor;first exact (conj (wire snap _ _ RFLoadControl.t80157) (Logic.eq_trans (RFJointAlignFunc.actual snap Idle) Fit)).
   constructor;first exact (conj (wire snap _ _ RFJointLaunch.t80174) On). constructor. }
 have /implyP W:=allP width _ (listed _ _ Size). rewrite Fit in Tag.
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s F0 (equations snap _ test) (W (introT eqP Tag))).
Qed.
Lemma valid:Store.acc 10149%num s=
 if is_zero (Store.acc 1808%num s) then [::false]
 else if is_zero (Store.acc 13%num s) then [::~~is_zero (Store.acc 11%num s)] else [::false].
Proof.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[G /andP[H /andP[I /andP[J K]]]]]]]]:=MemoryWidthCapture.nodes.
 have [t1823 v1823]:=CSRRead.read snap _ _ K Logic.eq_refl.
 rewrite /gate T.value_mux /blank ?T.value_ref ?T.value_literal in v1823.
 cbn [gate bin ref blank num E.type_of_fexpr] in t1823,v1823.
 change (TE.vtyp 1823%num te=Fuint 1) in t1823.
 have [t1811 v1811]:=CSRRead.read snap _ _ J Logic.eq_refl.
 rewrite /gate T.value_mux /blank ?T.value_ref ?T.value_literal in v1811.
 cbn [gate bin ref blank num E.type_of_fexpr] in t1811,v1811.
 rewrite t1823 in t1811 v1811.
 change (TE.vtyp 1811%num te=Fuint 1) in t1811.
 have [t1791 v1791]:=CSRRead.read snap _ _ I Logic.eq_refl.
 rewrite /gate T.value_mux /blank ?T.value_ref ?T.value_literal in v1791.
 cbn [gate bin ref blank num E.type_of_fexpr] in t1791,v1791.
 rewrite t1811 in t1791 v1791.
 change (TE.vtyp 1791%num te=Fuint 1) in t1791.
 have [t1790 v1790]:=CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite T.value_ref in v1790.
 cbn [gate bin ref blank num E.type_of_fexpr] in t1790,v1790.
 rewrite t1791 in t1790 v1790.
 change (TE.vtyp 1790%num te=Fuint 1) in t1790.
 have [t981 v981]:=CSRRead.read snap _ _ G Logic.eq_refl.
 rewrite T.value_ref in v981.
 cbn [gate bin ref blank num E.type_of_fexpr] in t981,v981.
 rewrite t1790 in t981 v981.
 change (TE.vtyp 981%num te=Fuint 1) in t981.

 rewrite (path_value snap _ _ _ _ (MemoryWidthCapture.transfer false)) /MemoryWidthCapture.src v981 v1790 v1791 v1811 v1823.
 by case:(is_zero (Store.acc 1808%num s));case:(is_zero (Store.acc 13%num s));case:(is_zero (Store.acc 11%num s)).
Qed.
End Runtime.
Print Assumptions whole.
Print Assumptions valid.
End MemoryWidthStorePulse.
