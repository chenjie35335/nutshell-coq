From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath PCPortRegisters CSRPortDecode.
From NutFixed Require Import PCPortQueue.
From NutFixed Require Import CSRPortEventQueueBanks CSRPortEventQueueRead CSRPortEventQueuePushTypes.
From NutFixed Require Import CSRPortEventQueuePush.
From NutFixed Require Import CSRPortEventQueueStep CSRPortQueueCursor.
From NutFixed Require Import RFPortObservation RFPortCSRHistory CSRPortHistoryExtras ActualEdgeSnapshot.
From NutFixed Require CSRPortEventOrigin CSRPortEventCapture CSRPortEventBanks.
From NutFixed Require Import CSRPortData CSRPortEventPacket CSRPortEventPacked CSRPortEventTrace
 CSRPortIllegal CSRPortLocal CSRPortALU CSRPortIdleControl CSRPortIdleWiring CSRPortSystemActive
 EventPortVector EventPortSources CSRPortTrapPulse CSRPortModeTime RFPortRun.
From NutFixed Require Import CSRPortAsyncBits CSRPortEventRequests MemoryExceptionRunScope RFPortJointWindow.
From NutFixed Require Import RFPortJointEventVisible EventPortCommit MemoryEventActual.
From NutFixed Require Import EventReplayFlags EventReplaySelectors EventReplayOpcodes
 CSRPortFetchPage ForwardNodes.
From NutFixed Require Import PCPortRegisters EventReplayProgram EventReplayRecognizeWord EventReplayLane
 EventReplayPrivilege EventReplayWalk MemoryLaneReports MemoryDataAddressReference MemoryPayloadAddress
 MemoryPayloadBlend MemoryPayloadDestination MemoryPayloadOpcode CSRPortModeLogic.
From NutFixed Require Import EventReplayVM EventReplayRights EventReplayAccess EventReplaySuperpage EventReplaySystem CSRPortModeHistory.
Module EventReplayDetail.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryDataAddressReference.MemoryDataAddressReference EventPortVector.EventPortVector.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation original:=EventReplayProgram.pick.
Local Notation mode:=CSRPortModeLogic.CSRPortModeLogic.reference.
Local Notation active:=ForwardNodes.CSRRead.enabled.
Local Notation lanes:=MemoryPayloadAddress.rows.
Definition select s old word n:=
 let b:=if n==59893%num then mode old==from_nat 2 3 else
 if n==59895%num then mode old==from_nat 2 1 else
 if n==59896%num then mode old==from_nat 2 0 else original s word n true false in
 fun x y:bool=>if b then x else y.
Definition illegal s old word:=
 EventReplaySystem.illegal (mode old) (Store.acc 21061%num s) word (~~EventReplayRecognizeWord.recognized word).
Definition fold_ecall_u (c0 c1 c2 c3 c4:bool->bool->bool):=
 let q70623:=false in
 let q70627:=c0 true q70623 in
 let q70626:=c1 q70623 q70627 in
 let q70625:=c2 q70623 q70626 in
 let q70624:=c3 q70625 q70623 in
 let q70622:=c4 q70624 q70623 in
 let q70621:=q70622 in q70621.
Definition ecall_u (s old:Store.t) (word:bits):=
 let q70623:=false in
 let q70627:=select s old word 59896%num true q70623 in
 let q70626:=select s old word 59895%num q70623 q70627 in
 let q70625:=select s old word 59893%num q70623 q70626 in
 let q70624:=select s old word 59887%num q70625 q70623 in
 let q70622:=select s old word 11610%num q70624 q70623 in
 let q70621:=q70622 in q70621.
Definition fold_ecall_s (c0 c1 c2 c3:bool->bool->bool):=
 let q70616:=false in
 let q70619:=c0 true q70616 in
 let q70618:=c1 q70616 q70619 in
 let q70617:=c2 q70618 q70616 in
 let q70615:=c3 q70617 q70616 in
 let q70614:=q70615 in q70614.
Definition ecall_s (s old:Store.t) (word:bits):=
 let q70616:=false in
 let q70619:=select s old word 59895%num true q70616 in
 let q70618:=select s old word 59893%num q70616 q70619 in
 let q70617:=select s old word 59887%num q70618 q70616 in
 let q70615:=select s old word 11610%num q70617 q70616 in
 let q70614:=q70615 in q70614.
Definition fold_ecall_m (c0 c1 c2:bool->bool->bool):=
 let q70610:=false in
 let q70612:=c0 true q70610 in
 let q70611:=c1 q70612 q70610 in
 let q70609:=c2 q70611 q70610 in
 let q70608:=q70609 in q70608.
Definition ecall_m (s old:Store.t) (word:bits):=
 let q70610:=false in
 let q70612:=select s old word 59893%num true q70610 in
 let q70611:=select s old word 59887%num q70612 q70610 in
 let q70609:=select s old word 11610%num q70611 q70610 in
 let q70608:=q70609 in q70608.
Definition authorized s h pte r:=
 [&& h!=from_nat 2 3,
 EventReplayAccess.allow (EventReplayAccess.isload r) (EventReplayVM.effective_mode s)
   (Store.acc 21061%num s) pte & ~~EventReplaySuperpage.misaligned h pte].
Definition refusal s word h pte r:=MemoryPayloadOpcode.selected (MemoryDataAddressReference.MemoryDataAddressReference.decode r) word &&
 (EventReplayVM.eligible r s && ~~authorized s h pte r).
Definition exceptions s old word h pte (missing:bool):=Mask
 (EventReplayProgram.instruction_alignment s word) false (illegal s old word)
 (EventReplayProgram.breakpoint s word)
 (has (EventReplayLane.unaligned s word) (lanes true)) false
 (has (EventReplayLane.unaligned s word) (lanes false)) false
 (ecall_u s old word) (ecall_s s old word) false (ecall_m s old word)
 missing (has (refusal s word h pte) (lanes true))
 false (has (refusal s word h pte) (lanes false)).
Section Current.
Context {choices pa pb prev i a j b}
 (w:edge_view choices pa prev i a) (u:edge_view choices pb a j b).
Local Notation s:=(lane_store u).
Local Notation old:=(lane_store w).
Local Notation word:=(Store.acc 19145%num s).
Local Notation snap:=(PCPortRegisters.PCPortRegisters.snap u).
Hypothesis Live:is_zero (Store.acc 11610%num s)=false.
Lemma special n:select s old word n=original s word n.
Proof.
 rewrite /select.
 have [M [S0 U]]:=EventReplayPrivilege.previous w u.
 case A:(n==59893%num).
 - rewrite (eqP A). change ((fun x y:bool=>if mode old==from_nat 2 3 then x else y)=
      (fun x y:bool=>if ~~is_zero (Store.acc 59893%num s) then x else y)).
   rewrite M. by case:(_==_).
 case B:(n==59895%num).
 - rewrite (eqP B). change ((fun x y:bool=>if mode old==from_nat 2 1 then x else y)=
      (fun x y:bool=>if ~~is_zero (Store.acc 59895%num s) then x else y)).
   rewrite S0. by case:(_==_).
 case C0:(n==59896%num).
 - rewrite (eqP C0). change ((fun x y:bool=>if mode old==from_nat 2 0 then x else y)=
      (fun x y:bool=>if ~~is_zero (Store.acc 59896%num s) then x else y)).
   rewrite U. by case:(_==_).
 rewrite /original. case:(if n==11610%num then true else if n \in EventReplayOpcodes.targets
 then EventReplayOpcodes.selected n word else ~~is_zero (Store.acc n s));reflexivity.
Qed.
Lemma illegal_value:illegal s old word=EventReplayProgram.illegal s word.
Proof.
 have On:active s 11610%num=true by rewrite /active Live.
 have E:=EventReplayRecognizeWord.actual snap On.
 change (active s 50243%num= ~~EventReplayRecognizeWord.recognized word) in E.
 have G:=EventReplaySystem.actual snap On.
 change (EventReplayFlags.illegal s=EventReplaySystem.illegal (Store.acc 19164%num s)
   (Store.acc 21061%num s) word (active s 50243%num)) in G.
 have R:=EventReplayProgram.recover_illegal snap Live.
 change (EventReplayProgram.illegal s word=EventReplayFlags.illegal s) in R.
 rewrite /illegal R G E (CSRPortModeHistory.CSRPortModeHistory.carry_ref w u).
 reflexivity.
Qed.
Local Opaque select EventReplayProgram.pick EventReplayOpcodes.selected.
Lemma ecall_u_value:ecall_u s old word=EventReplayProgram.ecall_u s word.
Proof.
 change (fold_ecall_u (select s old word 59896%num) (select s old word 59895%num) (select s old word 59893%num) (select s old word 59887%num) (select s old word 11610%num)=
   fold_ecall_u (original s word 59896%num) (original s word 59895%num) (original s word 59893%num) (original s word 59887%num) (original s word 11610%num)).
 rewrite !special. reflexivity.
Qed.
Lemma ecall_s_value:ecall_s s old word=EventReplayProgram.ecall_s s word.
Proof.
 change (fold_ecall_s (select s old word 59895%num) (select s old word 59893%num) (select s old word 59887%num) (select s old word 11610%num)=
   fold_ecall_s (original s word 59895%num) (original s word 59893%num) (original s word 59887%num) (original s word 11610%num)).
 rewrite !special. reflexivity.
Qed.
Lemma ecall_m_value:ecall_m s old word=EventReplayProgram.ecall_m s word.
Proof.
 change (fold_ecall_m (select s old word 59893%num) (select s old word 59887%num) (select s old word 11610%num)=
   fold_ecall_m (original s word 59893%num) (original s word 59887%num) (original s word 11610%num)).
 rewrite !special. reflexivity.
Qed.
Variables h pte:bits.
Hypothesis Height:forall r,List.In r (st++ld) -> Store.acc (MemoryPayloadBlend.off r 55%num) s=h.
Hypothesis Entry:forall r,List.In r (st++ld) ->
 Store.acc (MemoryPayloadBlend.off r 55%num) s<>from_nat 2 3 ->
 Store.acc (MemoryPayloadBlend.off r 157%num) s=pte.
Lemma accepted r:List.In r (st++ld) ->MemoryPayloadDestination.success r s=authorized s h pte r.
Proof.
 move=> M.
 have E:=EventReplayWalk.actual snap r h M (Height r M).
 change (MemoryPayloadDestination.success r s=EventReplayWalk.accepts r s h) in E.
 have [On Low]:=EventReplaySuperpage.actual snap _ M.
 have Permission:=EventReplayRights.actual snap _ M.
 rewrite E /EventReplayWalk.accepts /authorized On Low Permission (Height r M).
 case Present:(h!=from_nat 2 3);last reflexivity.
 have Different:Store.acc (MemoryPayloadBlend.off r 55%num) s<>from_nat 2 3.
 { rewrite (Height r M). move=> Equal. rewrite Equal eqxx in Present. discriminate. }
 rewrite (Entry r M Different). reflexivity.
Qed.
Lemma pages rs:(forall r,List.In r rs ->List.In r (st++ld)) ->
 has (EventReplayLane.refused s word) rs=has (refusal s word h pte) rs.
Proof.
 elim:rs=>[|r tl IH] All;first reflexivity.
 have M:=All r (or_introl Logic.eq_refl).
 have H:=accepted r M.
 cbn [has]. rewrite (IH (fun q I=>All q (or_intror I))) /EventReplayLane.refused /refusal H (EventReplayVM.actual snap _ M). reflexivity.
Qed.
Theorem actual:EventPortSources.EventPortSources.physical s=exceptions s old word h pte (is_zero (Store.acc 75730%num s)).
Proof.
 have [L P]:=EventReplayLane.actual snap true.
 have [S0 T]:=EventReplayLane.actual snap false.
 have On:active s 11610%num=true by rewrite /active Live.
 change (active s 70649%num=(active s 11610%num && has (EventReplayLane.unaligned s word) (lanes true))) in L.
 change (active s 70629%num=(active s 11610%num && has (EventReplayLane.unaligned s word) (lanes false))) in S0.
 change (active s 72336%num=(active s 11610%num && has (EventReplayLane.refused s word) ld)) in P.
 change (active s 70675%num=(active s 11610%num && has (EventReplayLane.refused s word) st)) in T.
 rewrite On in L S0 P T.
 rewrite (pages ld (fun r M=>List.in_or_app st ld r (or_intror M))) in P.
 rewrite (pages st (fun r M=>List.in_or_app st ld r (or_introl M))) in T.
 have Source:=EventReplayProgram.actual snap Live.
 change (EventPortSources.EventPortSources.physical s=EventReplayProgram.exceptions s word) in Source.
 have A:=f_equal b0 Source. have B:=f_equal b2 Source. have D:=f_equal b3 Source.
 have U:=f_equal b8 Source. have V:=f_equal b9 Source. have W:=f_equal b11 Source.
 have F:=f_equal b12 Source.
 cbn [EventPortSources.EventPortSources.physical EventReplayProgram.exceptions b0 b2 b3 b8 b9 b11 b12] in A,B,D,U,V,W,F.
 rewrite /exceptions illegal_value ecall_u_value ecall_s_value ecall_m_value -A -B -D -U -V -W -F.
 rewrite /active in L P S0 T.
 rewrite /EventPortSources.EventPortSources.physical L S0 P T. reflexivity.
Qed.
End Current.
Print Assumptions actual.
End EventReplayDetail.
