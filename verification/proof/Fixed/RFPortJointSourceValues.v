From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import DUTAdd64Cone RFPortArithmetic RFPortLocalStep.

From NutFixed Require Import RFPortWriteback RFPortStorage CSRPortCursorBase
 RFPortProduct RFPortJoint CheckerRowsExact CSRPortLog.
From NutProof Require DUTImmediatePayloadFormats Word32SignExtensionFacts SignedWordQuotientAgreement.
From NutProof Require Import LoRFInitializationFacts.
From NutFixed Require Import RFPortCapture RFPortCommit RFPortJointUnitRegister RFPortJointUnitCapture RFPortJointLaneHistory RFPortJointUnitRange RFPortCompare RFPortLink
 RFPortLoadReference RFPortLoadReferenceShift FixedCSRReadResult FixedCSRCommon FixedCSRReadPorts
 FixedCSRPrefixWires FixedCSRPrefixTypes FixedCSRPresence FixedCSRXLen CSRPortCompressedRead CSRPortResetRun EventPortCommit
 RFPortCLUIReference RFPortDivUnsigned RFPortDivUnsignedWord RFPortMulMoreBindings RFPortShiftRef RFPortSignedReferenceSelect RFPortSignedRemainderSelect RFPortSignedWordReference RFPortWordReference.
From NutProof Require SLLWArithmeticFacts SRLWArithmeticFacts SRAWArithmeticFacts.
From NutFixed Require Import RFPortALU RFPortLogical RFPortShiftDUT RFPortWordDUT RFPortSub RFPortLoadRoute
 RFPortSignedDIV RFPortSignedREM RFPortSignedWord RFPortMul RFPortJointCSRDUT RFPortCSRVisible
 CheckerSnapshot CheckerWiring RFPortLoadEffects.
From NutFixed Require Import RFPortJointEffects RFPortJointReads RFPortJointCompressed RFPortJointWordReads
 RFPortJointRouted RFPortJointOperands RFPortRS2Bank CSRPortRS1Bank RFPortJointWindow RFPortJointActive
 RFPortJointHistory RFPortJointLastRead RFPortJointCycle RFPortJointDynamic RFPortIMC.
Module RFJointSourceValues.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFArithmetic RFJointEffects.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
(* Read the reference bank's own last enabled edge. The source here is
   independent of the DUT bank, including after an earlier mismatch. *)
Definition reg n:=nth lane_1 lanes n.-1.
Lemma reg_index e:List.In e lanes ->reg (index e)=e.
Proof. move=> H.
 have Pick:forall (xs:seq entry) n m,map index xs=iota n m -> List.In e xs ->
  n<=index e /\ nth lane_1 xs (index e-n)=e.
 { elim=>[|a xs IH] n m Eq In;first contradiction.
   destruct m as [|m];first discriminate Eq.
   change (index a :: map index xs = n :: iota n.+1 m) in Eq.
   injection Eq as E Q. case:In=>[<-|In].
   - rewrite E subnn. split;[exact (leqnn _)|reflexivity].
   have [Bound Found]:=IH _ _ Q In. split;first exact (ltnW Bound).
   rewrite -(subnSK Bound). exact Found. }
 unfold reg. rewrite -subn1. exact (proj2 (Pick _ _ _ ReferenceLayout.indices H)). Qed.
Definition previous_value past n:=interpreted (RFJointReadOrigin.newest (reg n) past).
Local Notation choose:=CSRPortRS1Bank.CSRPortRS1Bank.select.
Local Notation bank:=CSRPortRS1Bank.CSRPortRS1Bank.bank.
Definition addresses:seq (VarOrder.T*VarOrder.T):=
 [::(30773%num,26367%num);(50550%num,50496%num)] ++
 map (fun r=>(RFJointCompressed.output r,RFJointCompressed.addr r)) RFJointCompressed.columns ++
 map (fun r=>(RFJointWordReads.output r,RFJointWordReads.addr r)) RFJointWordReads.columns.
Fixpoint port rows (past:seq Store.t) (s:Store.t) k:bits:=
 if rows is (key,id)::tail then
   if k==key then choose (previous_value past) (Store.acc id s) else port tail past s k
 else if k==11596%num then previous_value past 2 else
      if k==11599%num then zeros 64 else Store.acc k s.
Definition fetch past s:=port addresses past s.
Lemma from_bank choices phase states st te (snap:S.snapshot choices phase states st te) past:
 let s:=C.current_values st in
 bank (previous_value past) s -> Store.acc 11599%num s=zeros 64 ->
 forall k,fetch past s k=Store.acc k s.
Proof.
 move=> s Old X0 k.
 have Correct:forall pair,List.In pair addresses ->
    Store.acc pair.1 s=choose (previous_value past) (Store.acc pair.2 s).
 { move=> pair [<-|[<-|Rest]].
   - exact (CSRPortRS1Bank.CSRPortRS1Bank.indexed snap _ Old X0 (RFJointReads.widths snap false)).
   - exact (RFPortRS2Bank.RFPortRS2Bank.indexed snap _ Old X0 (RFJointReads.widths snap true)).
   case:(List.in_app_or
     (map (fun r=>(RFJointCompressed.output r,RFJointCompressed.addr r)) RFJointCompressed.columns)
     (map (fun r=>(RFJointWordReads.output r,RFJointWordReads.addr r)) RFJointWordReads.columns)
     pair Rest)=>Rest0.
   - have [c [<- K]]:=proj1 (List.in_map_iff (fun r=>(RFJointCompressed.output r,RFJointCompressed.addr r)) RFJointCompressed.columns pair) Rest0. exact (RFJointCompressed.read snap c K _ Old X0).
   - have [c [<- K]]:=proj1 (List.in_map_iff (fun r=>(RFJointWordReads.output r,RFJointWordReads.addr r)) RFJointWordReads.columns pair) Rest0. exact (RFJointWordReads.read snap c K _ Old X0). }
 unfold fetch. move:Correct. generalize addresses.
 elim=>[|[key id] tail IH] Good.
 - change ((if k==11596%num then previous_value past 2 else
            if k==11599%num then zeros 64 else Store.acc k s)=Store.acc k s).
   case E:(k==11596%num).
   + move/eqP:E=>->. symmetry. unfold s. rewrite (path_value snap _ _ _ _ RFJointRouted.sp) P.fit_uint_low.
     exact (Old lane_2 member_2).
   case E0:(k==11599%num);last reflexivity. move/eqP:E0=>->. exact (Logic.eq_sym X0).
 cbn [port]. case E:(k==key).
 - move/eqP:E=>->. exact (Logic.eq_sym (Good (key,id) (or_introl Logic.eq_refl))).
 exact (IH (fun p H=>Good p (or_intror H))).
Qed.
Lemma loaded choices init start xs final u past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::past) ->
 forall k,fetch past u k=Store.acc k u.
Proof.
 move=> Init Log.
 have Exec:=RFJointOperands.execution _ _ _ _ _ Log.
 have [st [Root [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Exec.
 have [p [state [j [v [Tail [Eq [st1 [te [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst st.
 have X0:=proj2 (RFJointReads.zero _ _ _ _ _ _ Init Hist) (RFJointOperands.samples _ _ _ _ _ _ Log).
 rewrite -U. refine (from_bank _ _ _ _ _ Snap past _ X0).
 rewrite U Eq. move=> e Member.
 have [old [At [Before _]]]:=RFJointReadOrigin.state e _ _ _ Member Init _ _ _ Tail.
 rewrite (RFStorage.carry v e _ Member At) Before /previous_value (reg_index e Member).
 exact (RFJointEffects.previous _ _ _ _ _ _ Tail).
Qed.
(* Each arithmetic source now reads the independent reference history.
   Non-register inputs, including load data, PC and immediate wires, are
   retained explicitly. CSR reads retain their own per-address evidence. *)
Definition replay (get:VarOrder.T->bits) (s:Store.t) (k:VarOrder.T):bits:=
 if k==20515%num then low 64 (represented FixedCSRCommon.FixedCSRCommon.RCI s) else
 if k==22847%num then low 64 (represented FixedCSRCommon.FixedCSRCommon.RSI s) else
 if k==25043%num then low 64 (represented FixedCSRCommon.FixedCSRCommon.RWI s) else
 if k==27214%num then low 64 (represented FixedCSRCommon.FixedCSRCommon.RC s) else
 if k==29384%num then low 64 (represented FixedCSRCommon.FixedCSRCommon.RS s) else
 if k==43897%num then low 64 (represented FixedCSRCommon.FixedCSRCommon.RW s) else
 if k==50540%num then low 64 (ReferenceREMUWActualArithmetic.calculate(get 30773%num)(get 50550%num)) else
 if k==50666%num then low 64 (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (ReferenceREMWCoreArithmetic.calculate (get 30773%num) (get 50550%num))) else
 if k==50800%num then low 64 (ReferenceDIVUWActualArithmetic.calculate(get 30773%num)(get 50550%num)) else
 if k==50926%num then low 64 (SignedWordQuotientAgreement.SignedWordQuotientAgreement.calculate (get 30773%num) (get 50550%num)) else
 if k==51061%num then low 64 (ReferenceMULWActualArithmetic.calculate(get 30773%num)(get 50550%num)) else
 if k==51185%num then low 64 (ReferenceREMUActualArithmetic.calculate(get 30773%num)(get 50550%num)) else
 if k==51306%num then low 64 (RFPortSignedReferenceCore.ReferenceREMCoreArithmetic.calculate (get 30773%num) (get 50550%num)) else
 if k==51438%num then low 64 (ReferenceDIVUActualArithmetic.calculate(get 30773%num)(get 50550%num)) else
 if k==51559%num then low 64 (FixedDIVMath.isa_calculate (get 30773%num) (get 50550%num)) else
 if k==51691%num then low 64 (evaluate MulHi (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 50550%num))) else
 if k==51809%num then low 64 (ReferenceMULHSUActualArithmetic.calculate(get 30773%num)(get 50550%num)) else
 if k==51932%num then low 64 (ReferenceMULHActualArithmetic.calculate(get 30773%num)(get 50550%num)) else
 if k==52053%num then low 64 (evaluate MulLo (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 50550%num))) else
 if k==52174%num then low 64 (ReferenceCSUBWActualArithmetic.calculate(get 52217%num)(get 52183%num)) else
 if k==52368%num then low 64 (ReferenceCADDWActualArithmetic.calculate(get 52410%num)(get 52377%num)) else
 if k==52557%num then low 64 (ReferenceCADDIWActualArithmetic.calculate(get 52566%num)(get 52564%num)) else
 if k==53057%num then low 64 (ReferenceLoads.calculate ReferenceLoads.CLDSP (RefLoadShiftMath.read_shift (get (ReferenceLoads.address ReferenceLoads.CLDSP)) (get 53066%num))) else
 if k==53731%num then low 64 (ReferenceLoads.calculate ReferenceLoads.CLD (RefLoadShiftMath.read_shift (get (ReferenceLoads.address ReferenceLoads.CLD)) (get 53066%num))) else
 if k==54093%num then low 64 (evaluate SubOp (C.fit (Fuint 64) (get 54098%num)) (C.fit (Fuint 64) (get 54097%num))) else
 if k==54279%num then low 64 (evaluate XorOp (C.fit (Fuint 64) (get 54283%num)) (C.fit (Fuint 64) (get 54282%num))) else
 if k==54464%num then low 64 (evaluate OrOp (C.fit (Fuint 64) (get 54468%num)) (C.fit (Fuint 64) (get 54467%num))) else
 if k==54647%num then low 64 (evaluate AndOp (C.fit (Fuint 64) (get 54651%num)) (C.fit (Fuint 64) (get 54650%num))) else
 if k==54827%num then low 64 (evaluate AddOp (C.fit (Fuint 64) (get 52566%num)) (C.fit (Fuint 64) (get 50550%num))) else
 if k==54941%num then low 64 (low 64 (get 50550%num)) else
 if k==55059%num then low 64 (evaluate AndOp (C.fit (Fuint 64) (get 55061%num)) (C.fit (Fuint 64) (get 74839%num))) else
 if k==55211%num then low 64 (ReferenceCSRAIActualArithmetic.calculate(get 55216%num)(get 52564%num)) else
 if k==55366%num then low 64 (ReferenceCSRLIActualArithmetic.calculate(get 55369%num)(get 52564%num)) else
 if k==55517%num then low 64 (ReferenceCSLLIActualArithmetic.calculate(get 52566%num)(get 52564%num)) else
 if k==55634%num then low 64 (evaluate AddOp (C.fit (Fuint 64) (get 11596%num)) (get 55636%num)) else
 if k==55672%num then low 64 (evaluate AddOp (C.fit (Fuint 64) (get 11596%num)) (get 55675%num)) else
 if k==55807%num then low 64 (evaluate AddOp (C.fit (Fuint 64) (get 52566%num)) (get 55809%num)) else
 if k==55970%num then low 64 (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui(get 19145%num)) else
 if k==56099%num then low 64 (low 64 (get 52564%num)) else
 if k==56232%num then low 64 (low 64 (LoFirrtl.addB_ext (get 19147%num) (from_nat 2 2))) else
 if k==56267%num then low 64 (low 64 (LoFirrtl.addB_ext (get 19147%num) (from_nat 2 2))) else
 if k==56794%num then low 64 (ReferenceLoads.calculate ReferenceLoads.CLWSP (RefLoadShiftMath.read_shift (get (ReferenceLoads.address ReferenceLoads.CLWSP)) (get 53066%num))) else
 if k==57485%num then low 64 (ReferenceLoads.calculate ReferenceLoads.CLW (RefLoadShiftMath.read_shift (get (ReferenceLoads.address ReferenceLoads.CLW)) (get 53066%num))) else
 if k==57825%num then low 64 (ReferenceSRAWActualArithmetic.calculate(get 30773%num)(get 50550%num)) else
 if k==57950%num then low 64 (ReferenceSRLWActualArithmetic.calculate(get 30773%num)(get 50550%num)) else
 if k==58074%num then low 64 (ReferenceSLLWActualArithmetic.calculate(get 30773%num)(get 50550%num)) else
 if k==58198%num then low 64 (ReferenceSUBWActualArithmetic.calculate(get 30773%num)(get 50550%num)) else
 if k==58323%num then low 64 (ReferenceADDWActualArithmetic.calculate(get 30773%num)(get 50550%num)) else
 if k==58444%num then low 64 (ReferenceSRAIWActualArithmetic.calculate(get 30773%num)(get 52564%num)) else
 if k==58564%num then low 64 (ReferenceSRLIWActualArithmetic.calculate(get 30773%num)(get 52564%num)) else
 if k==58683%num then low 64 (ReferenceSLLIWActualArithmetic.calculate(get 30773%num)(get 52564%num)) else
 if k==58802%num then low 64 (ReferenceADDIWActualArithmetic.calculate(get 30773%num)(get 58809%num)) else
 if k==59253%num then low 64 (ReferenceLoads.calculate ReferenceLoads.LD (RefLoadShiftMath.read_shift (get (ReferenceLoads.address ReferenceLoads.LD)) (get 53066%num))) else
 if k==59654%num then low 64 (ReferenceLoads.calculate ReferenceLoads.LWU (RefLoadShiftMath.read_shift (get (ReferenceLoads.address ReferenceLoads.LWU)) (get 53066%num))) else
 if k==60018%num then low 64 (evaluate AndOp (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 50550%num))) else
 if k==60135%num then low 64 (evaluate OrOp (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 50550%num))) else
 if k==60252%num then low 64 (ReferenceSRAActualArithmetic.calculate(get 30773%num)(get 50550%num)) else
 if k==60372%num then low 64 (ReferenceSRLActualArithmetic.calculate(get 30773%num)(get 50550%num)) else
 if k==60490%num then low 64 (evaluate XorOp (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 50550%num))) else
 if k==60607%num then low 64 (zext 63[::(to_Zpos(low 64(get 30773%num)) <? to_Zpos(low 64(get 50550%num)))%Z]) else
 if k==60725%num then low 64 (zext 63[::(to_Z(low 64(get 30773%num)) <? to_Z(low 64(get 50550%num)))%Z]) else
 if k==60845%num then low 64 (ReferenceSLLActualArithmetic.calculate(get 30773%num)(get 50550%num)) else
 if k==60963%num then low 64 (evaluate SubOp (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 50550%num))) else
 if k==61080%num then low 64 (evaluate AddOp (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 50550%num))) else
 if k==61194%num then low 64 (ReferenceSRAIActualArithmetic.calculate(get 30773%num)(get 52564%num)) else
 if k==61309%num then low 64 (ReferenceSRLIActualArithmetic.calculate(get 30773%num)(get 52564%num)) else
 if k==61422%num then low 64 (ReferenceSLLIActualArithmetic.calculate(get 30773%num)(get 52564%num)) else
 if k==61535%num then low 64 (evaluate AndOp (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 74839%num))) else
 if k==61647%num then low 64 (evaluate OrOp (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 74839%num))) else
 if k==61759%num then low 64 (evaluate XorOp (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 74839%num))) else
 if k==61871%num then low 64 (zext 63[::(to_Zpos(low 64(get 30773%num)) <? to_Zpos(get 52564%num))%Z]) else
 if k==61984%num then low 64 (zext 63[::(to_Z(low 64(get 30773%num)) <? to_Z(get 52564%num))%Z]) else
 if k==62099%num then low 64 (evaluate AddOp (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 74839%num))) else
 if k==63066%num then low 64 (ReferenceLoads.calculate ReferenceLoads.LHU (RefLoadShiftMath.read_shift (get (ReferenceLoads.address ReferenceLoads.LHU)) (get 53066%num))) else
 if k==63466%num then low 64 (ReferenceLoads.calculate ReferenceLoads.LBU (RefLoadShiftMath.read_shift (get (ReferenceLoads.address ReferenceLoads.LBU)) (get 53066%num))) else
 if k==63866%num then low 64 (ReferenceLoads.calculate ReferenceLoads.LW (RefLoadShiftMath.read_shift (get (ReferenceLoads.address ReferenceLoads.LW)) (get 53066%num))) else
 if k==64269%num then low 64 (ReferenceLoads.calculate ReferenceLoads.LH (RefLoadShiftMath.read_shift (get (ReferenceLoads.address ReferenceLoads.LH)) (get 53066%num))) else
 if k==64656%num then low 64 (ReferenceLoads.calculate ReferenceLoads.LB (RefLoadShiftMath.read_shift (get (ReferenceLoads.address ReferenceLoads.LB)) (get 53066%num))) else
 if k==65185%num then low 64 (low 64 (LoFirrtl.addB_ext (get 19147%num) (from_nat 3 4))) else
 if k==65334%num then low 64 (low 64 (LoFirrtl.addB_ext (get 19147%num) (from_nat 3 4))) else
 if k==65441%num then low 64 (evaluate AddOp (C.fit (Fuint 64) (get 74839%num)) (C.fit (Fuint 64) (get 11602%num))) else
 if k==65513%num then low 64 (low 64 (LoFirrtl.addB_ext (get 52564%num) (from_nat 1 0))) else
 zeros 64.
Lemma replayed get s k:(forall id,get id=Store.acc id s) ->
 replay get s k=compute book k s.
Proof. move=> Eq. unfold replay. rewrite !Eq. reflexivity. Qed.
Definition source past u k:=replay (fetch past u) u k.
Lemma decoded choices init start xs states u past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs states (u::past) ->
 forall k,source past u k=compute book k u.
Proof. move=> Init Log k. exact (replayed _ _ _ (loaded _ _ _ _ _ _ _ Init Log)). Qed.
(* Both sides keep their own old value. A later overwrite or reset
   makes the overwritten mismatch irrelevant to the final assertion. *)
Definition d_hold e w tail:=if is_zero (Store.acc 8544%num w) then physical e tail else zeros 64.
Definition r_hold e w tail:=if is_zero (Store.acc 8544%num w) then current e w tail else zeros 64.
Definition d_winner e w tail:=if wrote (index e) w then captured tail else d_hold e w tail.
Definition r_winner e u w tail:=if selected e u is Some k then source (w::tail) u k else r_hold e w tail.
Definition settled e u past:=physical e past=current e u past.
Lemma left_edge e w tail:physical e (w::tail)=d_winner e w tail.
Proof.
 cbn [physical]. rewrite /d_winner /wrote /d_hold.
 case:(is_zero (Store.acc 8544%num w));last reflexivity.
 case:(is_zero (Store.acc 8429%num w));reflexivity.
Qed.
Lemma right_edge e choices start init xs states u w tail:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs states (u::w::tail) ->
 current e u (w::tail)=r_winner e u w tail.
Proof.
 move=> Init Log. rewrite /r_winner /current /RFJointReadOrigin.take_now /RFJointReadOrigin.event.
 case:(selected e u)=>[k|];first exact (Logic.eq_sym (decoded _ _ _ _ _ _ _ Init Log k)).
 cbn [RFJointReadOrigin.newest]. rewrite /r_hold. case:(is_zero (Store.acc 8544%num w));reflexivity.
Qed.
(* These are incoming arithmetic/load requests, not an assertion of
   the resulting value. They are used only to discharge an obligation.
   No agreement of the entire prefix is required by the final scope. *)
Definition recognized e u w tail:=
 RFJointCycle.all_before RFJointLastRead.agrees (w::tail) /\
 RFJointHistory.requests e u w tail.
Lemma resolves e choices start init xs final u w past:
 List.In e lanes ->
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::past) ->recognized e u w past ->settled e u (w::past).
Proof.
 move=> Member Init Log [Prior Request].
 have Ok:=RFJointHistory.policy RFJointLastRead.agrees RFJointLastRead.sound _ _ _ _ _ _ _ _ Init Log Prior e Request.
 have [p [prev [j [v [Tail [U _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [st [Root [_ Ref]]]:=RFJointReadOrigin.state e _ _ _ Member Init _ _ _ Log.
 have Eq:=view_root v. rewrite Root in Eq. have Same:=Some_inj Eq. subst st.
 subst u. have Result:=RFJointHistory.valid _ _ _ _ e _ _ _ _ _ v Tail Ok.
 have D:=RFJointWriteOrigin.history _ _ _ _ _ e Tail.
 have B:=RFJointUnitRange.history _ _ _ _ _ _ e Init Tail.
 have P:=RFJointEffects.latest_issue _ _ _ _ _ _ e Init Tail.
 have A:=RFJointEffects.step e _ _ _ _ _ v _ (RFJointEffects.previous e _ _ _ _ _ Tail).
 exact (Logic.eq_trans (Logic.eq_sym P) (Logic.eq_trans (Logic.eq_sym B)
    (Logic.eq_trans (Logic.eq_sym D) (Logic.eq_trans (Logic.eq_sym Result) (Logic.eq_trans Ref A))))).
Qed.
Definition last_condition e u w tail (earlier:Prop):Prop:=
 if (selected e u==None) && ~~wrote (index e) w then
   if is_zero (Store.acc 8544%num w) then earlier else True
 else (~recognized e u w tail ->d_winner e w tail=r_winner e u w tail).
Fixpoint outcome e (stores:seq Store.t):Prop:=
 if stores is u::past then
  if past is w::tail then last_condition e u w tail (outcome e past) else True
 else True.
Lemma keep e u w tail:
 selected e u=None ->wrote (index e) w=false ->
 (settled e u (w::tail) <->if is_zero (Store.acc 8544%num w) then settled e w tail else True).
Proof.
 move=> Ref Core. unfold settled.
 rewrite left_edge /d_winner Core /d_hold /current /RFJointReadOrigin.take_now /RFJointReadOrigin.event Ref.
 cbn [RFJointReadOrigin.newest]. case:(is_zero (Store.acc 8544%num w));first reflexivity.
 split=>_;[exact Logic.I|reflexivity].
Qed.
Lemma latest e choices init start:
 List.In e lanes ->
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 forall stores xs final u past,logged choices start xs final stores ->
 stores=u::past ->(outcome e stores <->settled e u past).
Proof.
 move=> Member Init. elim=> [|s older IH] xs final u past Log Eq;first discriminate.
 injection Eq as U P. subst u past.
 have [p [prev [j [v [Tail _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 destruct older as [|w tail].
 - have NoneNow:=RFJointActive.step RFJointLastRead.agrees e _ _ _ _ _ _ _ Init Log Logic.I.
   change (selected e s=None) in NoneNow.
   split;last exact (fun _=>Logic.I). move=> _.
   rewrite /settled /current /RFJointReadOrigin.take_now /RFJointReadOrigin.event NoneNow. reflexivity.
 change (last_condition e s w tail (outcome e (w::tail)) <->settled e s (w::tail)).
 unfold last_condition. case On:((selected e s==None) && ~~wrote (index e) w).
 - have /andP[/eqP Ref /negP Miss]:=On.
   have Core:wrote (index e) w=false by apply/negP.
   refine (iff_trans _ (iff_sym (keep _ _ _ _ Ref Core))).
   case:(is_zero (Store.acc 8544%num w));last reflexivity.
   exact (IH _ _ _ _ Tail Logic.eq_refl).
 have A:=left_edge e w tail. have B:=right_edge e _ _ _ _ _ _ _ _ Init Log.
 split.
 - move=> Direct. case:(boolP (d_winner e w tail==r_winner e s w tail))=>[/eqP Match|/negP Fail].
   + exact (Logic.eq_trans A (Logic.eq_trans Match (Logic.eq_sym B))).
   exfalso. apply Fail. apply/eqP. apply Direct. move=> Route.
   have Clear:=resolves _ _ _ _ _ _ _ _ _ Member Init Log Route.
   apply Fail. apply/eqP. exact (Logic.eq_trans (Logic.eq_sym A) (Logic.eq_trans Clear B)).
 move=> Clear _. exact (Logic.eq_trans (Logic.eq_sym A) (Logic.eq_trans Clear B)).
Qed.
Local Notation phase:=LoFormalCircuit.LoFormalCircuit.observation_phase.
Definition scope e choices inputs result:=forall state stores,
 C.state_at [::] (C.final_state result)=Some state ->
 actual_log choices inputs result stores ->
 enabled (target (path e)) choices (phase inputs) state ->outcome e stores.
Lemma equivalent e choices inputs result:List.In e lanes ->generated_lo_run choices inputs=Some result ->
 (property (target (path e)) choices (phase inputs) (C.final_state result) <->scope e choices inputs result).
Proof.
 move=> Member Run. refine (iff_trans (RFJointEffects.equivalent _ _ _ _ Member Run) _).
 split=> H st stores Root [start [Init Log]] Enabled.
 - destruct stores as [|u past];first exact Logic.I.
   have [p [prev [j [v [Tail [U _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   have At:=view_root v. rewrite Root in At.
   have Same:u=C.current_values st by rewrite U /lane_store (Some_inj At).
   clear U. subst u. apply (proj2 (latest _ _ _ _ Member Init _ _ _ _ _ Log Logic.eq_refl)).
   exact (H _ _ Root (ex_intro _ start (conj Init Log)) Enabled).
 destruct stores as [|u past].
 {  have Nil:samples inputs=[::].
 { remember (samples inputs) as xs. remember [::] as stores eqn:Eq in Log.
   destruct Log;first reflexivity. discriminate Eq. }
 have Count:R.input_count inputs=0.
 { have W:=f_equal (@size C.sample) Nil. by rewrite /samples size_map size_iota in W. }
 have [z [R0 Off]]:=CSRPortResetRun.CSRPortResetRun.empty_disabled _ _ _ Run Count.
 rewrite Root in R0. have Eq:=Some_inj R0. subst z.
 have [z [te Snap]]:=S.observed _ _ _ Run. have At:=S.root Snap.
 rewrite Root in At. have Eq:=Some_inj At. subst z.
 rewrite /current /RFJointReadOrigin.take_now /RFJointReadOrigin.event /selected
  (path_value Snap _ _ _ _ EventPortCommit.EventPortCommit.ref_valid) (RFJointEffects.no_enable _ Off).
 reflexivity.
 }
 have [p [prev [j [v [Tail [U _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have At:=view_root v. rewrite Root in At.
 have Same:u=C.current_values st by rewrite U /lane_store (Some_inj At).
 clear U. subst u. apply (proj1 (latest _ _ _ _ Member Init _ _ _ _ _ Log Logic.eq_refl)).
 exact (H _ _ Root (ex_intro _ start (conj Init Log)) Enabled).
Qed.
Theorem exact75 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_12_75 choices (phase inputs) (C.final_state result)
  <->scope lane_1 choices inputs result).
Proof. exact (equivalent lane_1 choices inputs result member_1). Qed.
Theorem exact74 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_13_74 choices (phase inputs) (C.final_state result)
  <->scope lane_2 choices inputs result).
Proof. exact (equivalent lane_2 choices inputs result member_2). Qed.
Theorem exact73 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_14_73 choices (phase inputs) (C.final_state result)
  <->scope lane_3 choices inputs result).
Proof. exact (equivalent lane_3 choices inputs result member_3). Qed.
Theorem exact72 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_15_72 choices (phase inputs) (C.final_state result)
  <->scope lane_4 choices inputs result).
Proof. exact (equivalent lane_4 choices inputs result member_4). Qed.
Theorem exact71 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_16_71 choices (phase inputs) (C.final_state result)
  <->scope lane_5 choices inputs result).
Proof. exact (equivalent lane_5 choices inputs result member_5). Qed.
Theorem exact70 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_17_70 choices (phase inputs) (C.final_state result)
  <->scope lane_6 choices inputs result).
Proof. exact (equivalent lane_6 choices inputs result member_6). Qed.
Theorem exact69 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_18_69 choices (phase inputs) (C.final_state result)
  <->scope lane_7 choices inputs result).
Proof. exact (equivalent lane_7 choices inputs result member_7). Qed.
Theorem exact68 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_19_68 choices (phase inputs) (C.final_state result)
  <->scope lane_8 choices inputs result).
Proof. exact (equivalent lane_8 choices inputs result member_8). Qed.
Theorem exact67 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_20_67 choices (phase inputs) (C.final_state result)
  <->scope lane_9 choices inputs result).
Proof. exact (equivalent lane_9 choices inputs result member_9). Qed.
Theorem exact66 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_21_66 choices (phase inputs) (C.final_state result)
  <->scope lane_10 choices inputs result).
Proof. exact (equivalent lane_10 choices inputs result member_10). Qed.
Theorem exact65 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_22_65 choices (phase inputs) (C.final_state result)
  <->scope lane_11 choices inputs result).
Proof. exact (equivalent lane_11 choices inputs result member_11). Qed.
Theorem exact64 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_23_64 choices (phase inputs) (C.final_state result)
  <->scope lane_12 choices inputs result).
Proof. exact (equivalent lane_12 choices inputs result member_12). Qed.
Theorem exact63 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_24_63 choices (phase inputs) (C.final_state result)
  <->scope lane_13 choices inputs result).
Proof. exact (equivalent lane_13 choices inputs result member_13). Qed.
Theorem exact62 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_25_62 choices (phase inputs) (C.final_state result)
  <->scope lane_14 choices inputs result).
Proof. exact (equivalent lane_14 choices inputs result member_14). Qed.
Theorem exact61 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_26_61 choices (phase inputs) (C.final_state result)
  <->scope lane_15 choices inputs result).
Proof. exact (equivalent lane_15 choices inputs result member_15). Qed.
Theorem exact60 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_27_60 choices (phase inputs) (C.final_state result)
  <->scope lane_16 choices inputs result).
Proof. exact (equivalent lane_16 choices inputs result member_16). Qed.
Theorem exact59 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_28_59 choices (phase inputs) (C.final_state result)
  <->scope lane_17 choices inputs result).
Proof. exact (equivalent lane_17 choices inputs result member_17). Qed.
Theorem exact58 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_29_58 choices (phase inputs) (C.final_state result)
  <->scope lane_18 choices inputs result).
Proof. exact (equivalent lane_18 choices inputs result member_18). Qed.
Theorem exact57 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_30_57 choices (phase inputs) (C.final_state result)
  <->scope lane_19 choices inputs result).
Proof. exact (equivalent lane_19 choices inputs result member_19). Qed.
Theorem exact56 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_31_56 choices (phase inputs) (C.final_state result)
  <->scope lane_20 choices inputs result).
Proof. exact (equivalent lane_20 choices inputs result member_20). Qed.
Theorem exact55 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_32_55 choices (phase inputs) (C.final_state result)
  <->scope lane_21 choices inputs result).
Proof. exact (equivalent lane_21 choices inputs result member_21). Qed.
Theorem exact54 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_33_54 choices (phase inputs) (C.final_state result)
  <->scope lane_22 choices inputs result).
Proof. exact (equivalent lane_22 choices inputs result member_22). Qed.
Theorem exact53 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_34_53 choices (phase inputs) (C.final_state result)
  <->scope lane_23 choices inputs result).
Proof. exact (equivalent lane_23 choices inputs result member_23). Qed.
Theorem exact52 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_35_52 choices (phase inputs) (C.final_state result)
  <->scope lane_24 choices inputs result).
Proof. exact (equivalent lane_24 choices inputs result member_24). Qed.
Theorem exact51 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_36_51 choices (phase inputs) (C.final_state result)
  <->scope lane_25 choices inputs result).
Proof. exact (equivalent lane_25 choices inputs result member_25). Qed.
Theorem exact50 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_37_50 choices (phase inputs) (C.final_state result)
  <->scope lane_26 choices inputs result).
Proof. exact (equivalent lane_26 choices inputs result member_26). Qed.
Theorem exact49 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_38_49 choices (phase inputs) (C.final_state result)
  <->scope lane_27 choices inputs result).
Proof. exact (equivalent lane_27 choices inputs result member_27). Qed.
Theorem exact48 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_39_48 choices (phase inputs) (C.final_state result)
  <->scope lane_28 choices inputs result).
Proof. exact (equivalent lane_28 choices inputs result member_28). Qed.
Theorem exact47 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_40_47 choices (phase inputs) (C.final_state result)
  <->scope lane_29 choices inputs result).
Proof. exact (equivalent lane_29 choices inputs result member_29). Qed.
Theorem exact46 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_41_46 choices (phase inputs) (C.final_state result)
  <->scope lane_30 choices inputs result).
Proof. exact (equivalent lane_30 choices inputs result member_30). Qed.
Theorem exact45 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_42_45 choices (phase inputs) (C.final_state result)
  <->scope lane_31 choices inputs result).
Proof. exact (equivalent lane_31 choices inputs result member_31). Qed.
End RFJointSourceValues.
Definition source_values_audit:=(
 @RFJointSourceValues.reg_index,
 @RFJointSourceValues.from_bank,
 @RFJointSourceValues.loaded,
 @RFJointSourceValues.replayed,
 @RFJointSourceValues.decoded,
 @RFJointSourceValues.left_edge,
 @RFJointSourceValues.right_edge,
 @RFJointSourceValues.resolves,
 @RFJointSourceValues.keep,
 @RFJointSourceValues.latest,
 @RFJointSourceValues.equivalent,
 @RFJointSourceValues.exact75,
 @RFJointSourceValues.exact74,
 @RFJointSourceValues.exact73,
 @RFJointSourceValues.exact72,
 @RFJointSourceValues.exact71,
 @RFJointSourceValues.exact70,
 @RFJointSourceValues.exact69,
 @RFJointSourceValues.exact68,
 @RFJointSourceValues.exact67,
 @RFJointSourceValues.exact66,
 @RFJointSourceValues.exact65,
 @RFJointSourceValues.exact64,
 @RFJointSourceValues.exact63,
 @RFJointSourceValues.exact62,
 @RFJointSourceValues.exact61,
 @RFJointSourceValues.exact60,
 @RFJointSourceValues.exact59,
 @RFJointSourceValues.exact58,
 @RFJointSourceValues.exact57,
 @RFJointSourceValues.exact56,
 @RFJointSourceValues.exact55,
 @RFJointSourceValues.exact54,
 @RFJointSourceValues.exact53,
 @RFJointSourceValues.exact52,
 @RFJointSourceValues.exact51,
 @RFJointSourceValues.exact50,
 @RFJointSourceValues.exact49,
 @RFJointSourceValues.exact48,
 @RFJointSourceValues.exact47,
 @RFJointSourceValues.exact46,
 @RFJointSourceValues.exact45).
Print Assumptions source_values_audit.
