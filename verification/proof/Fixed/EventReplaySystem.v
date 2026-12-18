From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import FixedCSRCommon FixedCSRImplemented FixedCSRPermit FixedCSRPresence
 FixedCSRRequested FixedCSRAllowed CSRPortFaultGate CSRPortReferenceAddress CSRPortUImm
 CSRPortXRetCheck EventReplayFlags EventReplayOpcodes EventReplaySelectors ForwardNodes.
Module EventReplaySystem.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 FixedCSRCommon.FixedCSRCommon EventReplaySelectors.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Local Notation fault:=CSRPortFaultGate.CSRPortFaultGate.fault.
Local Notation legal:=FixedCSRPermit.FixedCSRPermit.legal.
Local Notation nonzero:=FixedCSRPermit.FixedCSRPermit.nonzero.
Local Notation writer:=FixedCSRImplemented.FixedCSRImplemented.writer.
Local Notation port:=FixedCSRImplemented.FixedCSRImplemented.port.
Local Notation active:=ForwardNodes.CSRRead.enabled.
Local Notation selected:=EventReplayOpcodes.selected.
Local Notation keys:=FixedCSRPresence.FixedCSRPresence.keys.
Local Notation invalid:=FixedCSRAllowed.FixedCSRAllowed.invalid.
Local Notation reject:=CSRPortXRetCheck.CSRPortXRetCheck.reject.
Local Notation tsr:=CSRPortXRetCheck.CSRPortXRetCheck.tsr.
Local Notation machine:=(CSRPortDecode.CSRPortDecode.testR 2 2 [::true;true]).
Definition gate f:=match f with RW=>30588%num|RS=>28418%num|RC=>26247%num
 |RWI=>24051%num|RSI=>21887%num|RCI=>19553%num end.
Definition denied mode word f:=
 let address:=extract 31 20 word in
 let write:=match f with RW|RWI=>true|_=>CSRPortDecode.CSRPortDecode.immediate word!=zeros 5 end in
 (ltB mode (extract 9 8 address) || ((extract 11 10 address==ones 2) && write)) ||
 (address \notin keys).
Definition path s f prior:=
 let q:=choose s (fault f) true prior in
 let t:=choose s (port (writer f)) q true in
 let z:=match f with RW|RWI=>t|_=>choose s (nonzero f) t q end in
 choose s (gate f) (choose s (legal f) z q) prior.
Definition report mode word f prior:=
 if selected (gate f) word then if denied mode word f then true else prior else prior.
Definition back s:=
 let a:=choose s 45344%num (choose s 45354%num true false) false in
 choose s 45115%num (choose s 45128%num a true) a.
Definition returns mode status word:=
 let a:=if selected 45344%num word then reject mode (tsr status) else false in
 if selected 45115%num word then if machine mode then a else true else a.
Definition illegal mode status word (unknown:bool):=
 let step:=report mode word in
 if unknown then true else
 step RCI (step RSI (step RWI (step RC (step RS (step RW (returns mode status word)))))).
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Notation word:=(Store.acc 19145%num s).
Local Notation mode:=(Store.acc 19164%num s).
Hypothesis Live:active s 11610%num=true.
Lemma branch n a b:choose s n a b=(if active s n then a else b).
Proof. rewrite /choose /active. by case:(is_zero _). Qed.
Lemma selected_gate f:active s (gate f)=selected (gate f) word.
Proof. apply (EventReplayOpcodes.actual snap). destruct f;vm_compute;reflexivity. Qed.
Lemma decoded f:active s (gate f)=true ->CSRPortReferenceAddress.CSRPortReferenceAddress.decoded s=true.
Proof.
 rewrite /CSRPortReferenceAddress.CSRPortReferenceAddress.decoded /CSRPortData.CSRPortData.active /active.
 destruct f;cbn [gate];move=> E;rewrite E ?orbT;reflexivity.
Qed.
Lemma bad f:active s (gate f)=true -> invalid s f=denied mode word f.
Proof.
 move=> On. have D:=decoded f On.
 have A:=CSRPortReferenceAddress.CSRPortReferenceAddress.reference snap Live D.
 have I:=CSRPortUImm.CSRPortUImm.actual snap Live D.
 rewrite /invalid /FixedCSRPermit.FixedCSRPermit.insufficient /FixedCSRAllowed.FixedCSRAllowed.protected
   /FixedCSRAllowed.FixedCSRAllowed.absent /FixedCSRRequested.FixedCSRRequested.request A I.
 reflexivity.
Qed.
Lemma step f prior:path s f prior=report mode word f prior.
Proof.
 rewrite /path /report -(selected_gate f) (branch (gate f)).
 case On:(active s (gate f));last reflexivity.
 rewrite -(bad f On) /choose (CSRPortFaultGate.CSRPortFaultGate.actual snap f)
   (FixedCSRAllowed.FixedCSRAllowed.actual snap f).
 case B:(invalid s f);first reflexivity.
 rewrite (proj2 (CSRPortFaultGate.CSRPortFaultGate.controls snap f B)).
 case:(is_zero (Store.acc (nonzero f) s));destruct f;reflexivity.
Qed.
Lemma returned:back s=returns mode (Store.acc 21061%num s) word.
Proof.
 have [M S0]:=CSRPortXRetCheck.CSRPortXRetCheck.flags snap.
 have A:active s 45344%num=selected 45344%num word by apply (EventReplayOpcodes.actual snap);vm_compute;reflexivity.
 have B:active s 45115%num=selected 45115%num word by apply (EventReplayOpcodes.actual snap);vm_compute;reflexivity.
 rewrite /back !branch /returns A B /active. rewrite /CSRPortData.CSRPortData.active in M S0.
 rewrite M S0. case:(reject _ _);reflexivity.
Qed.
Theorem actual:EventReplayFlags.illegal s=illegal mode (Store.acc 21061%num s) word (active s 50243%num).
Proof.
 change (choose s 11610%num (choose s 50243%num true
  (path s RCI (path s RSI (path s RWI (path s RC (path s RS (path s RW (back s)))))))) false=illegal mode (Store.acc 21061%num s) word (active s 50243%num)).
 rewrite (branch 11610%num) Live (branch 50243%num) !step returned. reflexivity.
Qed.
End Current.
Print Assumptions actual.
End EventReplaySystem.
