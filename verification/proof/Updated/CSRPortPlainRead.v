From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import DUTAdd64Cone.
From NutUpdated Require RFPortCSRBinding RFPortCSRLogic.
From NutProof Require DecoderMaskProjection.
Module CSRPortPlainRead.
Import CheckerRows.CheckerRows RFPortCSRLogic.CSRRead RFPortCSRBinding.CSRBinding.
Inductive port := MScratch | SScratch | Config0 | Config1 | Addr3 | Addr2 | Addr1 | Addr0 | Config3 | Config2 | STVec | SCounterEn.
Definition number p := match p with | MScratch=>832 | SScratch=>320 | Config0=>928 | Config1=>929 | Addr3=>947 | Addr2=>946 | Addr1=>945 | Addr0=>944 | Config3=>931 | Config2=>930 | STVec=>261 | SCounterEn=>262 end.
Definition register p := match p with | MScratch=>76585%num | SScratch=>76555%num | Config0=>76551%num | Config1=>76549%num | Addr3=>76537%num | Addr2=>76539%num | Addr1=>76541%num | Addr0=>76543%num | Config3=>76545%num | Config2=>76547%num | STVec=>76561%num | SCounterEn=>76565%num end.
Definition mask p := match p with | MScratch=>79317%num | SScratch=>79447%num | Config0=>79292%num | Config1=>79322%num | Addr3=>79383%num | Addr2=>79332%num | Addr1=>79457%num | Addr0=>79358%num | Config3=>79342%num | Config2=>79452%num | STVec=>79437%num | SCounterEn=>79297%num end.
Definition full := @Emux VarOrder.T (@Econst VarOrder.T (Fuint 1) [::true])
 (@Econst VarOrder.T (Fuint 64) (ones 64)) (@Econst VarOrder.T (Fuint 64) (zeros 64)).
Lemma masks p : hit (mask p) full.
Proof. destruct p;vm_compute;reflexivity. Qed.
Definition picked p := D.lookup (from_nat 12 (number p)) entries.
Lemma located p : match picked p with
 | None => False
 | Some r => D.pw r = 64 /\ D.rw r = 64 /\ D.raw r = register p /\ D.mask r = Wire (mask p)
 end.
Proof. destruct p;vm_compute; repeat split; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp entries.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma actual : Store.acc 76932%num s = D.pick s (choice s).
Proof.
 have [Wc _]:=andP address_ty. have [H _]:=andP address_node.
 have [/andP [Bound Unique] _]:=andP RFPortCSRBinding.CSRBinding.located.
 have [W1 V1]:=D.decode snap _ _ (RFPortCSRColumns.CSRColumns.W.width snap _ _ Wc) (sizes snap _ _ _ H Wc) Bound (ports snap) Unique.
 change (shape te 79282%num) in W1. change (Store.acc 79282%num s=D.pick s (choice s)) in V1.
 have [L1 L2]:=andP link1. have [W2 V2]:=alias snap _ _ L2 W1. have [_ V3]:=alias snap _ _ L1 W2.
 rewrite V3 V2 V1. by rewrite !(D.trim _ (D.pick_size _ _)).
Qed.
Lemma old p : Store.acc 78886%num s = from_nat 12 (number p) ->
 Store.acc 76932%num s = CSRPortData.CSRPortData.read s (register p).
Proof.
 move=> Addr. rewrite actual /choice Addr.
 have [_ M]:=read snap _ _ (masks p) Logic.eq_refl.
 change (Store.acc (mask p) s = ones 64) in M.
 change (D.pick s (picked p) = C.fit (Fuint 64) (Store.acc (register p) s)).
 have Spec:=located p. case Eq:(picked p)=>[r|] in Spec |- *;last contradiction.
 case:Spec=>[PW [RW [Raw Mask]]].
 change (D.projection s r = C.fit (Fuint 64) (Store.acc (register p) s)).
 rewrite /D.projection /D.portion /D.source /D.visible PW RW Raw Mask.
 cbn [D.mw field_val]. rewrite M subnn !zext0 dut_fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have O:low 64 (ones 64) = ones 64 by reflexivity. rewrite O.
 have Keep:=andB1 (low 64 (Store.acc (register p) s)). rewrite size_low in Keep. exact Keep.
Qed.
End Runtime.
Print Assumptions old.
End CSRPortPlainRead.
