From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutUpdated Require Import RFPortJoint RFPortStorage RFPortIMC.
From NutUpdated Require Import RFPortLogical.
From NutUpdated Require Import RFPortPaired RFPortCSRLogic RFPortCSRColumns RFPortCSRPrefix
 RFPortCSRVisible RFPortCSRRead.
From NutUpdated Require Import RFPortCSR RFPortCSRBank RFPortCSRDUT RFPortCSRBinding
 RFPortCSRXLen RFPortCSRIALign RFPortCSRHas.
From NutUpdated Require Import RFPortCSR64.
From NutUpdated Require CSRPortData CSRPortPlainRead.
Module RFCSRPlain.
Import CSRPortPlainRead.CSRPortPlainRead.
Definition register p := match p with
 | MScratch => 11505%num
 | SScratch => 11077%num
 | Config0 => 11487%num
 | Config1 => 11485%num
 | Addr3 => 11449%num
 | Addr2 => 11451%num
 | Addr1 => 11453%num
 | Addr0 => 11455%num
 | Config3 => 11481%num
 | Config2 => 11483%num
 | STVec => 11085%num
 | SCounterEn => 11083%num end.
Definition raw p := match p with
 | MScratch => 21510%num
 | SScratch => 21044%num
 | Config0 => 21313%num
 | Config1 => 21310%num
 | Addr3 => 21256%num
 | Addr2 => 21259%num
 | Addr1 => 21262%num
 | Addr0 => 21265%num
 | Config3 => 21304%num
 | Config2 => 21307%num
 | STVec => 19460%num
 | SCounterEn => 21053%num end.
Definition route p := match p with
 | MScratch => [::55100;91057]
 | SScratch => [::54792;91271]
 | Config0 => [::54971;91066]
 | Config1 => [::54969;91067]
 | Addr3 => [::54933;91085]
 | Addr2 => [::54935;91084]
 | Addr1 => [::54937;91083]
 | Addr0 => [::54939;91082]
 | Config3 => [::54965;91069]
 | Config2 => [::54967;91068]
 | STVec => [::54800;91267]
 | SCounterEn => [::54798;91268] end.
Definition mask_id p k := match k with
| CSRColumns.RCI => match p with
 | MScratch => 20994%num
 | SScratch => 20582%num
 | Config0 => 20851%num
 | Config1 => 20848%num
 | Addr3 => 20794%num
 | Addr2 => 20797%num
 | Addr1 => 20800%num
 | Addr0 => 20803%num
 | Config3 => 20842%num
 | Config2 => 20845%num
 | STVec => 20594%num
 | SCounterEn => 20591%num end
| CSRColumns.RSI => match p with
 | MScratch => 23324%num
 | SScratch => 22912%num
 | Config0 => 23181%num
 | Config1 => 23178%num
 | Addr3 => 23124%num
 | Addr2 => 23127%num
 | Addr1 => 23130%num
 | Addr0 => 23133%num
 | Config3 => 23172%num
 | Config2 => 23175%num
 | STVec => 22924%num
 | SCounterEn => 22921%num end
| CSRColumns.RWI => match p with
 | MScratch => 25520%num
 | SScratch => 25108%num
 | Config0 => 25377%num
 | Config1 => 25374%num
 | Addr3 => 25320%num
 | Addr2 => 25323%num
 | Addr1 => 25326%num
 | Addr0 => 25329%num
 | Config3 => 25368%num
 | Config2 => 25371%num
 | STVec => 25120%num
 | SCounterEn => 25117%num end
| CSRColumns.RC => match p with
 | MScratch => 27691%num
 | SScratch => 27279%num
 | Config0 => 27548%num
 | Config1 => 27545%num
 | Addr3 => 27491%num
 | Addr2 => 27494%num
 | Addr1 => 27497%num
 | Addr0 => 27500%num
 | Config3 => 27539%num
 | Config2 => 27542%num
 | STVec => 27291%num
 | SCounterEn => 27288%num end
| CSRColumns.RS => match p with
 | MScratch => 29861%num
 | SScratch => 29449%num
 | Config0 => 29718%num
 | Config1 => 29715%num
 | Addr3 => 29661%num
 | Addr2 => 29664%num
 | Addr1 => 29667%num
 | Addr0 => 29670%num
 | Config3 => 29709%num
 | Config2 => 29712%num
 | STVec => 29461%num
 | SCounterEn => 29458%num end
| CSRColumns.RW => match p with
 | MScratch => 44374%num
 | SScratch => 43962%num
 | Config0 => 44231%num
 | Config1 => 44228%num
 | Addr3 => 44174%num
 | Addr2 => 44177%num
 | Addr1 => 44180%num
 | Addr0 => 44183%num
 | Config3 => 44222%num
 | Config2 => 44225%num
 | STVec => 43974%num
 | SCounterEn => 43971%num end
end.
Definition address p := from_nat 12 (number p).
Lemma path p : chain S.table S.base regs 64 (raw p) (register p) (route p).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma flags p : (address p == from_nat 12 833)=false /\ CSRHas.implemented (address p)=true.
Proof. case:p;vm_compute;split;reflexivity. Qed.
Lemma selected p k :
 CSRBank.lookup (address p) (CSRColumns.old k)=Some (CSRRead.Wire (raw p)) /\
 CSRBank.lookup (address p) (CSRColumns.mask k)=Some (CSRRead.Wire (mask_id p k)) /\
 CSRRead.hit (mask_id p k) CSRPortPlainRead.CSRPortPlainRead.full.
Proof. case:p;case:k;vm_compute;repeat split;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary
 CSRColumns.old CSRColumns.mask CSRHas.implemented.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem old p k : Store.acc 19671%num s=from_nat 12 (number p) ->
 CSRVisible.exposes (RFCSR64.old_state k s)=CSRPortData.CSRPortData.read s (register p).
Proof.
 move=> Addr. change (Store.acc 19671%num s=address p) in Addr.
 have [NE Valid]:=flags p. have [Data [Mask Hit]]:=selected p k.
 have [_ V]:=CSRRead.read snap _ _ Hit Logic.eq_refl.
 change (Store.acc (mask_id p k) s=ones 64) in V.
 rewrite /RFCSR64.old_state Addr NE andFb Valid Data Mask.
 change (low 64 (low 64 (andB (low 64 (Store.acc (raw p) s))
   (low 64 (Store.acc (mask_id p k) s))))=C.fit (Fuint 64) (Store.acc (register p) s)).
 rewrite (path_value snap _ _ _ _ (path p)) V !CSRRead.T.fit_uint_low !CSRPrefix.trim.
 have Keep:=andB1 (low 64 (Store.acc (register p) s)). rewrite size_low in Keep.
 have O:low 64 (ones 64)=ones 64 by reflexivity.
 by rewrite O Keep CSRPrefix.trim.
Qed.
End Runtime.
Print Assumptions old.
End RFCSRPlain.
