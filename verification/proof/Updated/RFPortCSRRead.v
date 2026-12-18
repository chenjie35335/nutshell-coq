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
From NutUpdated Require Import RFPortTypes.
Import ReferenceTypes.
From NutUpdated Require Import RFPortCSRLogic.
From NutUpdated Require Import RFPortCSRBank RFPortCSRDUT RFPortCSRColumns RFPortCSRBinding
 RFPortCSRPrefix RFPortCSRVendor RFPortCSRVisible.
Module CSRActual.
Import CSRRead CSRColumns.
Module X := CSRPrefix.
Module D := CSRDUT.
Module V := CSRVisible.
Module A := CSRBinding.
Definition ref_source k s :=
 let p := X.row k in
 let addr := Store.acc 19671%num s in
 if enabled s (X.is64 p) then
  if X.special_active s p then V.Src 64 (low 64 (Store.acc 20529%num s)) (Store.acc (X.epcMask p) s)
  else if enabled s (X.implemented p) then
    V.Src 64 (B.pick s (B.lookup addr (old k))) (B.pick s (B.lookup addr (mask k)))
  else V.empty
 else V.empty.
Definition dut_source addr s :=
 if D.lookup addr A.entries is Some r then V.Src (D.pw r) (D.source s r) (D.visible s r)
 else V.empty.
Lemma old_start k : B.start (old k)=Some (X.dataRoot (X.row k)).
Proof. by case:k. Qed.
Lemma mask_start k : B.start (mask k)=Some (X.maskRoot (X.row k)).
Proof. by case:k. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.pending C.type_env regs
 headOf lastOf penultOf A.entries X.row.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma words xs : all word xs -> List.Forall (CSRVendor.typed te) xs.
Proof.
 move=> Ok. apply List.Forall_forall. move=> r I.
 exact (A.tw snap _ _ (N.all_list_member _ _ _ _ Ok I)).
Qed.
Lemma vendor_actual r : vendor r -> CSRVendor.narrow te r /\ CSRVendor.vendor_size s r.
Proof.
 unfold vendor,CSRVendor.narrow,CSRVendor.vendor_size. case:(B.data r)=> [x|w b]; last discriminate.
 move/eqP=> ->. split; first exact (W.width snap _ _ vendor_ty).
 exact (A.sizes snap _ _ _ vendor_node vendor_ty).
Qed.
Lemma old_value k :
 Store.acc (X.dataRoot (X.row k)) s=B.pick s (B.lookup (Store.acc 19671%num s) (old k)).
Proof.
 have [Addr Size]:=A.address snap.
 have [/andP [G _] /andP [/andP [Words Vendor] _]]:=andP (columns_ok k).
 have [H Sz]:=vendor_actual _ Vendor.
 have [_ Data]:=CSRVendor.decode snap _ (headOf k) (penultOf k) (lastOf k) Addr Size G (words _ Words) H Sz.
 change (arm_val s (B.start (old k))=B.pick s (B.lookup (Store.acc 19671%num s) (old k))) in Data.
 rewrite old_start in Data. exact Data.
Qed.
Lemma mask_value k :
 shape te (X.maskRoot (X.row k)) /\
 Store.acc (X.maskRoot (X.row k)) s=B.pick s (B.lookup (Store.acc 19671%num s) (mask k)).
Proof.
 have [Addr Size]:=A.address snap.
 have [/andP [_ G] /andP [_ Words]]:=andP (columns_ok k).
 have D:=B.decode snap _ _ Addr Size G (words _ Words).
 rewrite mask_start in D. exact D.
Qed.
Theorem reference k : enabled s (X.is32 (X.row k))=false ->
 low 64 (Store.acc (X.output (X.row k)) s)=V.exposes (ref_source k s).
Proof.
 move=> Xlen. have [Wm Vm]:=mask_value k.
 rewrite (X.decode snap _ (X.checked k) Wm Xlen) /X.value /X.normal_data /ref_source (old_value k) Vm B.low_pick.
 case: (enabled s (X.is64 (X.row k))); last reflexivity.
 case: (X.special_active s (X.row k)).
 - unfold V.exposes. cbn [V.span V.old V.mask]. by rewrite V.swap X.trim.
 case: (enabled s (X.implemented (X.row k))); last reflexivity.
 unfold V.exposes. cbn [V.span V.old V.mask]. by rewrite X.trim.
Qed.
Theorem dut :
 low 64 (Store.acc 8857%num s)=V.exposes (dut_source (Store.acc 78886%num s) s).
Proof.
 rewrite (A.actual snap) /A.choice /dut_source.
 case:(D.lookup _ _)=> [r|]; last reflexivity.
 change (D.projection s r=low 64 (D.portion s r)).
 have Le:size(D.portion s r)<=64 by rewrite /D.portion size_low /D.pw; case: (_ == _).
 by rewrite (low_oversize Le) /D.projection /zext /D.portion size_low.
Qed.
End Runtime.
Print Assumptions reference.
Print Assumptions dut.
End CSRActual.
