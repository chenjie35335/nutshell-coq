From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel CheckerRows CheckerSnapshot CSRPortData CSRPortDecode
 CSRPortTransaction CSRPortALU CSRPortOpcode CSRPortPlainFrame CSRPortPlainAccess CSRPortPlainEnable
 CSRPortWritePolicy CSRPortPlainMatch CSRPortIRQRoute CSRPortPermission CSRPortSelectors
 CSRPortIssueEnable CSRPortPrivCheck CSRPortInvalidForms CSRPortSilent FixedCSRAllowed.
Module CSRPortSoftware.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortTransaction.CSRPortTransaction
 CSRPortPlainAccess.CSRPortPlainAccess.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition enabled x y f n :=
 CSRPortWritePolicy.CSRPortWritePolicy.hit y n=true -> CSRPortIRQRoute.CSRPortIRQRoute.writing x=true /\
 CSRPortALU.CSRPortALU.ex_request x=CSRPortOpcode.CSRPortOpcode.drive f y /\
 CSRPortWritePolicy.CSRPortWritePolicy.permit f y=requests_write f y.
Lemma normal {choices phase states st te} (snap:S.snapshot choices phase states st te) x f n :
 let y:=C.current_values st in
 CSRPortPlainFrame.CSRPortPlainFrame.frame x y ->
 matched f x y -> privilege_prior x y -> denied y=false ->
 CSRPortPermission.CSRPortPermission.writable n -> CSRPortPlainEnable.CSRPortPlainEnable.ordinary n ->
 enabled x y f n.
Proof.
 move=> y [V [Flush [Reset [Unit [Width [Len _]]]]]]
  [Same [Op [Expr [_ [Ctrl IP]]]]] Priv Ok Write Ordinary Hit.
 have Addr:=selected_address y n Len Hit.
 have Permit:CSRPortWritePolicy.CSRPortWritePolicy.permit f y=(~~denied y && requests_write f y):=
   CSRPortPermission.CSRPortPermission.access snap f n Write Addr.
 have Address:Store.acc 78898%num x=from_nat 12 n by rewrite Same Addr.
 have Mode:CSRPortPlainEnable.CSRPortPlainEnable.privileged x n.
 { split;first exact Width. unfold privilege_prior in Priv. rewrite Priv -Addr. exact Ok. }
 have Issue:CSRPortPlainEnable.CSRPortPlainEnable.issued x:=conj V (conj Flush Reset).
 have Armed:=CSRPortPlainEnable.CSRPortPlainEnable.legal x n f Issue Mode Ordinary Unit Op Address.
 split;first by rewrite /CSRPortIRQRoute.CSRPortIRQRoute.writing /active Reset Ctrl Armed.
 split;first exact Expr. by rewrite Permit Ok.
Qed.
Lemma denied_inputs {choices p0 p2 states0 states2 st0 st2 te0 te2}
 (v:S.snapshot choices p0 states0 st0 te0)
 (u:S.snapshot choices p2 states2 st2 te2) f :
 let x:=C.current_values st0 in let y:=C.current_values st2 in
 CSRPortALU.CSRPortALU.operands x -> fetched f y -> Store.acc 78898%num x=Store.acc 19671%num y ->
 size (Store.acc 76658%num x) = 2 -> privilege_prior x y -> denied y=true ->
 is_zero (Store.acc 79019%num x)=true /\ CSRPortInvalidForms.CSRPortInvalidForms.disabled y.
Proof.
 move=> x y Oper Fetch Same Width Priv Bad.
 have Ins:ltB (Store.acc 76658%num x) (extract 9 8 (Store.acc 78898%num x))=true.
 { unfold privilege_prior in Priv. rewrite Same Priv. exact Bad. }
 have Off:=CSRPortPrivCheck.CSRPortPrivCheck.blocked_write x Width Ins.
 split.
 - have A:=proj1 (CSRPortIssueEnable.CSRPortIssueEnable.strobes v). have B:=proj1 Oper.
   unfold x in B,Off |- *. rewrite A B. unfold CSRPortIssueEnable.CSRPortIssueEnable.control in Off. by rewrite Off.
 - have Invalid:FixedCSRAllowed.FixedCSRAllowed.invalid y (mapped f).
   { rewrite /FixedCSRAllowed.FixedCSRAllowed.invalid. unfold denied in Bad. by rewrite Bad. }
   exact (CSRPortInvalidForms.CSRPortInvalidForms.actual u f (proj2 Fetch) Invalid).
Qed.
Definition retained x y f n v := CSRPortWritePolicy.CSRPortWritePolicy.hit y n=true -> requests_write f y=false ->
 Store.acc 76944%num x=read x v.
Lemma passive x y f n v :
 CSRPortPlainFrame.CSRPortPlainFrame.frame x y ->
 reads f x y -> retained x y f n v -> CSRPortWritePolicy.CSRPortWritePolicy.hit y n=true -> requests_write f y=false ->
 CSRPortSilent.CSRPortSilent.silent (read x v) (CSRPortOpcode.CSRPortOpcode.drive f y).
Proof.
 move=> [_ [_ [_ [_ [_ [_ [_ [Zero _]]]]]]]] Read Hold Hit Readonly.
 apply CSRPortPlainMatch.CSRPortPlainMatch.noop.
 apply (CSRPortPlainAccess.CSRPortPlainAccess.silent f x y v Read Readonly).
 have Prior:=Hold Hit Readonly.
 move=> Source. have Z:=Zero Source.
 destruct f;cbn [zero_operand];try exact Logic.I;try exact Prior;exact (conj Prior Z).
Qed.
Print Assumptions normal.
Print Assumptions denied_inputs.
Print Assumptions passive.
End CSRPortSoftware.
