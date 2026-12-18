From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel CheckerRows CheckerSnapshot CSRPortData CSRPortDecode
 CSRPortValueIntent CSRPortValueRoute CSRPortValuePolicy CSRPortWindow CSRPortIRQRoute
 CSRPortTvalDecode.
From NutFixed Require Import CSRPortFaultSelect CSRPortTrapPulse CSRPortTvalEvent.
Module CSRPortFaultTrigger.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortValueInstructions CSRPortValuePolicy CSRPortWindow.CSRPortWindow
 CSRPortValueRoute.CSRPortValueRoute CSRPortTvalDecode.CSRPortTvalDecode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition ordinary x y code :=
 (code== 4)=false /\ (code== 6)=false /\
 (active x 77999%num=true ->
  ((code== 2)=true -> packed y 31070%num=zeros 64) /\
  ((code== 3)=true -> packed y 31062%num=zeros 64)).
Definition misaligned x y code :=
 active x 77999%num=false /\
 ((code= 4 /\ Store.acc 13840%num y=run_binop Bcat 25 39 (Store.acc 78827%num x) (Store.acc 78821%num x)) \/
  (code= 6 /\ Store.acc 13837%num y=run_binop Bcat 25 39 (Store.acc 78827%num x) (Store.acc 78821%num x))).
Definition page x code :=
 active x 78850%num= ~~active x 77999%num /\
 (code= 12 \/ code= 13 \/ code= 15) /\ CSRPortTvalEvent.CSRPortTvalEvent.empty_page x.
Definition compatible x y code :=
 if CSRPortFaultSelect.CSRPortFaultSelect.page x then
   if CSRPortFaultSelect.CSRPortFaultSelect.mis x then False else page x code
 else if CSRPortFaultSelect.CSRPortFaultSelect.mis x then misaligned x y code
 else ordinary x y code.
Theorem selected {choices phase states state te} (snap:S.snapshot choices phase states state te) y code :
 let x:=C.current_values state in
 CSRPortTrapPulse.CSRPortTrapPulse.irq x=false ->
 compatible x y code -> CSRPortTvalEvent.CSRPortTvalEvent.agreement x y code.
Proof.
 move=> x No. unfold x,compatible,CSRPortTvalEvent.CSRPortTvalEvent.agreement,
  CSRPortTvalEvent.CSRPortTvalEvent.ordinary,CSRPortTvalEvent.CSRPortTvalEvent.misaligned,
  CSRPortTvalEvent.CSRPortTvalEvent.page.
 have [P [M E]]:=CSRPortFaultSelect.CSRPortFaultSelect.select snap.
 unfold x in No. rewrite E M P No.
 case:(CSRPortFaultSelect.CSRPortFaultSelect.page (C.current_values state));
 case:(CSRPortFaultSelect.CSRPortFaultSelect.mis (C.current_values state)).
 - by [].
 - move=> H. right. right. exact (conj Logic.eq_refl (conj Logic.eq_refl (conj Logic.eq_refl H))).
 - move=> H. right. left. exact (conj Logic.eq_refl (conj Logic.eq_refl (conj Logic.eq_refl H))).
 - move=> H. left. exact (conj Logic.eq_refl (conj Logic.eq_refl (conj Logic.eq_refl H))).
Qed.
Print Assumptions selected.
End CSRPortFaultTrigger.
