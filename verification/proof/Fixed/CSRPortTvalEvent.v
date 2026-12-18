From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel CheckerRows CheckerSnapshot CSRPortData CSRPortDecode
 CSRPortValueIntent CSRPortValueRoute CSRPortValuePolicy CSRPortWindow CSRPortIRQRoute
 CSRPortTvalDecode.
Module CSRPortTvalEvent.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortValueInstructions CSRPortValuePolicy CSRPortWindow.CSRPortWindow
 CSRPortValueRoute.CSRPortValueRoute CSRPortTvalDecode.CSRPortTvalDecode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition suppressed x :=
 CSRPortIRQRoute.CSRPortIRQRoute.strobe x 9 323=false /\
 CSRPortIRQRoute.CSRPortIRQRoute.strobe x 10 835=false.
Lemma quieter x : suppressed x ->
 stval_issue x=stval_arbitration x None /\ mtval_issue x=mtval_arbitration x None.
Proof.
 move=> [S0 M].
 change (stval_arbitration x
  (if CSRPortIRQRoute.CSRPortIRQRoute.strobe x 9 323 then Some (Software (CSRPortALU.CSRPortALU.ex_request x)) else None)
   =stval_arbitration x None /\ mtval_arbitration x
  (if CSRPortIRQRoute.CSRPortIRQRoute.strobe x 10 835 then Some (Software (CSRPortALU.CSRPortALU.ex_request x)) else None)
   =mtval_arbitration x None).
 by rewrite S0 M.
Qed.
Definition ordinary x y code :=
 active x 78022%num=true /\ active x 78833%num=false /\ active x 78813%num=false /\
 (code== 4)=false /\ (code== 6)=false /\
 (active x 77999%num=true ->
  ((code== 2)=true -> packed y 31070%num=zeros 64) /\
  ((code== 3)=true -> packed y 31062%num=zeros 64)).
Definition misaligned x y code :=
 active x 78022%num=false /\ active x 78833%num=false /\ active x 78813%num=true /\
 active x 77999%num=false /\
 ((code= 4 /\ Store.acc 13840%num y=run_binop Bcat 25 39 (Store.acc 78827%num x) (Store.acc 78821%num x)) \/
  (code= 6 /\ Store.acc 13837%num y=run_binop Bcat 25 39 (Store.acc 78827%num x) (Store.acc 78821%num x))).
Definition empty_page x :=
 if active x 78345%num then
  if active x 75997%num then Store.acc 78863%num x=zeros 25 /\ Store.acc 78862%num x=zeros 39
  else Store.acc 78859%num x=zeros 25 /\ Store.acc 78858%num x=zeros 39
 else Store.acc 78853%num x=zeros 25 /\ Store.acc 78843%num x=zeros 39.
Definition page x code :=
 active x 78022%num=false /\ active x 78833%num=true /\ active x 78813%num=false /\
 active x 78850%num= ~~active x 77999%num /\
 (code= 12 \/ code= 13 \/ code= 15) /\ empty_page x.
Definition agreement x y code := ordinary x y code \/ misaligned x y code \/ page x code.
Definition targets x y code :=
 stval_arbitration x None=(if active x 77999%num then Some (Fault (supervisor y code)) else None) /\
 mtval_arbitration x None=(if active x 77999%num then None else Some (Fault (address y code))).
Lemma normal x y code :
 active x 76042%num=false -> active x 77895%num=true ->
 ordinary x y code -> targets x y code.
Proof.
 move=> Reset Trap [Clear [Page [Mis [NoLoad [NoStore Instr]]]]].
 unfold targets,stval_arbitration,mtval_arbitration,reset,choose,supervisor,address.
 rewrite Reset Trap Clear Page Mis NoLoad NoStore.
 case Dest:(active x 77999%num);last by split.
 have [Illegal Break]:=Instr Dest.
 case B:(code== 2);first by rewrite (Illegal B).
 case K:(code== 3);first by rewrite (Break K).
 by split.
Qed.
Lemma misalign x y code :
 active x 76042%num=false -> active x 77895%num=true ->
 misaligned x y code -> targets x y code.
Proof.
 move=> Reset Trap [Clear [Page [Mis [Machine Cases]]]].
 unfold targets,stval_arbitration,mtval_arbitration,reset,choose,address.
 rewrite Reset Trap Clear Page Mis Machine.
 case:Cases=>[[-> Read]|[-> Write]];[rewrite Read|rewrite Write];split;reflexivity.
Qed.
Lemma paging x y code :
 active x 76042%num=false -> active x 77895%num=true ->
 page x code -> targets x y code.
Proof.
 move=> Reset Trap [Clear [Page [Mis [Mode [Codes Zero]]]]].
 unfold targets,stval_arbitration,mtval_arbitration,reset,choose,supervisor,address.
 rewrite Reset Trap Clear Page Mis Mode.
 unfold empty_page in Zero.
 case Ctrl:(active x 78345%num) in Zero |- *;
   [case Cross:(active x 75997%num) in Zero |- *|idtac];
   destruct Zero as [Hi Lo];rewrite Hi Lo;
   case:Codes=>[-> | [-> | ->]];case:(active x 77999%num);split;reflexivity.
Qed.
Theorem resolve x y code :
 active x 76042%num=false -> active x 77895%num=true ->
 agreement x y code -> targets x y code.
Proof.
 move=> R T [A|[B|D]].
 - exact (normal _ _ _ R T A).
 - exact (misalign _ _ _ R T B).
 - exact (paging _ _ _ R T D).
Qed.
Print Assumptions quieter.
Print Assumptions resolve.
End CSRPortTvalEvent.
