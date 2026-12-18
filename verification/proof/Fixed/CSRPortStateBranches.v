From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel CheckerRows CheckerSnapshot CSRPortData CSRPortDecode
 CSRPortALU CSRPortOpcode CSRPortWritePolicy CSRPortLegalBits CSRPortIRQRoute CSRPortIRQPolicy
 CSRPortStatusRoute CSRPortValueRoute CSRPortBaseCommands CSRPortStatus CSRPortStatusIntent
 CSRPortDeniedStatus CSRPortStatusPolicy CSRPortValue CSRPortValuePolicy CSRPortValueIntent
 CSRPortDeniedValue CSRPortRequestsState CSRPortWindow.
Module CSRPortStateBranches.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortALU.CSRPortALU CSRPortLegalBits.CSRPortLegalBits CSRPortWindow.CSRPortWindow.
Module WP:=CSRPortWritePolicy.CSRPortWritePolicy.
Module O:=CSRPortOpcode.CSRPortOpcode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition regular x y := active x 76042%num=false /\ active x 77895%num=false /\
 active y 11610%num=true /\ active y 19315%num=false.
Definition switches x y f n := WP.hit y n=true ->
 CSRPortIRQRoute.CSRPortIRQRoute.writing x=true /\ ex_request x=O.drive f y /\
 WP.permit f y=requests_write f y.
Definition aligned x y :=
 Store.acc 78898%num x=Store.acc 19671%num y /\ size (Store.acc 19671%num y)= 12 /\
 size (Store.acc 79019%num x)= 1.
Module Status.
Import CSRPortStatusInstructions CSRPortDeniedStatus.CSRPortDeniedStatus
 CSRPortStatusPolicy.CSRPortStatusPolicy CSRPortStatusRelaxed CSRPortStatusRoute.CSRPortStatusRoute.
Definition clear x := active x 78033%num=false /\ active x 78131%num=false /\ active x 78233%num=false.
Definition safety x y f n kind := WP.hit y n=true ->
 let cmd:=kind (O.drive f y) in
 if requests_write f y then layout (Store.acc 76599%num x) cmd
 else unchanged (Store.acc 76599%num x) cmd.
Lemma matched x y f n kind :
 active x 76042%num=false -> switches x y f n -> safety x y f n kind ->
 WP.hit y n=true ->
 status_issue x = (if active x 79019%num then Some (kind (ex_request x)) else None) ->
 paired (Some x) 76599%num status_issue (if WP.permit f y then Some (kind (O.drive f y)) else None).
Proof.
 move=> Reset Match Guard Hit Dut.
 have [Arm [Expr Permit]]:=Match Hit. have Safe:=Guard Hit.
 rewrite /CSRPortIRQRoute.CSRPortIRQRoute.writing Reset in Arm.
 change (active x 79019%num=true) in Arm.
 rewrite Arm Expr in Dut. rewrite Permit.
 case Request:(requests_write f y) in Safe |- *.
 - left. exact (conj Dut Safe).
 - right. exists x,(kind (O.drive f y)).
   exact (conj Logic.eq_refl (conj Dut (conj Safe Logic.eq_refl))).
Qed.
Lemma step {choices phase states st te}
 (snap:S.snapshot choices phase states st te) x f :
 let y:=C.current_values st in
 opcode (Store.acc 19145%num y)=O.literal32 f ->
 regular x y -> clear x -> aligned x y ->
 switches x y f 256 -> switches x y f 768 ->
 safety x y f 256 Supervisor -> safety x y f 768 Machine ->
 RequestsStatus.issue (Some x) y.
Proof.
 move=> y Code [Reset [Trap [Live NoFault]]] [U [S0 M]] [Same [Len Width]] Sup Mach SafeS SafeM.
 have [NoRet _]:=CSRPortBaseCommands.CSRPortBaseCommands.harmless snap f Code.
 have D:=status_dut x y Width Len Same.
 unfold arbitration,CSRPortWindow.CSRPortWindow.reset,choose in D. rewrite Reset Trap U S0 M in D.
 have R:=status_ref y f Code.
 change (returns y=None) in NoRet.
 unfold status_rest,branch in R. rewrite Live NoFault NoRet in R.
 unfold RequestsStatus.issue. rewrite R.
 unfold slot in D |- *.
 case SFlag:(WP.hit y 256) in D |- *.
 - exact (matched x y f 256 Supervisor Reset Sup SafeS SFlag D).
 case MFlag:(WP.hit y 768) in D |- *.
 - exact (matched x y f 768 Machine Reset Mach SafeM MFlag D).
 have Off:status_issue x=None by rewrite D;case:(active x 79019%num).
 case:(WP.permit f y);left;exact (conj Off Logic.I).
Qed.
Print Assumptions step.
End Status.
Module Value.
Import CSRPortValueInstructions CSRPortValuePolicy CSRPortValueRoute.CSRPortValueRoute
 CSRPortDeniedValue.CSRPortDeniedValue.
Definition clear x := active x 78833%num=false /\ active x 78813%num=false.
Definition safety x y f n v := WP.hit y n=true -> requests_write f y=false ->
 CSRPortIRQPolicy.unchanged (read x v) (O.drive f y).
Lemma matched x y f n v (dut:Store.t -> option command) :
 active x 76042%num=false -> switches x y f n -> safety x y f n v ->
 dut x = (if active x 79019%num then slot y n (ex_request x) None else None) ->
 corresponds (Some x) v dut (if WP.permit f y then slot y n (O.drive f y) None else None).
Proof.
 move=> Reset Match Guard D. unfold slot in D |- *.
 case Hit:(WP.hit y n) in D |- *.
 - have [Arm [Expr Permit]]:=Match Hit.
   rewrite /CSRPortIRQRoute.CSRPortIRQRoute.writing Reset in Arm.
   change (active x 79019%num=true) in Arm.
   rewrite Arm Expr in D. rewrite Permit.
   case Request:(requests_write f y).
   + left. exact D.
   + right. left. exists x,(O.drive f y).
     exact (conj Logic.eq_refl (conj D (conj (Guard Hit Request) Logic.eq_refl))).
 - have Off:dut x=None by rewrite D;case:(active x 79019%num).
   case:(WP.permit f y);left;exact Off.
Qed.
Lemma step {choices phase states st te}
 (snap:S.snapshot choices phase states st te) x f :
 let y:=C.current_values st in
 opcode (Store.acc 19145%num y)=O.literal32 f ->
 regular x y -> clear x -> aligned x y ->
 switches x y f 323 -> switches x y f 835 ->
 safety x y f 323 76569%num -> safety x y f 835 76579%num ->
 RequestsValue.issue (Some x) y.
Proof.
 move=> y Code [Reset [Trap [Live NoFault]]] [Page Misaligned] [Same [Len Width]] Sup Mach SafeS SafeM.
 have [_ NoBranch]:=CSRPortBaseCommands.CSRPortBaseCommands.harmless snap f Code.
 have DS:=stval_dut x y Width Len Same.
 have DM:=mtval_dut x y Width Len Same.
 unfold stval_arbitration,CSRPortWindow.CSRPortWindow.reset,choose in DS. rewrite Reset Trap Page in DS.
 unfold mtval_arbitration,CSRPortWindow.CSRPortWindow.reset,choose in DM. rewrite Reset Trap Page Misaligned in DM.
 have RS:=stval_ref y f Code. have RM:=mtval_ref y f Code.
 change (source_41194 y=None) in NoBranch.
 unfold stval_rest,branch in RS. rewrite Live NoFault in RS.
 unfold mtval_rest,branch in RM. rewrite Live NoFault NoBranch in RM.
 unfold RequestsValue.issue. rewrite RS RM. split.
 - exact (matched x y f 323 76569%num stval_issue Reset Sup SafeS DS).
 - exact (matched x y f 835 76579%num mtval_issue Reset Mach SafeM DM).
Qed.
Print Assumptions step.
End Value.
End CSRPortStateBranches.
