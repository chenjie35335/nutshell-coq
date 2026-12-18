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
From NutFixed Require Import CSRPortSoftware CSRPortTrap CSRPortTrapRoute CSRPortGuard CSRPortGuardIntent CSRPortGuardPolicy CSRPortGuardRoute CSRPortRequestsTrap.
Module CSRPortSyncCells.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortTransaction.CSRPortTransaction
 CSRPortPlainAccess.CSRPortPlainAccess CSRPortGuardPolicy.CSRPortGuardPolicy.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition addresses := [::321;322;834;774;833;773;771;770].
Definition selected y := exists n,List.In n addresses /\ CSRPortWritePolicy.CSRPortWritePolicy.hit y n=true.
Lemma decide y : selected y \/ ~selected y.
Proof.
 unfold selected. case E:(List.existsb (CSRPortWritePolicy.CSRPortWritePolicy.hit y) addresses).
 - left. by apply List.existsb_exists.
 - right. move=> Exists. apply List.existsb_exists in Exists. by rewrite Exists in E.
Qed.
Lemma supported n : List.In n addresses ->
 CSRPortPermission.CSRPortPermission.writable n /\ CSRPortPlainEnable.CSRPortPlainEnable.ordinary n.
Proof.
 unfold addresses;cbn [List.In].
 move=> [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|FalseCase]]]]]]]];last contradiction.
 all: split;vm_compute;reflexivity.
Qed.
Definition limits x y f n v r prior :=
 CSRPortWritePolicy.CSRPortWritePolicy.hit y n=true ->
 if requests_write f y then permitted r (Store.acc v x) (Store.acc prior y) (Software (CSRPortOpcode.CSRPortOpcode.drive f y))
 else retained_silent r (Store.acc v x).
Definition prior x y f :=
 CSRPortSoftware.CSRPortSoftware.retained x y f 321 76571%num /\
 CSRPortSoftware.CSRPortSoftware.retained x y f 322 76575%num /\
 CSRPortSoftware.CSRPortSoftware.retained x y f 834 76581%num /\
 CSRPortSoftware.CSRPortSoftware.retained x y f 774 76593%num /\
 CSRPortSoftware.CSRPortSoftware.retained x y f 833 76583%num /\
 CSRPortSoftware.CSRPortSoftware.retained x y f 773 76595%num /\
 CSRPortSoftware.CSRPortSoftware.retained x y f 771 76589%num /\
 CSRPortSoftware.CSRPortSoftware.retained x y f 770 76591%num /\
 limits x y f 833 76583%num EPC 20529%num /\
 limits x y f 773 76595%num VEC 19340%num /\
 limits x y f 771 76589%num IRQ 21020%num /\
 limits x y f 770 76591%num EXC 21023%num.
Definition controls x y f :=
 forall n,List.In n addresses -> CSRPortSoftware.CSRPortSoftware.enabled x y f n.
Definition passive x y f n v := CSRPortWritePolicy.CSRPortWritePolicy.hit y n=true -> requests_write f y=false ->
 CSRPortSilent.CSRPortSilent.silent (read x v) (CSRPortOpcode.CSRPortOpcode.drive f y).
Definition prepared x y f :=
 passive x y f 321 76571%num /\
 passive x y f 322 76575%num /\
 passive x y f 834 76581%num /\
 passive x y f 774 76593%num /\
 passive x y f 833 76583%num /\
 passive x y f 773 76595%num /\
 passive x y f 771 76589%num /\
 passive x y f 770 76591%num /\
 limits x y f 833 76583%num EPC 20529%num /\
 limits x y f 773 76595%num VEC 19340%num /\
 limits x y f 771 76589%num IRQ 21020%num /\
 limits x y f 770 76591%num EXC 21023%num.
Lemma outside x y f : ~selected y -> controls x y f /\ prepared x y f.
Proof.
 move=> Out. have Miss n (H:List.In n addresses) (Hit:CSRPortWritePolicy.CSRPortWritePolicy.hit y n=true) : False.
 { apply Out. exists n. exact (conj H Hit). }
 split.
 - move=> n H Hit. exact (False_rect _ (Miss _ H Hit)).
 - unfold prepared. do 11 (split;first (move=> Hit;exfalso;refine (Miss _ _ Hit);unfold addresses;cbn [List.In];repeat first [left;reflexivity|right])).
   move=> Hit. exfalso. refine (Miss _ _ Hit). unfold addresses;cbn [List.In];repeat first [left;reflexivity|right].
Qed.
Lemma prepare {choices phase states st te} (snap:S.snapshot choices phase states st te) x f :
 let y:=C.current_values st in
 CSRPortPlainFrame.CSRPortPlainFrame.frame x y ->
 reads f x y -> matched f x y -> privilege_prior x y -> denied y=false ->
 prior x y f -> controls x y f /\ prepared x y f.
Proof.
 move=> y Frame Read Match Priv Good Prior.
 split.
 - move=> n In. have [Writable Ordinary]:=supported n In.
   exact (CSRPortSoftware.CSRPortSoftware.normal snap x f n Frame Match Priv Good Writable Ordinary).
 - move:Prior=> [A [B [D [E [F0 [G [H [I0 Tail]]]]]]]].
   split;first exact (CSRPortSoftware.CSRPortSoftware.passive x y f 321 76571%num Frame Read A).
   split;first exact (CSRPortSoftware.CSRPortSoftware.passive x y f 322 76575%num Frame Read B).
   split;first exact (CSRPortSoftware.CSRPortSoftware.passive x y f 834 76581%num Frame Read D).
   split;first exact (CSRPortSoftware.CSRPortSoftware.passive x y f 774 76593%num Frame Read E).
   split;first exact (CSRPortSoftware.CSRPortSoftware.passive x y f 833 76583%num Frame Read F0).
   split;first exact (CSRPortSoftware.CSRPortSoftware.passive x y f 773 76595%num Frame Read G).
   split;first exact (CSRPortSoftware.CSRPortSoftware.passive x y f 771 76589%num Frame Read H).
   split;first exact (CSRPortSoftware.CSRPortSoftware.passive x y f 770 76591%num Frame Read I0).
   exact Tail.
Qed.
Module TrapCells.
Import CSRPortTrap.CSRPortTrapIntent CSRPortTrapRelaxed.
Lemma slot x y f n v (dut:Store.t -> option command) (spec:Store.t -> option command) :
 (forall z, fetched f z -> active z 19315%num=false ->
 spec z=if CSRPortWritePolicy.CSRPortWritePolicy.permit f z then CSRPortTrapRoute.CSRPortTrapRoute.slot z n (CSRPortOpcode.CSRPortOpcode.drive f z) None else None) ->
 (size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y -> active x 77895%num=false ->
 dut x=if CSRPortIRQRoute.CSRPortIRQRoute.writing x then CSRPortTrapRoute.CSRPortTrapRoute.slot y n (CSRPortALU.CSRPortALU.ex_request x) None else None) ->
 fetched f y -> CSRPortSelectors.CSRPortSelectors.aligned x y ->
 active x 77895%num=false -> active y 19315%num=false ->
 CSRPortSoftware.CSRPortSoftware.enabled x y f n -> passive x y f n v ->
 corresponds (Some x) v dut (spec y).
Proof.
 move=> Ref Dut Fetch [Same [Len Width]] Clear NoFault Armed Keep.
 rewrite (Ref y Fetch NoFault). have D:=Dut Width Len Same Clear.
 unfold CSRPortTrapRoute.CSRPortTrapRoute.slot in D |- *. case Hit:(CSRPortWritePolicy.CSRPortWritePolicy.hit y n) in D |- *.
 - have [Live [Expr Permit]]:=Armed Hit.
   rewrite Live Expr in D. rewrite Permit.
   case Request:(requests_write f y).
   + left. exact D.
   + right. exists x,(CSRPortOpcode.CSRPortOpcode.drive f y). split;first reflexivity. split;first exact D.
     split;first exact (Keep Hit Request). reflexivity.
 - have Off:dut x=None by rewrite D;case:(CSRPortIRQRoute.CSRPortIRQRoute.writing x).
   have Empty:(if CSRPortWritePolicy.CSRPortWritePolicy.permit f y then @None command else None)=None by case:(CSRPortWritePolicy.CSRPortWritePolicy.permit f y).
   rewrite Empty. left. exact Off.
Qed.
Lemma group x y f :
 fetched f y -> CSRPortSelectors.CSRPortSelectors.aligned x y ->
 active x 77895%num=false -> active y 19315%num=false ->
 controls x y f -> prepared x y f -> RequestsTrap.issue (Some x) y.
Proof.
 move=> Fetch Addr Clear NoFault Ctrl [A [B [D [E [F0 [G [H [I0 [J [K [L M]]]]]]]]]]].
 unfold RequestsTrap.issue.
 have P0:=slot x y f 321 76571%num sepc_issue sepc_reference
    (fun z H0 Clear0=>CSRPortTrapRoute.CSRPortTrapRoute.sepc_ref z f (proj1 H0) Clear0 (proj2 H0)) (CSRPortTrapRoute.CSRPortTrapRoute.sepc_dut x y)
    Fetch Addr Clear NoFault (Ctrl 321 ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right])) A.
 have P1:=slot x y f 322 76575%num scause_issue scause_reference
    (fun z H0 Clear0=>CSRPortTrapRoute.CSRPortTrapRoute.scause_ref z f (proj1 H0) Clear0 (proj2 H0)) (CSRPortTrapRoute.CSRPortTrapRoute.scause_dut x y)
    Fetch Addr Clear NoFault (Ctrl 322 ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right])) B.
 have P2:=slot x y f 834 76581%num mcause_issue mcause_reference
    (fun z H0 Clear0=>CSRPortTrapRoute.CSRPortTrapRoute.mcause_ref z f (proj1 H0) Clear0 (proj2 H0)) (CSRPortTrapRoute.CSRPortTrapRoute.mcause_dut x y)
    Fetch Addr Clear NoFault (Ctrl 834 ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right])) D.
 have P3:=slot x y f 774 76593%num mcounteren_issue mcounteren_reference
    (fun z H0 Clear0=>CSRPortTrapRoute.CSRPortTrapRoute.mcounteren_ref z f (proj1 H0) Clear0 (proj2 H0)) (CSRPortTrapRoute.CSRPortTrapRoute.mcounteren_dut x y)
    Fetch Addr Clear NoFault (Ctrl 774 ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right])) E.
 exact (conj P0 (conj P1 (conj P2 P3))).
Qed.
Print Assumptions group.
End TrapCells.
Module GuardCells.
Import CSRPortGuardIntent.Instructions CSRPortGuardPolicy.CSRPortGuardPolicy CSRPortGuardRelaxed.
Lemma slot x y f n v r p (dut:Store.t -> option command) (spec:Store.t -> option command) :
 (forall z, fetched f z -> active z 19315%num=false ->
 spec z=if CSRPortWritePolicy.CSRPortWritePolicy.permit f z then CSRPortGuardRoute.CSRPortGuardRoute.slot z n (CSRPortOpcode.CSRPortOpcode.drive f z) None else None) ->
 (size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y -> active x 77895%num=false ->
 dut x=if CSRPortIRQRoute.CSRPortIRQRoute.writing x then CSRPortGuardRoute.CSRPortGuardRoute.slot y n (CSRPortALU.CSRPortALU.ex_request x) None else None) ->
 fetched f y -> CSRPortSelectors.CSRPortSelectors.aligned x y ->
 active x 77895%num=false -> active y 19315%num=false ->
 CSRPortSoftware.CSRPortSoftware.enabled x y f n -> passive x y f n v ->
 limits x y f n v r p ->
 corresponds (Some x) v r (Store.acc p y) dut (spec y).
Proof.
 move=> Ref Dut Fetch [Same [Len Width]] Clear NoFault Armed Keep Safe.
 rewrite (Ref y Fetch NoFault). have D:=Dut Width Len Same Clear.
 unfold CSRPortGuardRoute.CSRPortGuardRoute.slot in D |- *. case Hit:(CSRPortWritePolicy.CSRPortWritePolicy.hit y n) in D |- *.
 - have [Live [Expr Permit]]:=Armed Hit.
   rewrite Live Expr in D. rewrite Permit.
   have Rule:=Safe Hit.
   case Request:(requests_write f y) in Rule |- *.
   + left. exact (conj D Rule).
   + right. exists x,(CSRPortOpcode.CSRPortOpcode.drive f y). split;first reflexivity. split;first exact D.
     split;first exact (Keep Hit Request). exact (conj Rule Logic.eq_refl).
 - have Off:dut x=None by rewrite D;case:(CSRPortIRQRoute.CSRPortIRQRoute.writing x).
   have Empty:(if CSRPortWritePolicy.CSRPortWritePolicy.permit f y then @None command else None)=None by case:(CSRPortWritePolicy.CSRPortWritePolicy.permit f y).
   rewrite Empty. left. exact (conj Off Logic.I).
Qed.
Lemma group x y f :
 fetched f y -> CSRPortSelectors.CSRPortSelectors.aligned x y ->
 active x 77895%num=false -> active y 19315%num=false ->
 controls x y f -> prepared x y f -> RequestsGuard.issue (Some x) y.
Proof.
 move=> Fetch Addr Clear NoFault Ctrl [A [B [D [E [F0 [G [H [I0 [J [K [L M]]]]]]]]]]].
 unfold RequestsGuard.issue.
 have P0:=slot x y f 833 76583%num EPC 20529%num mepc_issue mepc_reference
    (fun z H0 Clear0=>CSRPortGuardRoute.CSRPortGuardRoute.mepc_ref z f (proj1 H0) Clear0 (proj2 H0)) (CSRPortGuardRoute.CSRPortGuardRoute.mepc_dut x y)
    Fetch Addr Clear NoFault (Ctrl 833 ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right])) F0 J.
 have P1:=slot x y f 773 76595%num VEC 19340%num mtvec_issue mtvec_reference
    (fun z H0 Clear0=>CSRPortGuardRoute.CSRPortGuardRoute.mtvec_ref z f (proj1 H0) Clear0 (proj2 H0)) (CSRPortGuardRoute.CSRPortGuardRoute.mtvec_dut x y)
    Fetch Addr Clear NoFault (Ctrl 773 ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right])) G K.
 have P2:=slot x y f 771 76589%num IRQ 21020%num mideleg_issue mideleg_reference
    (fun z H0 Clear0=>CSRPortGuardRoute.CSRPortGuardRoute.mideleg_ref z f (proj1 H0) Clear0 (proj2 H0)) (CSRPortGuardRoute.CSRPortGuardRoute.mideleg_dut x y)
    Fetch Addr Clear NoFault (Ctrl 771 ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right])) H L.
 have P3:=slot x y f 770 76591%num EXC 21023%num medeleg_issue medeleg_reference
    (fun z H0 Clear0=>CSRPortGuardRoute.CSRPortGuardRoute.medeleg_ref z f (proj1 H0) Clear0 (proj2 H0)) (CSRPortGuardRoute.CSRPortGuardRoute.medeleg_dut x y)
    Fetch Addr Clear NoFault (Ctrl 770 ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right])) I0 M.
 exact (conj P0 (conj P1 (conj P2 P3))).
Qed.
Print Assumptions group.
End GuardCells.
Print Assumptions outside.
Print Assumptions prepare.
End CSRPortSyncCells.
