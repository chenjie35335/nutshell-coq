From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRootInstances LoExpressionFacts.
From NutFixed Require Import UpdatedStatic CheckerSnapshot.

From NutProof Require Import ParameterizedRFTransitionCone X0ConnectionEquations.
From NutFixed Require Import CheckerRows CSRZero.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import CheckerRows.CheckerRows.
Module PTEBindings.
Definition positions := [::98519;99304;101713;102461;94195;93015;93337;92679;91649;91650;91651;91652;91653;91654;92385;91677;91688;85815;88504;90186;91565;91566;91567;91568;91569;91570;92378;91593;91604;85812;88501;90183;91481;91482;91483;91484;91485;91486;92371;91509;91520;85809;88498;90180].
Definition statements := [::lo_module_0_stmt_98519;lo_module_0_stmt_99304;lo_module_0_stmt_101713;lo_module_0_stmt_102461;lo_module_0_stmt_94195;lo_module_0_stmt_93015;lo_module_0_stmt_93337;lo_module_0_stmt_92679;lo_module_0_stmt_91649;lo_module_0_stmt_91650;lo_module_0_stmt_91651;lo_module_0_stmt_91652;lo_module_0_stmt_91653;lo_module_0_stmt_91654;lo_module_0_stmt_92385;lo_module_0_stmt_91677;lo_module_0_stmt_91688;lo_module_0_stmt_85815;lo_module_0_stmt_88504;lo_module_0_stmt_90186;lo_module_0_stmt_91565;lo_module_0_stmt_91566;lo_module_0_stmt_91567;lo_module_0_stmt_91568;lo_module_0_stmt_91569;lo_module_0_stmt_91570;lo_module_0_stmt_92378;lo_module_0_stmt_91593;lo_module_0_stmt_91604;lo_module_0_stmt_85812;lo_module_0_stmt_88501;lo_module_0_stmt_90183;lo_module_0_stmt_91481;lo_module_0_stmt_91482;lo_module_0_stmt_91483;lo_module_0_stmt_91484;lo_module_0_stmt_91485;lo_module_0_stmt_91486;lo_module_0_stmt_92371;lo_module_0_stmt_91509;lo_module_0_stmt_91520;lo_module_0_stmt_85809;lo_module_0_stmt_88498;lo_module_0_stmt_90180].
Definition fields : seq (VarOrder.T * nat) := [::(4298%num,3);(3605%num,64);(3649%num,32);(3644%num,1);(3607%num,1);(10713%num,1);(10765%num,64);(10784%num,1);(10836%num,64);(10855%num,1);(10907%num,64);(3636%num,64);(1752%num,64);(1044%num,64);(8256%num,64);(9034%num,64);(9654%num,64);(10120%num,64);(10434%num,64);(12939%num,64);(10661%num,64);(10129%num,64);(10436%num,64);(12943%num,64);(10667%num,64);(10138%num,64);(10438%num,64);(12947%num,64);(10672%num,64)].
Lemma widths : all (fun p => check_wire S.table S.base p.1 p.2) fields = true.
Proof. vm_compute. reflexivity. Qed.
Lemma locations : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i => i < size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Definition supported (st:C.stmt) := match st with
 | Snode _ _ => true | Sfcnct v _ => ~~ (v \in C.reg_ids lo_module_0_stmts)
 | _ => false end.
Lemma support : all supported statements.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env.
Lemma pending st : List.In st statements -> List.In st nut_pending.
Proof.
 move=> M. unfold nut_pending,C.pending. apply List.filter_In. split.
 - rewrite -locations in M. apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions);
   last exact M. move=> i InList. exact (N.all_list_member _ _ _ _ bounds InList).
 - have Ok := N.all_list_member _ _ _ _ support M.
   destruct st; try discriminate Ok; [reflexivity|exact Ok].
Qed.

Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 move=> H. have P := pending _ H. unfold nut_pending,C.pending in P.
 apply List.filter_In in P. exact (proj1 P).
Qed.
Local Opaque C.pending S.base S.table TE.vtyp.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Lemma typ v w : List.In (v,w) fields -> TE.vtyp v te = Fuint w.
Proof.
 move=> In. apply (wire snap). exact (N.all_list_member _ _ _ _ widths In).
Qed.
Lemma connected v x w : List.In (v,w) fields ->
 List.In (@Sfcnct VarOrder.T v (@Eref VarOrder.T x)) statements ->
 Store.acc v (C.current_values state) = C.fit (Fuint w) (Store.acc x (C.current_values state)).
Proof.
 move=> T H. have [word [V Fit]] := S.connections snap _ _ (pending _ H).
 change (Some (Store.acc x (C.current_values state)) = Some word) in V.
 by rewrite -(Some_inj V) (typ _ _ T) in Fit.
Qed.
Lemma copied v x w : TE.vtyp x te = Fuint w ->
 List.In (@Snode VarOrder.T v (@Eref VarOrder.T x)) statements ->
 Store.acc v (C.current_values state) = C.fit (Fuint w) (Store.acc x (C.current_values state)).
Proof.
 move=> T H. have [_ Fit] := CSRZero.CSRZero.node _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ H)) Logic.eq_refl.
 cbn [L.type_of_fexpr] in Fit. by rewrite T value_ref in Fit.
Qed.
End Snapshot.
End PTEBindings.
From NutFixed Require Import CheckerWiring TLBBindings TLBReadMuxGeneral.
Import PTEBindings.

Module PTEQueue.

(* In a one-entry flow queue the two pointers are constant and equal.
   Empty routes the incoming bits even when enq.valid is low. A full
   queue uses the old RAM word even on simultaneous retire and replace. *)
Definition empty_flag (v:bits) :=
 zext (maxn (size v) 1 - size v) v == zext (maxn (size v) 1 - 1) [::false].
Lemma empty_bit b : empty_flag [::b] = ~~ b.
Proof. by case: b. Qed.
Definition queue_word (s:Store.t) full ram :=
 C.fit (Fuint 64) (if empty_flag (Store.acc full s) then Store.acc 4275%num s else Store.acc ram s).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.base S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma walker_input :
 Store.acc 9654%num s = C.fit (Fuint 64) (Store.acc 4275%num s).
Proof.
 rewrite (connected snap 9654%num 9034%num 64 ltac:(unfold fields; do 16 right; by left) ltac:(unfold statements; do 7 right; by left)).
 rewrite (connected snap 9034%num 9033%num 64 ltac:(unfold fields; do 15 right; by left) ltac:(unfold statements; do 6 right; by left)).
 rewrite (copied snap 9033%num 8256%num 64 (typ snap 8256%num 64 ltac:(unfold fields; do 14 right; by left)) ltac:(unfold statements; do 5 right; by left)).
 rewrite (connected snap 8256%num 1044%num 64 ltac:(unfold fields; do 14 right; by left) ltac:(unfold statements; do 4 right; by left)).
 rewrite (connected snap 1044%num 1043%num 64 ltac:(unfold fields; do 13 right; by left) ltac:(unfold statements; do 3 right; by left)).
 rewrite (copied snap 1043%num 1752%num 64 (typ snap 1752%num 64 ltac:(unfold fields; do 12 right; by left)) ltac:(unfold statements; do 2 right; by left)).
 rewrite (connected snap 1752%num 3636%num 64 ltac:(unfold fields; do 12 right; by left) ltac:(unfold statements; do 1 right; by left)).
 rewrite (connected snap 3636%num 4275%num 64 ltac:(unfold fields; do 11 right; by left) ltac:(unfold statements; do 0 right; by left)).
 by rewrite !fit_idempotent.
Qed.
Lemma dequeue_2 :
 Store.acc 10434%num s = queue_word s 10713%num 10765%num.
Proof.
 have [T10779 V10779] := node_legacy choices phase [::] te s 10779%num _
   (S.nodes snap 10779%num _ (member lo_module_0_stmt_91649 ltac:(unfold statements; do 8 right; by left))) Logic.eq_refl.
 have [T10761 V10761] := node_legacy choices phase [::] te s 10761%num _
   (S.nodes snap 10761%num _ (member lo_module_0_stmt_91650 ltac:(unfold statements; do 9 right; by left))) Logic.eq_refl.
 have [T10760 V10760] := node_legacy choices phase [::] te s 10760%num _
   (S.nodes snap 10760%num _ (member lo_module_0_stmt_91651 ltac:(unfold statements; do 10 right; by left))) Logic.eq_refl.
 have [T10758 V10758] := node_legacy choices phase [::] te s 10758%num _
   (S.nodes snap 10758%num _ (member lo_module_0_stmt_91652 ltac:(unfold statements; do 11 right; by left))) Logic.eq_refl.
 have [T10778 V10778] := node_legacy choices phase [::] te s 10778%num _
   (S.nodes snap 10778%num _ (member lo_module_0_stmt_91653 ltac:(unfold statements; do 12 right; by left))) Logic.eq_refl.
 have [T10764 V10764] := node_legacy choices phase [::] te s 10764%num _
   (S.nodes snap 10764%num _ (member lo_module_0_stmt_91654 ltac:(unfold statements; do 13 right; by left))) Logic.eq_refl.
 have [T10750 V10750] := node_legacy choices phase [::] te s 10749%num _
   (S.nodes snap 10749%num _ (member lo_module_0_stmt_91677 ltac:(unfold statements; do 15 right; by left))) Logic.eq_refl.
 change (TE.vtyp 10779%num te = Fuint 1) in T10779.
 change (Store.acc 10779%num s = [::false]) in V10779.
 cbn [LoFirrtl.type_of_fexpr] in T10761, T10760, V10761, V10760.
 rewrite T10779 in T10761, T10760.
 rewrite T10779 value_ref V10779 in V10761, V10760.
 change (TE.vtyp 10758%num te = Fuint 1) in T10758.
 change (TE.vtyp 10778%num te = Fuint 1) in T10778.
 rewrite value_binary in V10758. rewrite value_binary in V10778. rewrite value_binary in V10764.
 cbn [LoFirrtl.type_of_fexpr] in V10758, V10778, V10764.
 rewrite T10761 T10760 !value_ref V10761 V10760 in V10758.
 change (Store.acc 10758%num s = [::true]) in V10758.
 have T10713 := (typ snap 10713%num 1 ltac:(unfold fields; do 5 right; by left)).
 rewrite T10713 value_ref value_literal in V10778.
 change (Store.acc 10778%num s = [::empty_flag (Store.acc 10713%num s)]) in V10778.
 rewrite T10758 T10778 !value_ref V10758 V10778 in V10764.
 rewrite (value_mux64 (@Eref VarOrder.T 10764%num) (@Eref VarOrder.T 10120%num) (@Eref VarOrder.T 10765%num) s te (typ snap 10120%num 64 ltac:(unfold fields; do 17 right; by left)) (typ snap 10765%num 64 ltac:(unfold fields; do 6 right; by left))) in V10750.
 cbn [LoFirrtl.type_of_fexpr] in V10750.
 rewrite (typ snap 10120%num 64 ltac:(unfold fields; do 17 right; by left)) (typ snap 10765%num 64 ltac:(unfold fields; do 6 right; by left)) !value_ref V10764 in V10750.
 rewrite (connected snap 10434%num 10749%num 64 ltac:(unfold fields; do 18 right; by left) ltac:(unfold statements; do 16 right; by left)) V10750 (connected snap 10120%num 9654%num 64 ltac:(unfold fields; do 17 right; by left) ltac:(unfold statements; do 14 right; by left)) (walker_input) /queue_word.
 case: (empty_flag (Store.acc 10713%num s)).
 - change (C.fit (Fuint 64) (C.fit (Fuint 64) (C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc 4275%num s)))) =
    C.fit (Fuint 64) (Store.acc 4275%num s)). by rewrite !fit_idempotent.
 - change (C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc 10765%num s)) =
    C.fit (Fuint 64) (Store.acc 10765%num s)). by rewrite !fit_idempotent.
Qed.
Lemma dequeue_1 :
 Store.acc 10436%num s = queue_word s 10784%num 10836%num.
Proof.
 have [T10850 V10850] := node_legacy choices phase [::] te s 10850%num _
   (S.nodes snap 10850%num _ (member lo_module_0_stmt_91565 ltac:(unfold statements; do 20 right; by left))) Logic.eq_refl.
 have [T10832 V10832] := node_legacy choices phase [::] te s 10832%num _
   (S.nodes snap 10832%num _ (member lo_module_0_stmt_91566 ltac:(unfold statements; do 21 right; by left))) Logic.eq_refl.
 have [T10831 V10831] := node_legacy choices phase [::] te s 10831%num _
   (S.nodes snap 10831%num _ (member lo_module_0_stmt_91567 ltac:(unfold statements; do 22 right; by left))) Logic.eq_refl.
 have [T10829 V10829] := node_legacy choices phase [::] te s 10829%num _
   (S.nodes snap 10829%num _ (member lo_module_0_stmt_91568 ltac:(unfold statements; do 23 right; by left))) Logic.eq_refl.
 have [T10849 V10849] := node_legacy choices phase [::] te s 10849%num _
   (S.nodes snap 10849%num _ (member lo_module_0_stmt_91569 ltac:(unfold statements; do 24 right; by left))) Logic.eq_refl.
 have [T10835 V10835] := node_legacy choices phase [::] te s 10835%num _
   (S.nodes snap 10835%num _ (member lo_module_0_stmt_91570 ltac:(unfold statements; do 25 right; by left))) Logic.eq_refl.
 have [T10821 V10821] := node_legacy choices phase [::] te s 10820%num _
   (S.nodes snap 10820%num _ (member lo_module_0_stmt_91593 ltac:(unfold statements; do 27 right; by left))) Logic.eq_refl.
 change (TE.vtyp 10850%num te = Fuint 1) in T10850.
 change (Store.acc 10850%num s = [::false]) in V10850.
 cbn [LoFirrtl.type_of_fexpr] in T10832, T10831, V10832, V10831.
 rewrite T10850 in T10832, T10831.
 rewrite T10850 value_ref V10850 in V10832, V10831.
 change (TE.vtyp 10829%num te = Fuint 1) in T10829.
 change (TE.vtyp 10849%num te = Fuint 1) in T10849.
 rewrite value_binary in V10829. rewrite value_binary in V10849. rewrite value_binary in V10835.
 cbn [LoFirrtl.type_of_fexpr] in V10829, V10849, V10835.
 rewrite T10832 T10831 !value_ref V10832 V10831 in V10829.
 change (Store.acc 10829%num s = [::true]) in V10829.
 have T10784 := (typ snap 10784%num 1 ltac:(unfold fields; do 7 right; by left)).
 rewrite T10784 value_ref value_literal in V10849.
 change (Store.acc 10849%num s = [::empty_flag (Store.acc 10784%num s)]) in V10849.
 rewrite T10829 T10849 !value_ref V10829 V10849 in V10835.
 rewrite (value_mux64 (@Eref VarOrder.T 10835%num) (@Eref VarOrder.T 10129%num) (@Eref VarOrder.T 10836%num) s te (typ snap 10129%num 64 ltac:(unfold fields; do 21 right; by left)) (typ snap 10836%num 64 ltac:(unfold fields; do 8 right; by left))) in V10821.
 cbn [LoFirrtl.type_of_fexpr] in V10821.
 rewrite (typ snap 10129%num 64 ltac:(unfold fields; do 21 right; by left)) (typ snap 10836%num 64 ltac:(unfold fields; do 8 right; by left)) !value_ref V10835 in V10821.
 rewrite (connected snap 10436%num 10820%num 64 ltac:(unfold fields; do 22 right; by left) ltac:(unfold statements; do 28 right; by left)) V10821 (connected snap 10129%num 9654%num 64 ltac:(unfold fields; do 21 right; by left) ltac:(unfold statements; do 26 right; by left)) (walker_input) /queue_word.
 case: (empty_flag (Store.acc 10784%num s)).
 - change (C.fit (Fuint 64) (C.fit (Fuint 64) (C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc 4275%num s)))) =
    C.fit (Fuint 64) (Store.acc 4275%num s)). by rewrite !fit_idempotent.
 - change (C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc 10836%num s)) =
    C.fit (Fuint 64) (Store.acc 10836%num s)). by rewrite !fit_idempotent.
Qed.
Lemma dequeue_0 :
 Store.acc 10438%num s = queue_word s 10855%num 10907%num.
Proof.
 have [T10921 V10921] := node_legacy choices phase [::] te s 10921%num _
   (S.nodes snap 10921%num _ (member lo_module_0_stmt_91481 ltac:(unfold statements; do 32 right; by left))) Logic.eq_refl.
 have [T10903 V10903] := node_legacy choices phase [::] te s 10903%num _
   (S.nodes snap 10903%num _ (member lo_module_0_stmt_91482 ltac:(unfold statements; do 33 right; by left))) Logic.eq_refl.
 have [T10902 V10902] := node_legacy choices phase [::] te s 10902%num _
   (S.nodes snap 10902%num _ (member lo_module_0_stmt_91483 ltac:(unfold statements; do 34 right; by left))) Logic.eq_refl.
 have [T10900 V10900] := node_legacy choices phase [::] te s 10900%num _
   (S.nodes snap 10900%num _ (member lo_module_0_stmt_91484 ltac:(unfold statements; do 35 right; by left))) Logic.eq_refl.
 have [T10920 V10920] := node_legacy choices phase [::] te s 10920%num _
   (S.nodes snap 10920%num _ (member lo_module_0_stmt_91485 ltac:(unfold statements; do 36 right; by left))) Logic.eq_refl.
 have [T10906 V10906] := node_legacy choices phase [::] te s 10906%num _
   (S.nodes snap 10906%num _ (member lo_module_0_stmt_91486 ltac:(unfold statements; do 37 right; by left))) Logic.eq_refl.
 have [T10892 V10892] := node_legacy choices phase [::] te s 10891%num _
   (S.nodes snap 10891%num _ (member lo_module_0_stmt_91509 ltac:(unfold statements; do 39 right; by left))) Logic.eq_refl.
 change (TE.vtyp 10921%num te = Fuint 1) in T10921.
 change (Store.acc 10921%num s = [::false]) in V10921.
 cbn [LoFirrtl.type_of_fexpr] in T10903, T10902, V10903, V10902.
 rewrite T10921 in T10903, T10902.
 rewrite T10921 value_ref V10921 in V10903, V10902.
 change (TE.vtyp 10900%num te = Fuint 1) in T10900.
 change (TE.vtyp 10920%num te = Fuint 1) in T10920.
 rewrite value_binary in V10900. rewrite value_binary in V10920. rewrite value_binary in V10906.
 cbn [LoFirrtl.type_of_fexpr] in V10900, V10920, V10906.
 rewrite T10903 T10902 !value_ref V10903 V10902 in V10900.
 change (Store.acc 10900%num s = [::true]) in V10900.
 have T10855 := (typ snap 10855%num 1 ltac:(unfold fields; do 9 right; by left)).
 rewrite T10855 value_ref value_literal in V10920.
 change (Store.acc 10920%num s = [::empty_flag (Store.acc 10855%num s)]) in V10920.
 rewrite T10900 T10920 !value_ref V10900 V10920 in V10906.
 rewrite (value_mux64 (@Eref VarOrder.T 10906%num) (@Eref VarOrder.T 10138%num) (@Eref VarOrder.T 10907%num) s te (typ snap 10138%num 64 ltac:(unfold fields; do 25 right; by left)) (typ snap 10907%num 64 ltac:(unfold fields; do 10 right; by left))) in V10892.
 cbn [LoFirrtl.type_of_fexpr] in V10892.
 rewrite (typ snap 10138%num 64 ltac:(unfold fields; do 25 right; by left)) (typ snap 10907%num 64 ltac:(unfold fields; do 10 right; by left)) !value_ref V10906 in V10892.
 rewrite (connected snap 10438%num 10891%num 64 ltac:(unfold fields; do 26 right; by left) ltac:(unfold statements; do 40 right; by left)) V10892 (connected snap 10138%num 9654%num 64 ltac:(unfold fields; do 25 right; by left) ltac:(unfold statements; do 38 right; by left)) (walker_input) /queue_word.
 case: (empty_flag (Store.acc 10855%num s)).
 - change (C.fit (Fuint 64) (C.fit (Fuint 64) (C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc 4275%num s)))) =
    C.fit (Fuint 64) (Store.acc 4275%num s)). by rewrite !fit_idempotent.
 - change (C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc 10907%num s)) =
    C.fit (Fuint 64) (Store.acc 10907%num s)). by rewrite !fit_idempotent.
Qed.
Lemma data_2:Store.acc 11606%num s=queue_word s 10713%num 10765%num.
Proof.
 have L:chain S.table S.base CheckerWiring.regs 64 11606%num 10434%num [::91023;92079] by vm_compute;reflexivity.
 by rewrite (path_value snap _ _ _ _ L) dequeue_2 /queue_word fit_idempotent.
Qed.
Lemma data_1:Store.acc 11607%num s=queue_word s 10784%num 10836%num.
Proof.
 have L:chain S.table S.base CheckerWiring.regs 64 11607%num 10436%num [::91022;92078] by vm_compute;reflexivity.
 by rewrite (path_value snap _ _ _ _ L) dequeue_1 /queue_word fit_idempotent.
Qed.
Lemma data_0:Store.acc 11608%num s=queue_word s 10855%num 10907%num.
Proof.
 have L:chain S.table S.base CheckerWiring.regs 64 11608%num 10438%num [::91021;92077] by vm_compute;reflexivity.
 by rewrite (path_value snap _ _ _ _ L) dequeue_0 /queue_word fit_idempotent.
Qed.
End Runtime.
Print Assumptions data_0.
Print Assumptions data_1.
Print Assumptions data_2.
End PTEQueue.
Module PTECapture.

Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.base S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
(* This is the unchanged DUT report mux, including all non-response and
   reset cases. Its 32-bit physical address bound is proved, not assumed. *)
Theorem captured :
 size (Store.acc 3649%num s)=32 /\
 Store.acc 4275%num s=(if TLBReadMuxGeneral.TLBReadMuxGeneral.selected s
   then C.fit (Fuint 64) (Store.acc 3605%num s) else zeros 64) /\
 Store.acc 4278%num s=(if TLBReadMuxGeneral.TLBReadMuxGeneral.selected s
   then zext 32 (Store.acc 3649%num s) else zeros 64) /\
 Store.acc 4280%num s=[::TLBReadMuxGeneral.TLBReadMuxGeneral.selected s].
Proof.
 have T4298 := (typ snap 4298%num 3 ltac:(unfold fields; do 0 right; by left)).
 have T3605 := (typ snap 3605%num 64 ltac:(unfold fields; do 1 right; by left)).
 have T3649 := (typ snap 3649%num 32 ltac:(unfold fields; do 2 right; by left)).
 have T3644 := (typ snap 3644%num 1 ltac:(unfold fields; do 3 right; by left)).
 have T3607 := (typ snap 3607%num 1 ltac:(unfold fields; do 4 right; by left)).
 have N5017 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5017%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (4298%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. left. reflexivity. }
 have N5042 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5042%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; false]) (@Eref VarOrder.T (4298%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. left. reflexivity. }
 have N5059 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5059%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; false]) (@Eref VarOrder.T (4298%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. left. reflexivity. }
 have N4282 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4282%num)
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3644%num)) (@Eref VarOrder.T (3607%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. left. reflexivity. }
 have N5093 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5093%num)
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3644%num)) (@Eref VarOrder.T (3607%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. left. reflexivity. }
 have N5025 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5025%num)
  (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. left. reflexivity. }
 have N5027 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5027%num)
  (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. left. reflexivity. }
 have N5029 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5029%num)
  (@Econst VarOrder.T (Fuint 1) [:: false]).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. left. reflexivity. }
 have N5072 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5072%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5093%num)) (@Eref VarOrder.T (3605%num)) (@Eref VarOrder.T (5025%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5073 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5073%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5093%num)) (@Eref VarOrder.T (3649%num)) (@Eref VarOrder.T (5027%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5074 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5074%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5093%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (5029%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5051 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5051%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5059%num)) (@Eref VarOrder.T (5072%num)) (@Eref VarOrder.T (5025%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5052 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5052%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5059%num)) (@Eref VarOrder.T (5073%num)) (@Eref VarOrder.T (5027%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5053 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5053%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5059%num)) (@Eref VarOrder.T (5074%num)) (@Eref VarOrder.T (5029%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5024 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5024%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5042%num)) (@Eref VarOrder.T (5025%num)) (@Eref VarOrder.T (5051%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5026 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5026%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5042%num)) (@Eref VarOrder.T (5027%num)) (@Eref VarOrder.T (5052%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5028 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5028%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5042%num)) (@Eref VarOrder.T (5029%num)) (@Eref VarOrder.T (5053%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4589 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4589%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5017%num)) (@Eref VarOrder.T (5025%num)) (@Eref VarOrder.T (5024%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4590 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4590%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5017%num)) (@Eref VarOrder.T (5027%num)) (@Eref VarOrder.T (5026%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4591 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4591%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5017%num)) (@Eref VarOrder.T (5029%num)) (@Eref VarOrder.T (5028%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4275 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4275%num)
  (@Eref VarOrder.T (4589%num)).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4278 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4278%num)
  (@Eref VarOrder.T (4590%num)).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4280 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4280%num)
  (@Eref VarOrder.T (4591%num)).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have Width : size (Store.acc (3649%num) s) = 32.
 { have [word [Ev Fit]] := S.connections snap (3649%num) (@Eref VarOrder.T (4321%num)) ProtocolConnections.member98488.
   by rewrite Fit T3649 fit_uint_low size_low. }
 have [T4282 [T4275 [T4278 [T4280 Captured]]]] := TLBReadMuxGeneral.TLBReadMuxGeneral.capture
 choices phase te s T4298 T3605 T3649 T3644 T3607
 N5017 N5042 N5059 N4282 N5093 N5025 N5027 N5029 N5072 N5073 N5074 N5051 N5052 N5053 N5024 N5026 N5028 N4589 N4590 N4591 N4275 N4278 N4280 Width.
 exact (conj Width Captured).
Qed.
End Runtime.
End PTECapture.
Print Assumptions PTECapture.captured.
