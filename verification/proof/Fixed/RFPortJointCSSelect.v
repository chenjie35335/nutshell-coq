From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutFixed Require Import RFPortJointNoAGates.
From NutFixed Require Import RFPortJointClockPins RFPortJointPageTypes RFPortJointBits.
From NutFixed Require Import RFPortJointCompressedTypes RFPortJointBits RFPortJointPacket
 RFPortJointSelect RFPortJointFormat RFPortJointCompressedLiteral.
Module RFJointCSSelect.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits CSRRead.
Lemma m86119:check_node dictionary lo_module_0_stmt_10962.
Proof. vm_compute;reflexivity. Qed.
Lemma m85479:check_node dictionary lo_module_0_stmt_10963.
Proof. vm_compute;reflexivity. Qed.
Definition checks:=[::lo_module_0_stmt_11561;lo_module_0_stmt_11562;lo_module_0_stmt_11563;lo_module_0_stmt_11564;lo_module_0_stmt_11565;lo_module_0_stmt_11566;lo_module_0_stmt_11567;lo_module_0_stmt_11568;lo_module_0_stmt_11569;lo_module_0_stmt_11570;lo_module_0_stmt_11571;lo_module_0_stmt_11572;lo_module_0_stmt_11573;lo_module_0_stmt_11574;lo_module_0_stmt_11575;lo_module_0_stmt_11576;lo_module_0_stmt_11577].
Lemma checked:all (check_node dictionary) checks.
Proof. vm_compute;reflexivity. Qed.
Inductive kind:=SP4|SP|CI|UI.
Definition value sp:=from_nat 5 (match sp with SP4=>14|SP=>13|CI=>12|UI=>11 end).
Definition form sp:=match sp with SP4=>RFJointFormat.SP4|SP=>RFJointFormat.SP|CI=>RFJointFormat.CI|UI=>RFJointFormat.UI end.
Definition seed sp:=[::(85546%num,(Fuint 5,value sp))].
Definition ctrl:=[::85545%num;85544%num;85542%num;85540%num;85538%num;85536%num;85534%num;85532%num;85530%num;85528%num;85526%num;85524%num;85522%num;85520%num;85518%num;85516%num;85514%num].
Definition choice sp:=match sp with SP4=>85516%num|SP=>85518%num|CI=>85520%num|UI=>85522%num end.
Lemma tests sp:all (fun v=>V.check_value_target v [::v==choice sp] (V.run_value_flow (seed sp) checks)) ctrl.
Proof. destruct sp;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Lemma enabled_word (bits:seq bool) b: bits=[::b] -> ~~is_zero bits=b.
Proof. move=> ->. by case:b. Qed.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma controls sp:Store.acc 85546%num s=value sp ->
 forall v,List.In v ctrl -> enabled s v=(v==choice sp).
Proof.
 move=> Val v M.
 have Z:=RFJointCompressedTypes.typed snap 85546%num (Fuint 5) (or_introl Logic.eq_refl).
 have F:V.frontier_facts te s (seed sp).
 { constructor;first exact (conj Z Val). constructor. }
 have Test:=N.all_list_member _ _ _ _ (tests sp) M.
 have W:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s F (equations snap _ checked) Test.
 exact (enabled_word (Store.acc v s) (v==choice sp) W).
Qed.
Lemma small (b:bool):extract 1 0 (Store.acc 83858%num s)=[::b;false] ->
 enabled s 85479%num=true.
Proof.
 move=> Bits. have [T1 [Y _]]:=raw snap 86119%num 83858%num 1 0 m86119.
 have [_ D]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85479)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary T.value_ref T.value_literal in D.
 cbn [LoFirrtl.type_of_fexpr] in D. rewrite T1 Y Bits in D.
 by rewrite /enabled D;destruct b.
Qed.
Theorem path sp (b:bool):extract 1 0 (Store.acc 83858%num s)=[::b;false] ->
 Store.acc 85546%num s=value sp -> RFJointPacket.path true (form sp) s.
Proof.
 move=> Pair Val. have Lit:=small b Pair. have Active:=controls sp Val.
 have C85545:=Active 85545%num ltac:(by left).
 have C85544:=Active 85544%num ltac:(do 1 right;by left).
 have C85542:=Active 85542%num ltac:(do 2 right;by left).
 have C85540:=Active 85540%num ltac:(do 3 right;by left).
 have C85538:=Active 85538%num ltac:(do 4 right;by left).
 have C85536:=Active 85536%num ltac:(do 5 right;by left).
 have C85534:=Active 85534%num ltac:(do 6 right;by left).
 have C85532:=Active 85532%num ltac:(do 7 right;by left).
 have C85530:=Active 85530%num ltac:(do 8 right;by left).
 have C85528:=Active 85528%num ltac:(do 9 right;by left).
 have C85526:=Active 85526%num ltac:(do 10 right;by left).
 have C85524:=Active 85524%num ltac:(do 11 right;by left).
 have C85522:=Active 85522%num ltac:(do 12 right;by left).
 have C85520:=Active 85520%num ltac:(do 13 right;by left).
 have C85518:=Active 85518%num ltac:(do 14 right;by left).
 have C85516:=Active 85516%num ltac:(do 15 right;by left).
 have C85514:=Active 85514%num ltac:(do 16 right;by left).
 destruct sp.
 - split;first exact Lit.
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85514).
   apply RFJointSelect.second;last (apply RFJointSelect.on;exact C85516).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85518).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85520).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85522).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85524).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85526).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85528).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85530).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85532).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85534).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85536).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85538).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85540).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85542).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85544).
   apply RFJointSelect.off. exact C85545.
 - split;first exact Lit.
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85514).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85516).
   apply RFJointSelect.second;last (apply RFJointSelect.on;exact C85518).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85520).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85522).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85524).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85526).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85528).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85530).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85532).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85534).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85536).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85538).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85540).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85542).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85544).
   apply RFJointSelect.off. exact C85545.
 - split;first exact Lit.
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85514).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85516).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85518).
   apply RFJointSelect.second;last (apply RFJointSelect.on;exact C85520).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85522).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85524).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85526).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85528).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85530).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85532).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85534).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85536).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85538).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85540).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85542).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85544).
   apply RFJointSelect.off. exact C85545.
 - split;first exact Lit.
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85514).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85516).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85518).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85520).
   apply RFJointSelect.second;last (apply RFJointSelect.on;exact C85522).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85524).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85526).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85528).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85530).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85532).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85534).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85536).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85538).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85540).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85542).
   apply RFJointSelect.first;last (apply RFJointSelect.off;exact C85544).
   apply RFJointSelect.off. exact C85545.
Qed.
End Run.
Print Assumptions path.
End RFJointCSSelect.
