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
From NutFixed Require Import RFPortJointEntry RFPortJointClockEX RFPortJointClockPins.
Module RFJointClockHold.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins.
Lemma t8430:check_wire S.table S.base 8430%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p8430:chain S.table S.base regs 1 8430%num 76401%num [::23128].
Proof. vm_compute;reflexivity. Qed.
Lemma t8979:check_wire S.table S.base 8979%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p8979:chain S.table S.base regs 1 8979%num 81223%num [::16833].
Proof. vm_compute;reflexivity. Qed.
Definition nodes:=[::lo_module_0_stmt_23079;lo_module_0_stmt_23081].
Lemma checked:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed:=[::(8409%num,(Fuint 1,[::true]));(76446%num,(Fuint 1,[::false]))].
Lemma result:V.check_value_target 76401%num [::false] (V.run_value_flow seed nodes).
Proof. vm_compute;reflexivity. Qed.
Lemma m76446:check_node dictionary lo_module_0_stmt_23080.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary nodes.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma feedback : TE.vtyp 76446%num te=Fuint 1 /\
  Store.acc 76446%num s=Store.acc 8856%num s /\ size (Store.acc 76446%num s) = 1.
Proof.
 have [TT A]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m76446)) Logic.eq_refl.
 have [_ B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointEntry.m93363)) Logic.eq_refl.
 have Same:Store.acc 76446%num s=Store.acc 8856%num s by rewrite (RFJointEntry.fire snap) A B.
 cbn [LoFirrtl.type_of_fexpr] in A,TT.
 rewrite (wire snap _ _ RFJointEntry.t8353) (wire snap _ _ RFJointClockEX.t8918) in A,TT.
 split;first exact TT. split;first exact Same.
 rewrite -TT in A. rewrite A. change (TE.vtyp 76446%num te=Fuint 1) in TT. by rewrite TT T.fit_uint_low size_low.
Qed.
Theorem held : is_zero (Store.acc 8409%num s)=false ->
 is_zero (Store.acc 8856%num s)=true -> Store.acc 8924%num s=[::false].
Proof.
 move=> Live Stop. have [Ty [Eq W]]:=feedback.
 have [a A]:=bit _ (w8409 snap). rewrite A in Live. destruct a;last discriminate.
 have [b B]:=bit _ W. rewrite -Eq B in Stop. destruct b;first discriminate.
 have Facts:V.frontier_facts te s seed.
 { constructor;first exact (conj (wire snap _ _ t8409) A).
   constructor;first exact (conj Ty B). constructor. }
 have D:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ checked) result.
 have [_ E]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointEntry.m93370)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in E. cbn [LoFirrtl.type_of_fexpr] in E.
 rewrite (wire snap _ _ t8979) (wire snap _ _ t8430) in E.
 rewrite E (path_value snap _ _ _ _ p8430) D.
 rewrite RFJointEntry.comm. exact (RFJointClockEX.off _).
Qed.
End Run.
Print Assumptions held.
End RFJointClockHold.
