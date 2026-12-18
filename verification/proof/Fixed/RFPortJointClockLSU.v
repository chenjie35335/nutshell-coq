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
From NutFixed Require Import RFPortJointClockTypes RFPortJointClockPins.
Module RFJointClockLSU.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins.
Lemma t80153:check_wire S.table S.base 80153%num 3.
Proof. vm_compute;reflexivity. Qed.
Definition nodes:=[::lo_module_0_stmt_18328;lo_module_0_stmt_18332;lo_module_0_stmt_18342;lo_module_0_stmt_18488;lo_module_0_stmt_18492;lo_module_0_stmt_18493;lo_module_0_stmt_18494;lo_module_0_stmt_18496].
Lemma checked:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed a b:=[::(80153%num,(Fuint 3,zeros 3));(80211%num,(Fuint 1,[::false]));
 (80370%num,(Fuint 1,a));(80234%num,(Fuint 1,b));(80250%num,(Fuint 1,[::false]));
 (76059%num,(Fuint 1,[::false]));(76024%num,(Fuint 1,[::false]));(76021%num,(Fuint 1,[::false]))].
Lemma result:all (fun a=>all (fun b=>V.check_value_target 80198%num [::false] (V.run_value_flow (seed a b) nodes))
 (words 1)) (words 1).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary nodes.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem normal : Store.acc 80153%num s=zeros 3 -> is_zero (Store.acc 80211%num s)=true ->
 Store.acc 80464%num s=[::false] -> Store.acc 80187%num s=[::false] -> Store.acc 80186%num s=[::false] ->
 Store.acc 80198%num s<>[::false] -> Store.acc 80472%num s=[::true].
Proof.
 move=> Idle SC PF LD ST Live.
 have [x X]:=bit _ (proj2 (a80211 snap)). rewrite X in SC. destruct x;first discriminate.
 have [b B]:=bit _ (proj2 (a80472 snap)). destruct b;first exact B.
 exfalso. apply Live.
 have PF0:Store.acc 76059%num s=[::false] by rewrite -(page snap) PF.
 have LD0:Store.acc 76024%num s=[::false] by rewrite (path_value snap _ _ _ _ p76024) LD.
 have ST0:Store.acc 76021%num s=[::false] by rewrite (path_value snap _ _ _ _ p76021) ST.
 have Stop:Store.acc 80250%num s=[::false] by rewrite (path_value snap _ _ _ _ p80250) B.
 have [T1 A]:=a80370 snap. have [T2 D]:=a80234 snap.
 have Facts:V.frontier_facts te s (seed (Store.acc 80370%num s) (Store.acc 80234%num s)).
 { constructor; first exact (conj (wire snap _ _ t80153) Idle).
   constructor; first exact (conj (proj1 (a80211 snap)) X).
   constructor; first exact (conj T1 Logic.eq_refl).
   constructor; first exact (conj T2 Logic.eq_refl).
   constructor; first exact (conj (wire snap _ _ t80250) Stop).
   constructor; first exact (conj (wire snap _ _ t76059) PF0).
   constructor; first exact (conj (wire snap _ _ t76024) LD0).
   constructor; first exact (conj (wire snap _ _ t76021) ST0). constructor. }
 have Tested:=allP (allP result _ (listed _ _ A)) _ (listed _ _ D).
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ checked) Tested).
Qed.
End Run.
Print Assumptions normal.
End RFJointClockLSU.
