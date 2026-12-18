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
From NutFixed Require Import RFPortJointEntry.
From NutFixed Require Import RFPortJointClockPins CSRPortLaunch.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortJointFaultFire CSRPortIFUFaultExecute CSRPortIFUCacheStateBits.
From NutFixed Require Import CSRPortIFUFaultTypes CSRPortIFUFaultResponse.
Module CSRPortIFUFaultLSU.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointFaultFire ActualFlatEdgeView ActualRegisterLane.
Lemma m80226:check_node dictionary lo_module_0_stmt_18488.
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase previous inputs states} (v:edge_view choices phase previous inputs states).
Local Notation s:=(C.current_values (view_state v)).
Local Notation te:=(view_types v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUFaultTypes.CSRPortIFUFaultTypes.widths snap).
Theorem stalled : is_zero (Store.acc 76439%num s)=true ->
 Store.acc 76059%num s=[::false] /\ Store.acc 76024%num s=[::false] /\ Store.acc 76021%num s=[::false].
Proof.
 move=> Stop.
 have [Ty [word [_ Save]]]:=S.nodes snap _ _ (find_member _ m80226).
 rewrite -Ty (wt 80226%num 1 ltac:(vm_compute;reflexivity)) in Save.
 have [q Q]:=ActualEdgeSnapshot.fit_bit word. rewrite Q in Save.
 have [p P]:=ActualEdgeSnapshot.fit_bit (Store.acc 8337%num s).
 have E76059:Store.acc 76059%num s=[::p] by rewrite (path_value snap _ _ _ _ RFJointClockPins.p76059) P.
 have [l L]:=ActualEdgeSnapshot.fit_bit (Store.acc 80187%num s).
 have E76024:Store.acc 76024%num s=[::l] by rewrite (path_value snap _ _ _ _ RFJointClockPins.p76024) L.
 have [d D]:=ActualEdgeSnapshot.fit_bit (Store.acc 80186%num s).
 have E76021:Store.acc 76021%num s=[::d] by rewrite (path_value snap _ _ _ _ RFJointClockPins.p76021) D.
 have Facts:V.frontier_facts te s (CSRPortIFUFaultResponse.CSRPortIFUFaultResponse.frontier p l d q).
 { constructor; first exact (conj (wt 76059%num 1 ltac:(vm_compute;reflexivity)) E76059).
   constructor; first exact (conj (wt 76024%num 1 ltac:(vm_compute;reflexivity)) E76024).
   constructor; first exact (conj (wt 76021%num 1 ltac:(vm_compute;reflexivity)) E76021).
   constructor; first exact (conj (wt 80226%num 1 ltac:(vm_compute;reflexivity)) Save). constructor. }
 have [_ Out]:=CSRPortIFUFaultResponse.CSRPortIFUFaultResponse.control_value v p l d q 80198%num (Fuint 1) _ Facts (or_introl Logic.eq_refl).
 rewrite (path_value snap _ _ _ _ p76439) Out in Stop.
 rewrite E76059 E76024 E76021.
 destruct p,l,d,q;try discriminate. split;[reflexivity|split;reflexivity].
Qed.
End Run.
Print Assumptions stalled.
End CSRPortIFUFaultLSU.
