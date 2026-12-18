From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import ForwardNodes RFPortJointBits RFPortJointFlushLine CSRPortFrontendRoute CSRPortPCFlush.
Module CSRPortPCFetchResponse.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
Definition reply s:= if is_zero (Store.acc 5843%num s) then Store.acc 5565%num s else Store.acc 5697%num s.
Definition user word:=extract 81 0 (C.fit (Fuint 87) word).
Definition packet word:=(extract 38 0 (user word),extract 77 39 (user word)).
Lemma p5759:chain S.table S.base regs 87 5759%num 5697%num [::96771].
Proof. vm_compute;reflexivity. Qed.
Lemma p180:chain S.table S.base regs 87 180%num 5565%num [::102786;97005].
Proof. vm_compute;reflexivity. Qed.
Lemma p1334:chain S.table S.base regs 87 1334%num 5798%num [::102314;96731].
Proof. vm_compute;reflexivity. Qed.
Lemma p81609:chain S.table S.base regs 39 81609%num 87056%num [::15981;9555].
Proof. vm_compute;reflexivity. Qed.
Lemma p81607:chain S.table S.base regs 39 81607%num 87055%num [::15982;9556].
Proof. vm_compute;reflexivity. Qed.
Lemma p81804:List.In lo_module_0_stmt_15831 lo_module_0_stmts.
Proof.
 have M:List.In lo_module_0_stmt_15831 (CheckerWiring.select [::15831]).
 { have Row:CheckerWiring.select [::15831]=[::lo_module_0_stmt_15831] by vm_compute;reflexivity.
   rewrite Row. by left. }
 apply (selected_nth_member (@Sskip VarOrder.T) _ [::15831]);last exact M.
 move=> i [<-|[]]. vm_compute;reflexivity.
Qed.
Lemma wires: check_wire S.table S.base 5759%num 87 && check_wire S.table S.base 180%num 87 &&
 check_wire S.table S.base 81804%num 82 && (~~KeyTrie.seen 81804%num regs).
Proof. vm_compute;reflexivity. Qed.
Lemma m5798:check_node dictionary lo_module_0_stmt_96683.
Proof. vm_compute;reflexivity. Qed.
Lemma m87056:check_node dictionary lo_module_0_stmt_9534.
Proof. vm_compute;reflexivity. Qed.
Lemma m87055:check_node dictionary lo_module_0_stmt_9535.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem response:Store.acc 1334%num s=C.fit (Fuint 87) (reply s).
Proof.
 have /andP[/andP[/andP[X Y] _] _]:=wires.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5798)) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr] in V.
 rewrite (wire snap _ _ X) (wire snap _ _ Y) in V.
 change (Store.acc 5798%num s=C.fit (Fuint 87) (if ~~is_zero (Store.acc 5843%num s)
  then zext 0 (Store.acc 5759%num s) else zext 0 (Store.acc 180%num s))) in V.
 rewrite (path_value snap _ _ _ _ p1334) V !zext0 (path_value snap _ _ _ _ p5759)
   (path_value snap _ _ _ _ p180) /reply.
 by case:(is_zero (Store.acc 5843%num s));rewrite !fitted_twice.
Qed.
Theorem sample:Store.acc 81804%num s=user (reply s).
Proof.
 have /andP[/andP[_ W] Clear]:=wires.
 have [word [Eval Value]]:=S.connections snap _ _ (connection_pending _ _ p81804 Clear).
 change (Some (extract 81 0 (Store.acc 1334%num s))=Some word) in Eval.
 inversion Eval;subst word.
 have Size:size (extract 81 0 (Store.acc 1334%num s))=82 by exact (size_extract _ _ _).
 by rewrite Value (wire snap _ _ W) (fit_at_width _ _ Size) response.
Qed.
Theorem capture:
 (C.fit (Fuint 39) (Store.acc 81609%num s),C.fit (Fuint 39) (Store.acc 81607%num s))=packet (reply s).
Proof.
 have [_ [A IA]]:=RFJointBits.raw snap 87056%num 81804%num 38 0 m87056.
 have [_ [B IB]]:=RFJointBits.raw snap 87055%num 81804%num 77 39 m87055.
 change (size (extract 38 0 (Store.acc 81804%num s))=39) in IA.
 change (size (extract 77 39 (Store.acc 81804%num s))=39) in IB.
 by rewrite (path_value snap _ _ _ _ p81609) (path_value snap _ _ _ _ p81607) !fitted_twice
   A B (fit_at_width _ _ IA) (fit_at_width _ _ IB) sample.
Qed.
End Edge.
Print Assumptions capture.
End CSRPortPCFetchResponse.
