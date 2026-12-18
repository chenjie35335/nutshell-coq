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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot ForwardNodes CSRPortPCIBFPorts CSRPortPCIBFCells RFPortObservation RFPortProduct.
Module CSRPortPCIBFMode.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 CSRPortPCIBFPorts.CSRPortPCIBFPorts ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary S.base R.eval_module.
Inductive mode:= Idle|Extra|Wait|Jump.
Definition code m:=match m with Idle=>[::false;false]|Extra=>[::true;false]|Wait=>[::false;true]|Jump=>[::true;true] end.
Definition record_pc (m:mode) s:=match m with Idle=>Store.acc 81781%num s | Extra=>extra s | _=>Store.acc 86756%num s end.
Definition pins (m:mode) s:=
 Store.acc 86813%num s=[::if m is Idle then true else false] /\
 Store.acc 86831%num s=[::if m is Extra then true else false] /\
 Store.acc 86846%num s=[::if m is Wait then true else false] /\
 Store.acc 86854%num s=[::if m is Jump then true else false].
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma selectors m:Store.acc 86762%num s=code m -> pins m s.
Proof.
 move=> H.
 have [_ V86813]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m86813)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V86813.
 cbn [L.type_of_fexpr] in V86813. rewrite (wire snap _ _ t86762) H in V86813.
 have [_ V86831]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m86831)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V86831.
 cbn [L.type_of_fexpr] in V86831. rewrite (wire snap _ _ t86762) H in V86831.
 have [_ V86846]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m86846)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V86846.
 cbn [L.type_of_fexpr] in V86846. rewrite (wire snap _ _ t86762) H in V86846.
 have [_ V86854]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m86854)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V86854.
 cbn [L.type_of_fexpr] in V86854. rewrite (wire snap _ _ t86762) H in V86854.
 rewrite /pins V86813 V86831 V86846 V86854. by destruct m;repeat split.
Qed.
Lemma current_pc m:Store.acc 86762%num s=code m ->
 CSRPortPCFIFO.CSRPortPCFIFO.clear s=false -> Store.acc 86767%num s=put (record_pc m s).
Proof.
 move=> M Clean. have [A [B [D E]]]:=selectors _ M.
 rewrite (proj2 (current snap Clean)) /location /opt A B D E.
 by destruct m.
Qed.
End Edge.
Import CSRPortPCIBFCells.CSRPortPCIBFCells.
Lemma width {choices phase prev i states} (v:edge_view choices phase prev i states) init start xs past b:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs prev past ->
 size (Store.acc (reg b) (lane_store v))=CSRPortPCIBFCells.CSRPortPCIBFCells.width b.
Proof.
 move=> Init Log. destruct past as [|x past].
 - have E:start=prev by inversion Log. subst prev.
   have [st [Root Cold]]:=initial _ _ _ b Init.
   by rewrite (carry v b _ Root) Cold size_zeros.
 - have [p [u [j [w _]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   by rewrite (carry v b _ (view_root w)) (next w b) fit_uint_low size_low.
Qed.
Lemma decode (v:bits):size v= 2 ->exists m,v=code m.
Proof.
 case:v=>[|a [|b [|c more]]];try discriminate.
 move=> _. destruct a,b;[exists Jump|exists Extra|exists Wait|exists Idle];reflexivity.
Qed.
Theorem actual {choices phase prev i states} (v:edge_view choices phase prev i states) init start xs past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs prev past ->
 exists m,Store.acc 86762%num (lane_store v)=code m.
Proof.
 move=> Init Log. have W:size (Store.acc 86762%num (lane_store v))= 2 :=width v _ _ _ _ Phase Init Log.
 exact (decode _ W).
Qed.
Print Assumptions current_pc.
Print Assumptions actual.
End CSRPortPCIBFMode.
