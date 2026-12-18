From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import TypeFlowCertificates TypeFlowCheckedFieldsSound.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot.
From NutFixed Require Import ITLBFlagTypes.
Module ITLBTypeQuery.
Import CheckerRows.CheckerRows.
Definition checked id typ := TypeFlowCheckedFieldsSound.TypeFlowCheckedFieldsSound.check_fields [::(id,typ)]
 (propagate_node_types ITLBFlagTypes.ITLBFlagTypes.nodes (frontier_type_table ITLBFlagTypes.ITLBFlagTypes.fields)).
Local Opaque lo_module_0_stmts C.reg_ids C.type_env S.table TE.vtyp
 TypeFlowCheckedFieldsSound.TypeFlowCheckedFieldsSound.check_fields propagate_node_types frontier_type_table
 ITLBFlagTypes.ITLBFlagTypes.nodes.
Theorem typed {choices phase states state te}(snap:S.snapshot choices phase states state te) id typ :
 checked id typ=true -> TE.vtyp id te=typ.
Proof.
 move=> Check.
 have Front:frontier_type_facts te ITLBFlagTypes.ITLBFlagTypes.fields.
 { apply List.Forall_forall. move=> p H. apply List.in_map_iff in H as [i[Eq M]]. subst p.
   exact(wire snap i.1 i.2(N.all_list_member _ _ _ _ ITLBFlagTypes.ITLBFlagTypes.wires M)). }
 have Equations:List.Forall(type_node_equation te)ITLBFlagTypes.ITLBFlagTypes.nodes.
 { apply List.Forall_forall. move=> st H.
   have Ok:=N.all_list_member _ _ _ _ ITLBFlagTypes.ITLBFlagTypes.tags H.
   have Present:=ITLBFlagTypes.ITLBFlagTypes.member st H.
   destruct st; try discriminate Ok. exact(proj1(S.nodes snap _ _ Present)). }
 unfold checked in Check.
 exact(@TypeFlowCheckedFieldsSound.TypeFlowCheckedFieldsSound.sound ITLBFlagTypes.ITLBFlagTypes.fields
 ITLBFlagTypes.ITLBFlagTypes.nodes [::(id,typ)] te Front Equations Check id typ (or_introl Logic.eq_refl)).
Qed.
Print Assumptions typed.
End ITLBTypeQuery.
