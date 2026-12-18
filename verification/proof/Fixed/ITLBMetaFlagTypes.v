From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaFlagAccess ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBMetaFlagTypes.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem actual {choices phase previous sample states} (view:edge_view choices phase previous sample states):
 TE.vtyp 5966%num(view_types view)=Fuint 1 /\ TE.vtyp 5954%num(view_types view)=Fuint 8.
Proof.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have T6710:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 6710%num(Fuint 1) ITLBMetaFlagAccess.ITLBMetaFlagAccess.checked_0.
 have T6649:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 6649%num(Fuint 1) ITLBMetaFlagAccess.ITLBMetaFlagAccess.checked_1.
 have[T6709 _]:=view_nodes view _ _ (snode_is_pending _ _ _ ITLBMetaFlagAccess.ITLBMetaFlagAccess.present_2).
 change(TE.vtyp 6709%num(view_types view)=Fuint 1)in T6709.
 have[T6708 _]:=view_nodes view _ _ (snode_is_pending _ _ _ ITLBMetaFlagAccess.ITLBMetaFlagAccess.present_3).
 change(TE.vtyp 6708%num(view_types view)=Fuint 1)in T6708.
 have[T6705 _]:=view_nodes view _ _ (snode_is_pending _ _ _ ITLBMetaFlagAccess.ITLBMetaFlagAccess.present_4).
 change(TE.vtyp 6705%num(view_types view)=Fuint 1)in T6705.
 have T6691:TE.vtyp 6691%num(view_types view)=Fuint 8.
 { apply(ITLBTypeQuery.ITLBTypeQuery.typed Snap 6691%num(Fuint 8)); vm_compute; reflexivity. }
 have T6690:TE.vtyp 6690%num(view_types view)=Fuint 8.
 { apply(ITLBTypeQuery.ITLBTypeQuery.typed Snap 6690%num(Fuint 8)); vm_compute; reflexivity. }
 have[T6704 _]:=view_nodes view _ _ (snode_is_pending _ _ _ (ITLBMetaFlagAccess.ITLBMetaFlagAccess.member _ ltac:(unfold ITLBMetaFlagCone.ITLBMetaFlagCone.nodes; by left))).
 cbn[LoFirrtl.type_of_fexpr]in T6704. rewrite T6710 T6709 in T6704.
 have[T6706 _]:=view_nodes view _ _ (snode_is_pending _ _ _ (ITLBMetaFlagAccess.ITLBMetaFlagAccess.member _ ltac:(unfold ITLBMetaFlagCone.ITLBMetaFlagCone.nodes; right; by left))).
 cbn[LoFirrtl.type_of_fexpr]in T6706. rewrite T6649 T6708 in T6706.
 have[T6703 _]:=view_nodes view _ _ (snode_is_pending _ _ _ (ITLBMetaFlagAccess.ITLBMetaFlagAccess.member _ ltac:(unfold ITLBMetaFlagCone.ITLBMetaFlagCone.nodes; right; right; by left))).
 cbn[LoFirrtl.type_of_fexpr]in T6703. rewrite T6706 T6705 in T6703.
 have[T5966 _]:=view_nodes view _ _ (snode_is_pending _ _ _ (ITLBMetaFlagAccess.ITLBMetaFlagAccess.member _ ltac:(unfold ITLBMetaFlagCone.ITLBMetaFlagCone.nodes; right; right; right; by left))).
 cbn[LoFirrtl.type_of_fexpr]in T5966. rewrite T6704 T6703 in T5966.
 have[T5954 _]:=view_nodes view _ _ (snode_is_pending _ _ _ (ITLBMetaFlagAccess.ITLBMetaFlagAccess.member _ ltac:(unfold ITLBMetaFlagCone.ITLBMetaFlagCone.nodes; right; right; right; right; by left))).
 cbn[LoFirrtl.type_of_fexpr]in T5954. rewrite T6691 T6690 in T5954.
 exact(conj T5966 T5954).
Qed.
Print Assumptions actual.
End ITLBMetaFlagTypes.
