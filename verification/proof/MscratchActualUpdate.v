From Coq Require Import List ZArith Arith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane MscratchUpdateTypesOptimized MscratchTypeCertificatesFast MscratchActualStep RFWriteCone ParameterizedRFTransitionCone MscratchFit.
Module MscratchActualUpdate.
Lemma update_selection {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (41981%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
 if is_zero (Store.acc (43834%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
 then LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (41899%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
 else LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (43833%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have MU : List.In lo_module_0_stmt_19572 NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.statements.
 { unfold NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.statements. do 218! right. left. reflexivity. }
 have MM : List.In lo_module_0_stmt_19571 NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.statements.
 { unfold NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.statements. do 217! right. left. reflexivity. }
 have NU := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41981%num) _ (NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.pending _ MU).
 have NM := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43833%num) _ (NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.pending _ MM).
 have [TU VU] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (41981%num) _ NU Logic.eq_refl.
 have [TM VM] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (43833%num) _ NM Logic.eq_refl.
 have CurrentType := NutProof.MscratchUpdateTypesOptimized.MscratchUpdateTypesOptimized.leaf_type view (41899%num) ltac:(unfold NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.leaves; do 24! right; left; reflexivity).
 have UpdateType := NutProof.MscratchUpdateTypesOptimized.MscratchUpdateTypesOptimized.update_type view.
 rewrite UpdateType in TU. cbn [LoFirrtl.type_of_fexpr] in TU. rewrite CurrentType in TU.
 case MaskType: (TE.vtyp (43833%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) => [a|b|c|d| | | |]; rewrite MaskType in TU; try discriminate TU.
 have Maxn : maxn a 64 = 64.
 { injection TU as Equal. exact (Logic.eq_sym Equal). }
 have Bound : a <= 64 by rewrite -Maxn leq_maxl.
 have Max : Nat.max a 64 = 64.
 { apply Nat.max_r. exact (elimT (@leP a 64) Bound). }
 have MaskWidth : size (Store.acc (43833%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = a.
 { rewrite -TM MaskType in VM. by rewrite VM NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 rewrite NutProof.RFWriteCone.RFWriteCone.value_mux in VU.
 cbn [LoFirrtl.type_of_fexpr] in VU.
 rewrite MaskType CurrentType Maxn Max !NutProof.RFWriteCone.RFWriteCone.value_ref in VU.
 case Enable: (is_zero (Store.acc (43834%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Enable /= subnn zext0 in VU.
 - rewrite Enable in VU.
   change (Store.acc (41981%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
     LoCircuit.LoCircuit.fit (Fuint 64) (zext (64-a) (Store.acc (43833%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in VU.
   rewrite (NutProof.MscratchFit.MscratchFit.fit_zext_to _ _ _ MaskWidth Bound) in VU. exact VU.
Qed.
Print Assumptions update_selection.
End MscratchActualUpdate.
