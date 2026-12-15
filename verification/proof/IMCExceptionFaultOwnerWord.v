From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFOutputWordTypes DUTIBFAlignedAssume ReferenceImmediateMuxSemantics.
Module IMCExceptionFaultOwnerWord.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IBFOutputWordTypes.IBFOutputWordTypes DUTIBFAlignedAssume.DUTIBFAlignedAssume.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids
 LoCircuit.LoCircuit.type_env TE.vtyp.

(* The full 32-bit fetch window is zero extended, including a potential
   second halfword above a compressed instruction. *)
Theorem frontend_word {choices phase previous inputs states}
 (v:edge_view choices phase previous inputs states) :
 Store.acc 47213%num (lane_store v) = zext 32 (Store.acc 51300%num (lane_store v)) /\
 size (Store.acc 51300%num (lane_store v)) = 32.
Proof.
 have [word [Eval Sink]] := view_connections v 47213%num output_body output_pending.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value output_body choices phase [::] _ _ _ Logic.eq_refl) in Eval.
 injection Eval as Same. rewrite -Same in Sink.
 change (Store.acc 47213%num (lane_store v) =
    LoCircuit.LoCircuit.fit (TE.vtyp 47213%num (view_types v))
      (LoFirrtl.eunop_op (Upad 64) (TE.vtyp 51300%num (view_types v)) (Store.acc 51300%num (lane_store v)))) in Sink.
 have T0 := IBFOutputWordTypes.IBFOutputWordTypes.field_type v 51300%num (Fuint 32) (or_introl Logic.eq_refl).
 have T1 := IBFOutputWordTypes.IBFOutputWordTypes.field_type v 47213%num (Fuint 64) (or_intror (or_introl Logic.eq_refl)).
 rewrite T0 T1 in Sink.
 have [SourceType [source [_ SourceSink]]] :=
   ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation v (76,5) 51300%num
     (@Eref VarOrder.T 51528%num) Logic.eq_refl Logic.eq_refl.
 have Width : size (Store.acc 51300%num (lane_store v)) = 32
   by rewrite SourceSink -SourceType T0 fit_uint_low size_low.
 split; last exact Width.
 cbn [LoFirrtl.eunop_op] in Sink. rewrite Width in Sink.
 change (Store.acc 47213%num (lane_store v) =
   LoCircuit.LoCircuit.fit (Fuint 64) (zext 32 (Store.acc 51300%num (lane_store v)))) in Sink.
 rewrite Sink. apply fit_at_width. by rewrite size_zext Width.
Qed.
(* The exact 64-bit quantity carried by EXWBLegalInstructionRun. *)
Corollary owner_encoding {choices phase previous inputs states}
 (v:edge_view choices phase previous inputs states) :
 let word := LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 47213%num (lane_store v)) in
 word = zext 32 (low 32 word).
Proof.
 have [E W] := frontend_word v.
 have Width : size (zext 32 (Store.acc 51300%num (lane_store v))) = 64 by rewrite size_zext W.
 have L := @low_zext 32 (Store.acc 51300%num (lane_store v)).
 rewrite W in L.
 cbv zeta. rewrite E (fit_at_width 64 _ Width).
 by rewrite L.
Qed.
Print Assumptions frontend_word.
Print Assumptions owner_encoding.
End IMCExceptionFaultOwnerWord.
