From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import DUTFrontendOpcodeBindings OpcodeWordProjection DecoderMaskMismatchProjection BooleanNodeZero ActualRegisterLane ParameterizedRFTransitionCone.
Module DUTFrontendOpcodeWord.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module B := DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.
Module L := ActualRegisterLane.ActualRegisterLane.
Section Actual.
Context {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states).
Local Opaque LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma instruction_type : TE.vtyp 46815%num (V.view_types view)=Fuint 32.
Proof.
 have Source:=B.wire_type choices phase previous inputs states view 47213%num 64 (or_introl Logic.eq_refl).
 have [Typ _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (V.view_types view) (L.lane_store view) _ _ (V.view_nodes view _ _ (B.statement_by_index 290 Logic.eq_refl)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Typ. exact Typ.
Qed.
Lemma instruction_low : low 7 (Store.acc 46815%num (L.lane_store view))=low 7(Store.acc 47213%num (L.lane_store view)).
Proof.
 exact (OpcodeWordProjection.OpcodeWordProjection.extract_node_low choices phase [::] (V.view_types view) (L.lane_store view) 46815%num 47213%num 64 31 7 Logic.eq_refl
 (B.wire_type choices phase previous inputs states view _ _ (or_introl Logic.eq_refl)) (V.view_nodes view _ _ (B.statement_by_index 290 Logic.eq_refl))).
Qed.
End Actual.
Print Assumptions instruction_low.
End DUTFrontendOpcodeWord.
