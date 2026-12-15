From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceSretPermission ReferenceBranchExceptionBindings ReferenceImmediateMuxSemantics.
From NutProof Require IMCExceptionFaultRows.
Module IMCExceptionSystemEvent.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).

(* The ECALL branch tests mode 3 before the supervisor and user cases. *)
Lemma machine_ecall :
 Store.acc 9626%num s=[::true;true] -> Store.acc 30275%num s=[::true].
Proof.
 move=>Machine.
 have T:=ReferenceSretPermission.ReferenceSretPermission.field_type view 9626%num (Fuint 2) ltac:(left;reflexivity).
 have [TM VM]:=node_legacy choices phase [::] _ _ _ _
   (equation view (178,12) 14667%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change (TE.vtyp 14667%num te=TE.vtyp 9626%num te) in TM. rewrite T in TM.
 change (Store.acc 14667%num s=LoCircuit.LoCircuit.fit (TE.vtyp 9626%num te) (Store.acc 9626%num s)) in VM.
 rewrite T Machine in VM.
 have [_ V]:=node_legacy choices phase [::] _ _ _ _
   (equation view (224,9) 30282%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite TM VM in V.
 have Active:is_zero (Store.acc 30282%num s)=false by rewrite V.
 have [_ E]:=node_legacy choices phase [::] _ _ _ _
   (equation view (276,86) 30275%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux in E. cbn [LoFirrtl.type_of_fexpr] in E.
 have Rest:TE.vtyp 30281%num te=Fuint 1 by apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 58 right;left;reflexivity.
 rewrite Rest !value_ref value_literal Active in E. exact E.
Qed.

Lemma break_leaf :
 is_zero (Store.acc 30289%num s)=false -> Store.acc 30274%num s=[::true].
Proof.
 move=>Active.
 have [_ V]:=node_legacy choices phase [::] _ _ _ _
   (equation view (276,81) 30274%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux in V. cbn [LoFirrtl.type_of_fexpr] in V.
 have Rest:TE.vtyp 30288%num te=Fuint 1 by apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 55 right;left;reflexivity.
 rewrite Rest !value_ref value_literal Active in V. exact V.
Qed.

Lemma event_enable :
 is_zero (Store.acc 9772%num s)=false -> Store.acc 22228%num s=[::true] ->
 Store.acc 14810%num s=[::true].
Proof.
 move=>Valid Leaf.
 have [_ VC]:=node_legacy choices phase [::] _ _ _ _
   (equation view (344,108) 22227%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 have [_ VV]:=node_legacy choices phase [::] _ _ _ _
   (equation view (344,109) 22226%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 have [_ VE]:=node_legacy choices phase [::] _ _ _ _
   (equation view (344,110) 14810%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 have TC:TE.vtyp 22228%num te=Fuint 1 by apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 128 right;left;reflexivity.
 have TV:TE.vtyp 22227%num te=Fuint 1 by apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 129 right;left;reflexivity.
 have TE:TE.vtyp 22226%num te=Fuint 1 by apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 130 right;left;reflexivity.
 rewrite value_mux in VC. rewrite value_mux in VV.
 cbn [LoFirrtl.type_of_fexpr] in VC,VV,VE.
 rewrite TC !value_ref value_literal Leaf in VC.
 rewrite TV !value_ref value_literal Valid VC in VV.
 rewrite TE value_ref VV in VE.
 case:(is_zero (Store.acc 22229%num s)) in VE;exact VE.
Qed.

Definition system_instruction (call:bool) := if call then ECALL else EBREAK.
Lemma common_prefix call :
 is_zero (Store.acc (key (system_instruction call)) s)=false ->
 Store.acc 28769%num s=[::true] -> Store.acc 22228%num s=[::true].
Proof.
 move=>Active Leaf.
 have Z15276:=other_class_zero view (system_instruction call) row_15276 Active ltac:(unfold all_rows;do 10 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (344,107) 22228%num 15276%num 22231%num 22230%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 127 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 123 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z15276).
 have Z16207:=other_class_zero view (system_instruction call) row_16207 Active ltac:(unfold all_rows;do 11 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (344,102) 22230%num 16207%num 22237%num 22236%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 122 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 118 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z16207).
 have Z17133:=other_class_zero view (system_instruction call) row_17133 Active ltac:(unfold all_rows;do 12 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (344,97) 22236%num 17133%num 22243%num 22242%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 117 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 114 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z17133).
 have Z18066:=other_class_zero view (system_instruction call) row_18066 Active ltac:(unfold all_rows;do 13 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (344,93) 22242%num 18066%num 22248%num 22247%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 113 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 109 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z18066).
 have Z18992:=other_class_zero view (system_instruction call) row_18992 Active ltac:(unfold all_rows;do 14 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (344,88) 22247%num 18992%num 22254%num 22253%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 108 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 104 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z18992).
 have Z19917:=other_class_zero view (system_instruction call) row_19917 Active ltac:(unfold all_rows;do 15 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (344,83) 22253%num 19917%num 22260%num 22259%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 103 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 100 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z19917).
 have Z20870:=other_class_zero view (system_instruction call) row_20870 Active ltac:(unfold all_rows;do 18 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (344,79) 22259%num 20870%num 22265%num 22264%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 99 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 98 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z20870).
 have Z21070:=other_class_zero view (system_instruction call) row_21070 Active ltac:(unfold all_rows;do 19 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (344,77) 22264%num 21070%num 22267%num 22266%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 97 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 96 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z21070).
 have Z23905:=other_class_zero view (system_instruction call) row_23905 Active ltac:(unfold all_rows;do 36 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (332,5) 22266%num 23905%num 23909%num 23908%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 95 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 93 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z23905).
 have Z24204:=other_class_zero view (system_instruction call) row_24204 Active ltac:(unfold all_rows;do 37 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (328,119) 23908%num 24204%num 24269%num 24268%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 92 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 90 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z24204).
 have Z24549:=other_class_zero view (system_instruction call) row_24549 Active ltac:(unfold all_rows;do 38 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (325,120) 24268%num 24549%num 24552%num 24551%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 89 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 87 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z24549).
 have Z24778:=other_class_zero view (system_instruction call) row_24778 Active ltac:(unfold all_rows;do 39 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (323,45) 24551%num 24778%num 24843%num 24842%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 86 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 84 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z24778).
 have Z26844:=other_class_zero view (system_instruction call) row_26844 Active ltac:(unfold all_rows;do 58 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (307,58) 24842%num 26844%num 26848%num 26847%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 83 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 81 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z26844).
 have Z27167:=other_class_zero view (system_instruction call) row_27167 Active ltac:(unfold all_rows;do 59 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (304,10) 26847%num 27167%num 27232%num 27231%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 80 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 78 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z27167).
 have Z27562:=other_class_zero view (system_instruction call) row_27562 Active ltac:(unfold all_rows;do 60 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (300,40) 27231%num 27562%num 27565%num 27564%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 77 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 75 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z27562).
 have Z27790:=other_class_zero view (system_instruction call) row_27790 Active ltac:(unfold all_rows;do 61 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (297,93) 27564%num 27790%num 27855%num 27854%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 74 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 72 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z27790).
 have Z28098:=other_class_zero view (system_instruction call) row_28098 Active ltac:(unfold all_rows;do 62 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (294,126) 27854%num 28098%num 28102%num 28101%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 71 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 68 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z28098).
 have Z28347:=other_class_zero view (system_instruction call) row_28347 Active ltac:(unfold all_rows;do 63 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (292,31) 28101%num 28347%num 28413%num 28412%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 67 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 64 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z28347).
 have Z28704:=other_class_zero view (system_instruction call) row_28704 Active ltac:(unfold all_rows;do 64 right;left;reflexivity) ltac:(destruct call;reflexivity).
 rewrite (inactive_mux view (288,115) 28412%num 28704%num 28770%num 28769%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 63 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 60 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Z28704).
 by rewrite Leaf.
Qed.

Theorem ecall_raises :
 is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc (key ECALL) s)=false ->
 Store.acc 9626%num s=[::true;true] -> Store.acc 14810%num s=[::true].
Proof.
 move=>Valid Active Machine. apply (event_enable Valid). apply (common_prefix true Active).
 rewrite (active_mux view (276,89) 28769%num 30276%num 30275%num 30274%num 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 59 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 56 right;left;reflexivity) Active) (machine_ecall Machine). reflexivity.
Qed.
Theorem ebreak_raises :
 is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc (key EBREAK) s)=false -> Store.acc 14810%num s=[::true].
Proof.
 move=>Valid Active. apply (event_enable Valid). apply (common_prefix false Active).
 have Off:=other_class_zero view EBREAK row_30276 Active ltac:(unfold all_rows;do 81 right;left;reflexivity) Logic.eq_refl.
 rewrite (inactive_mux view (276,89) 28769%num 30276%num 30275%num 30274%num 1 1
      Logic.eq_refl Logic.eq_refl ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 59 right;left;reflexivity)
      ltac:(apply ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;unfold ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields;do 56 right;left;reflexivity) Logic.eq_refl Logic.eq_refl Off) (break_leaf Active). reflexivity.
Qed.
End Actual.
Print Assumptions ecall_raises.
Print Assumptions ebreak_raises.
End IMCExceptionSystemEvent.
