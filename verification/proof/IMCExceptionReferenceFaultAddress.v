From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers TypeFlowCertificates LoTypedNodeWidth.
From NutProof Require ReferenceMemoryAddressArithmetic ReferenceMemoryStoreDoubleDataFacts
 ReferenceImmediateMuxSemantics ReferenceRFSharedTypeCertificates.
From NutProof Require IMCExceptionReferenceTValBindings IMCExceptionReferenceOriginRows.

Module IMCExceptionReferenceFaultAddress.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionReferenceTValBindings.IMCExceptionReferenceTValBindings.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionFaultRowsAddress.IMCExceptionFaultRowsAddress.
Import IMCExceptionReferenceOriginRows.IMCExceptionReferenceOriginRows.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Local Notation listed := ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in.

(* Only mux data operands and the two common add operands need certificates. *)
Definition operands : seq VarOrder.T := [::15117%num;15118%num;15121%num;15122%num;20102%num;23896%num;23910%num;23911%num;24270%num;24271%num;24553%num;24554%num;24844%num;24845%num;26849%num;26850%num;27233%num;27234%num;27566%num;27567%num;27856%num;27857%num;28103%num;28104%num;28140%num;28141%num;28414%num;28415%num;28482%num;28483%num;28771%num;28772%num;28839%num;28840%num;30303%num;30304%num;30340%num;30341%num;30552%num;30553%num;30589%num;30590%num;31088%num;31089%num;31156%num;31157%num;31441%num;31442%num;31749%num;31750%num;31817%num;31818%num;32108%num;32109%num;32176%num;32177%num].
Lemma typed : check_type_targets operands (Fuint 64)
 (propagate_node_types nodes (frontier_type_table fields))=true.
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts TE.vtyp Store.acc nodes fields.
Definition effective (s:Store.t) :=
 low 64 (LoFirrtl.addB_ext (low 64 (Store.acc 20102%num s)) (low 64 (Store.acc 23896%num s))).
Definition sum_condition i (s:Store.t) : Prop :=
 match i with
 | ECALL => Store.acc 9626%num s=[::true;true]
 | EBREAK => True
 | LH | LHU | SH => is_zero (extract 0 0 (effective s))=false
 | LW | LWU | SW => is_zero (extract 1 0 (effective s))=false
 | LD | SD => is_zero (extract 2 0 (effective s))=false
 end.
Definition payload i (s:Store.t) : Prop :=
 match i with
 | LH | LW | LHU | LWU | LD => low 64 (Store.acc 15120%num s)=effective s
 | SH | SW | SD => low 64 (Store.acc 15116%num s)=effective s
 | _ => True
 end.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).
Local Notation eqn := (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view).
Local Notation final := (LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s).
Lemma type64 id : id \in operands -> TE.vtyp id te=Fuint 64.
Proof.
 move=>In. apply (checked_type_targets_sound fields nodes operands (Fuint 64) te).
 - apply List.Forall_forall. move=>[k t] M. exact (field_type view k t M).
 - apply (formal_node_equations_give_type_equations choices phase [::] te s).
   exact (ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view nodes tags node_pending).
 - exact typed.
 - exact (listed _ _ _ In).
Qed.

(* Both the alignment check and its false arm recompute the same sum. *)
Lemma sum_at l n t :
 final l (@Eref VarOrder.T 20102%num) ->
 final n (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T l) (@Eref VarOrder.T 23896%num)) ->
 final t (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T n)) ->
 Store.acc t s=effective s.
Proof.
 move=>L N T.
 have Base:=type64 20102%num Logic.eq_refl.
 have TR:=type64 23896%num Logic.eq_refl.
 have TL:=proj1 L. cbn[LoFirrtl.type_of_fexpr] in TL. rewrite Base in TL.
 have R:=eqn (197,35) 23896%num _ Logic.eq_refl Logic.eq_refl.
 have SL:=typed_node_value_width choices phase [::] te s l _ 64 L TL.
 have SR:=typed_node_value_width choices phase [::] te s 23896%num _ 64 R TR.
 have Left:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference
   choices phase [::] te s l 20102%num Base L.
 have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64
   choices phase [::] te s n t l 23896%num N T TL TR SL SR.
 rewrite Sum Left !fit_uint_low /effective.
 have Right:low 64 (Store.acc 23896%num s)=Store.acc 23896%num s by rewrite -SR low_size.
 by rewrite Right.
Qed.
Lemma route dst test a b take :
 final dst (@Emux VarOrder.T (@Eref VarOrder.T test) (@Eref VarOrder.T a) (@Eref VarOrder.T b)) ->
 a \in operands -> b \in operands -> is_zero (Store.acc test s)= ~~take ->
 low 64 (Store.acc dst s)=low 64 (Store.acc (if take then a else b) s).
Proof.
 move=>E A B G.
 have W:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64
   choices phase [::] te s dst test a b take (type64 _ A) (type64 _ B) G E.
 by rewrite W fit_uint_low (low_low _ (leqnn 64)).
Qed.
Lemma alignment_38405 : Store.acc 38405%num s=effective s.
Proof. exact (sum_at 38409%num 38408%num 38405%num (eqn (205,91) 38409%num _ Logic.eq_refl Logic.eq_refl) (eqn (205,92) 38408%num _ Logic.eq_refl Logic.eq_refl) (eqn (205,93) 38405%num _ Logic.eq_refl Logic.eq_refl)). Qed.
Lemma alignment_38596 : Store.acc 38596%num s=effective s.
Proof. exact (sum_at 38600%num 38599%num 38596%num (eqn (204,0) 38600%num _ Logic.eq_refl Logic.eq_refl) (eqn (204,1) 38599%num _ Logic.eq_refl Logic.eq_refl) (eqn (204,2) 38596%num _ Logic.eq_refl Logic.eq_refl)). Qed.
Lemma alignment_38964 : Store.acc 38964%num s=effective s.
Proof. exact (sum_at 38968%num 38967%num 38964%num (eqn (200,89) 38968%num _ Logic.eq_refl Logic.eq_refl) (eqn (200,90) 38967%num _ Logic.eq_refl Logic.eq_refl) (eqn (200,91) 38964%num _ Logic.eq_refl Logic.eq_refl)). Qed.
Lemma alignment_39155 : Store.acc 39155%num s=effective s.
Proof. exact (sum_at 39159%num 39158%num 39155%num (eqn (198,126) 39159%num _ Logic.eq_refl Logic.eq_refl) (eqn (198,127) 39158%num _ Logic.eq_refl Logic.eq_refl) (eqn (199,0) 39155%num _ Logic.eq_refl Logic.eq_refl)). Qed.
Lemma alignment_39346 : Store.acc 39346%num s=effective s.
Proof. exact (sum_at 39350%num 39349%num 39346%num (eqn (190,112) 39350%num _ Logic.eq_refl Logic.eq_refl) (eqn (197,36) 39349%num _ Logic.eq_refl Logic.eq_refl) (eqn (197,37) 39346%num _ Logic.eq_refl Logic.eq_refl)). Qed.
Lemma alignment_36890 : Store.acc 36890%num s=effective s.
Proof. exact (sum_at 36894%num 36893%num 36890%num (eqn (219,34) 36894%num _ Logic.eq_refl Logic.eq_refl) (eqn (219,35) 36893%num _ Logic.eq_refl Logic.eq_refl) (eqn (219,36) 36890%num _ Logic.eq_refl Logic.eq_refl)). Qed.
Lemma alignment_37081 : Store.acc 37081%num s=effective s.
Proof. exact (sum_at 37085%num 37084%num 37081%num (eqn (217,71) 37085%num _ Logic.eq_refl Logic.eq_refl) (eqn (217,72) 37084%num _ Logic.eq_refl Logic.eq_refl) (eqn (217,73) 37081%num _ Logic.eq_refl Logic.eq_refl)). Qed.
Lemma alignment_37272 : Store.acc 37272%num s=effective s.
Proof. exact (sum_at 37276%num 37275%num 37272%num (eqn (215,108) 37276%num _ Logic.eq_refl Logic.eq_refl) (eqn (215,109) 37275%num _ Logic.eq_refl Logic.eq_refl) (eqn (215,110) 37272%num _ Logic.eq_refl Logic.eq_refl)). Qed.
Theorem event_condition_sum i : event_condition i s <-> sum_condition i s.
Proof.
 destruct i; cbn[event_condition address_condition sum_condition]; try exact (iff_refl _).
 - rewrite alignment_38405. exact (iff_refl _).
 - rewrite alignment_38596. exact (iff_refl _).
 - rewrite alignment_38964. exact (iff_refl _).
 - rewrite alignment_39155. exact (iff_refl _).
 - rewrite alignment_39346. exact (iff_refl _).
 - rewrite alignment_36890. exact (iff_refl _).
 - rewrite alignment_37081. exact (iff_refl _).
 - rewrite alignment_37272. exact (iff_refl _).
Qed.

Lemma payload_LH :
 is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc (key LH) s)=false -> flags LH s=true -> payload LH s.
Proof.
 move=>Valid Active Failed. cbn[flags] in Failed. cbn[payload].
 rewrite (route 15120%num 9772%num 15122%num 15121%num true
   (eqn (401,16) 15120%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Valid).
 have Off24204:=other_class_zero view LH row_24204 Active
   ltac:(unfold all_rows; do 37 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 15122%num 24204%num 24271%num 24270%num false
   (eqn (328,118) 15122%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off24204).
 have Off24778:=other_class_zero view LH row_24778 Active
   ltac:(unfold all_rows; do 39 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 24270%num 24778%num 24845%num 24844%num false
   (eqn (323,44) 24270%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off24778).
 have Off27167:=other_class_zero view LH row_27167 Active
   ltac:(unfold all_rows; do 59 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 24844%num 27167%num 27234%num 27233%num false
   (eqn (304,9) 24844%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off27167).
 have Off27790:=other_class_zero view LH row_27790 Active
   ltac:(unfold all_rows; do 61 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 27233%num 27790%num 27857%num 27856%num false
   (eqn (297,92) 27233%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off27790).
 have Off28347:=other_class_zero view LH row_28347 Active
   ltac:(unfold all_rows; do 63 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 27856%num 28347%num 28415%num 28414%num false
   (eqn (292,30) 27856%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off28347).
 have Off28704:=other_class_zero view LH row_28704 Active
   ltac:(unfold all_rows; do 64 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 28414%num 28704%num 28772%num 28771%num false
   (eqn (288,114) 28414%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off28704).
 have Off31021:=other_class_zero view LH row_31021 Active
   ltac:(unfold all_rows; do 86 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 28771%num 31021%num 31089%num 31088%num false
   (eqn (268,122) 28771%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off31021).
 have Off31377:=other_class_zero view LH row_31377 Active
   ltac:(unfold all_rows; do 87 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 31088%num 31377%num 31442%num 31441%num false
   (eqn (265,80) 31088%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off31377).
 have Off31682:=other_class_zero view LH row_31682 Active
   ltac:(unfold all_rows; do 88 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 31441%num 31682%num 31750%num 31749%num false
   (eqn (262,87) 31441%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off31682).
 rewrite (route 31749%num 32041%num 32109%num 32108%num true
   (eqn (259,41) 31749%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Active).
 rewrite (route 32109%num 32143%num 32177%num 32176%num false
   (eqn (258,118) 32109%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Failed).
 rewrite (sum_at 32192%num 32191%num 32176%num (eqn (258,101) 32192%num _ Logic.eq_refl Logic.eq_refl) (eqn (258,102) 32191%num _ Logic.eq_refl Logic.eq_refl) (eqn (258,103) 32176%num _ Logic.eq_refl Logic.eq_refl)).
 by rewrite /effective (low_low _ (leqnn 64)).
Qed.

Lemma payload_LW :
 is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc (key LW) s)=false -> flags LW s=true -> payload LW s.
Proof.
 move=>Valid Active Failed. cbn[flags] in Failed. cbn[payload].
 rewrite (route 15120%num 9772%num 15122%num 15121%num true
   (eqn (401,16) 15120%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Valid).
 have Off24204:=other_class_zero view LW row_24204 Active
   ltac:(unfold all_rows; do 37 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 15122%num 24204%num 24271%num 24270%num false
   (eqn (328,118) 15122%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off24204).
 have Off24778:=other_class_zero view LW row_24778 Active
   ltac:(unfold all_rows; do 39 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 24270%num 24778%num 24845%num 24844%num false
   (eqn (323,44) 24270%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off24778).
 have Off27167:=other_class_zero view LW row_27167 Active
   ltac:(unfold all_rows; do 59 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 24844%num 27167%num 27234%num 27233%num false
   (eqn (304,9) 24844%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off27167).
 have Off27790:=other_class_zero view LW row_27790 Active
   ltac:(unfold all_rows; do 61 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 27233%num 27790%num 27857%num 27856%num false
   (eqn (297,92) 27233%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off27790).
 have Off28347:=other_class_zero view LW row_28347 Active
   ltac:(unfold all_rows; do 63 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 27856%num 28347%num 28415%num 28414%num false
   (eqn (292,30) 27856%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off28347).
 have Off28704:=other_class_zero view LW row_28704 Active
   ltac:(unfold all_rows; do 64 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 28414%num 28704%num 28772%num 28771%num false
   (eqn (288,114) 28414%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off28704).
 have Off31021:=other_class_zero view LW row_31021 Active
   ltac:(unfold all_rows; do 86 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 28771%num 31021%num 31089%num 31088%num false
   (eqn (268,122) 28771%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off31021).
 have Off31377:=other_class_zero view LW row_31377 Active
   ltac:(unfold all_rows; do 87 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 31088%num 31377%num 31442%num 31441%num false
   (eqn (265,80) 31088%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off31377).
 rewrite (route 31441%num 31682%num 31750%num 31749%num true
   (eqn (262,87) 31441%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Active).
 rewrite (route 31750%num 31784%num 31818%num 31817%num false
   (eqn (262,36) 31750%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Failed).
 rewrite (sum_at 31833%num 31832%num 31817%num (eqn (262,19) 31833%num _ Logic.eq_refl Logic.eq_refl) (eqn (262,20) 31832%num _ Logic.eq_refl Logic.eq_refl) (eqn (262,21) 31817%num _ Logic.eq_refl Logic.eq_refl)).
 by rewrite /effective (low_low _ (leqnn 64)).
Qed.

Lemma payload_LHU :
 is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc (key LHU) s)=false -> flags LHU s=true -> payload LHU s.
Proof.
 move=>Valid Active Failed. cbn[flags] in Failed. cbn[payload].
 rewrite (route 15120%num 9772%num 15122%num 15121%num true
   (eqn (401,16) 15120%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Valid).
 have Off24204:=other_class_zero view LHU row_24204 Active
   ltac:(unfold all_rows; do 37 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 15122%num 24204%num 24271%num 24270%num false
   (eqn (328,118) 15122%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off24204).
 have Off24778:=other_class_zero view LHU row_24778 Active
   ltac:(unfold all_rows; do 39 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 24270%num 24778%num 24845%num 24844%num false
   (eqn (323,44) 24270%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off24778).
 have Off27167:=other_class_zero view LHU row_27167 Active
   ltac:(unfold all_rows; do 59 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 24844%num 27167%num 27234%num 27233%num false
   (eqn (304,9) 24844%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off27167).
 have Off27790:=other_class_zero view LHU row_27790 Active
   ltac:(unfold all_rows; do 61 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 27233%num 27790%num 27857%num 27856%num false
   (eqn (297,92) 27233%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off27790).
 have Off28347:=other_class_zero view LHU row_28347 Active
   ltac:(unfold all_rows; do 63 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 27856%num 28347%num 28415%num 28414%num false
   (eqn (292,30) 27856%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off28347).
 have Off28704:=other_class_zero view LHU row_28704 Active
   ltac:(unfold all_rows; do 64 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 28414%num 28704%num 28772%num 28771%num false
   (eqn (288,114) 28414%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off28704).
 rewrite (route 28771%num 31021%num 31089%num 31088%num true
   (eqn (268,122) 28771%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Active).
 rewrite (route 31089%num 31123%num 31157%num 31156%num false
   (eqn (268,71) 31089%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Failed).
 rewrite (sum_at 31172%num 31171%num 31156%num (eqn (268,54) 31172%num _ Logic.eq_refl Logic.eq_refl) (eqn (268,55) 31171%num _ Logic.eq_refl Logic.eq_refl) (eqn (268,56) 31156%num _ Logic.eq_refl Logic.eq_refl)).
 by rewrite /effective (low_low _ (leqnn 64)).
Qed.

Lemma payload_LWU :
 is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc (key LWU) s)=false -> flags LWU s=true -> payload LWU s.
Proof.
 move=>Valid Active Failed. cbn[flags] in Failed. cbn[payload].
 rewrite (route 15120%num 9772%num 15122%num 15121%num true
   (eqn (401,16) 15120%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Valid).
 have Off24204:=other_class_zero view LWU row_24204 Active
   ltac:(unfold all_rows; do 37 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 15122%num 24204%num 24271%num 24270%num false
   (eqn (328,118) 15122%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off24204).
 have Off24778:=other_class_zero view LWU row_24778 Active
   ltac:(unfold all_rows; do 39 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 24270%num 24778%num 24845%num 24844%num false
   (eqn (323,44) 24270%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off24778).
 have Off27167:=other_class_zero view LWU row_27167 Active
   ltac:(unfold all_rows; do 59 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 24844%num 27167%num 27234%num 27233%num false
   (eqn (304,9) 24844%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off27167).
 have Off27790:=other_class_zero view LWU row_27790 Active
   ltac:(unfold all_rows; do 61 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 27233%num 27790%num 27857%num 27856%num false
   (eqn (297,92) 27233%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off27790).
 have Off28347:=other_class_zero view LWU row_28347 Active
   ltac:(unfold all_rows; do 63 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 27856%num 28347%num 28415%num 28414%num false
   (eqn (292,30) 27856%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off28347).
 rewrite (route 28414%num 28704%num 28772%num 28771%num true
   (eqn (288,114) 28414%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Active).
 rewrite (route 28772%num 28806%num 28840%num 28839%num false
   (eqn (288,63) 28772%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Failed).
 rewrite (sum_at 28855%num 28854%num 28839%num (eqn (288,46) 28855%num _ Logic.eq_refl Logic.eq_refl) (eqn (288,47) 28854%num _ Logic.eq_refl Logic.eq_refl) (eqn (288,48) 28839%num _ Logic.eq_refl Logic.eq_refl)).
 by rewrite /effective (low_low _ (leqnn 64)).
Qed.

Lemma payload_LD :
 is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc (key LD) s)=false -> flags LD s=true -> payload LD s.
Proof.
 move=>Valid Active Failed. cbn[flags] in Failed. cbn[payload].
 rewrite (route 15120%num 9772%num 15122%num 15121%num true
   (eqn (401,16) 15120%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Valid).
 have Off24204:=other_class_zero view LD row_24204 Active
   ltac:(unfold all_rows; do 37 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 15122%num 24204%num 24271%num 24270%num false
   (eqn (328,118) 15122%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off24204).
 have Off24778:=other_class_zero view LD row_24778 Active
   ltac:(unfold all_rows; do 39 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 24270%num 24778%num 24845%num 24844%num false
   (eqn (323,44) 24270%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off24778).
 have Off27167:=other_class_zero view LD row_27167 Active
   ltac:(unfold all_rows; do 59 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 24844%num 27167%num 27234%num 27233%num false
   (eqn (304,9) 24844%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off27167).
 have Off27790:=other_class_zero view LD row_27790 Active
   ltac:(unfold all_rows; do 61 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 27233%num 27790%num 27857%num 27856%num false
   (eqn (297,92) 27233%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off27790).
 rewrite (route 27856%num 28347%num 28415%num 28414%num true
   (eqn (292,30) 27856%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Active).
 rewrite (route 28415%num 28449%num 28483%num 28482%num false
   (eqn (291,107) 28415%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Failed).
 rewrite (sum_at 28498%num 28497%num 28482%num (eqn (291,90) 28498%num _ Logic.eq_refl Logic.eq_refl) (eqn (291,91) 28497%num _ Logic.eq_refl Logic.eq_refl) (eqn (291,92) 28482%num _ Logic.eq_refl Logic.eq_refl)).
 by rewrite /effective (low_low _ (leqnn 64)).
Qed.

Lemma payload_SH :
 is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc (key SH) s)=false -> flags SH s=true -> payload SH s.
Proof.
 move=>Valid Active Failed. cbn[flags] in Failed. cbn[payload].
 rewrite (route 15116%num 9772%num 15118%num 15117%num true
   (eqn (401,19) 15116%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Valid).
 have Off23905:=other_class_zero view SH row_23905 Active
   ltac:(unfold all_rows; do 36 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 15118%num 23905%num 23911%num 23910%num false
   (eqn (332,4) 15118%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off23905).
 have Off24549:=other_class_zero view SH row_24549 Active
   ltac:(unfold all_rows; do 38 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 23910%num 24549%num 24554%num 24553%num false
   (eqn (325,119) 23910%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off24549).
 have Off26844:=other_class_zero view SH row_26844 Active
   ltac:(unfold all_rows; do 58 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 24553%num 26844%num 26850%num 26849%num false
   (eqn (307,57) 24553%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off26844).
 have Off27562:=other_class_zero view SH row_27562 Active
   ltac:(unfold all_rows; do 60 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 26849%num 27562%num 27567%num 27566%num false
   (eqn (300,39) 26849%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off27562).
 have Off28098:=other_class_zero view SH row_28098 Active
   ltac:(unfold all_rows; do 62 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 27566%num 28098%num 28104%num 28103%num false
   (eqn (294,125) 27566%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off28098).
 have Off30298:=other_class_zero view SH row_30298 Active
   ltac:(unfold all_rows; do 83 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 28103%num 30298%num 30304%num 30303%num false
   (eqn (276,73) 28103%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off30298).
 rewrite (route 30303%num 30547%num 30553%num 30552%num true
   (eqn (274,9) 30303%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Active).
 rewrite (route 30553%num 30587%num 30590%num 30589%num false
   (eqn (273,117) 30553%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Failed).
 rewrite (sum_at 30605%num 30604%num 30589%num (eqn (273,100) 30605%num _ Logic.eq_refl Logic.eq_refl) (eqn (273,101) 30604%num _ Logic.eq_refl Logic.eq_refl) (eqn (273,102) 30589%num _ Logic.eq_refl Logic.eq_refl)).
 by rewrite /effective (low_low _ (leqnn 64)).
Qed.

Lemma payload_SW :
 is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc (key SW) s)=false -> flags SW s=true -> payload SW s.
Proof.
 move=>Valid Active Failed. cbn[flags] in Failed. cbn[payload].
 rewrite (route 15116%num 9772%num 15118%num 15117%num true
   (eqn (401,19) 15116%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Valid).
 have Off23905:=other_class_zero view SW row_23905 Active
   ltac:(unfold all_rows; do 36 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 15118%num 23905%num 23911%num 23910%num false
   (eqn (332,4) 15118%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off23905).
 have Off24549:=other_class_zero view SW row_24549 Active
   ltac:(unfold all_rows; do 38 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 23910%num 24549%num 24554%num 24553%num false
   (eqn (325,119) 23910%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off24549).
 have Off26844:=other_class_zero view SW row_26844 Active
   ltac:(unfold all_rows; do 58 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 24553%num 26844%num 26850%num 26849%num false
   (eqn (307,57) 24553%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off26844).
 have Off27562:=other_class_zero view SW row_27562 Active
   ltac:(unfold all_rows; do 60 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 26849%num 27562%num 27567%num 27566%num false
   (eqn (300,39) 26849%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off27562).
 have Off28098:=other_class_zero view SW row_28098 Active
   ltac:(unfold all_rows; do 62 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 27566%num 28098%num 28104%num 28103%num false
   (eqn (294,125) 27566%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off28098).
 rewrite (route 28103%num 30298%num 30304%num 30303%num true
   (eqn (276,73) 28103%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Active).
 rewrite (route 30304%num 30338%num 30341%num 30340%num false
   (eqn (276,53) 30304%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Failed).
 rewrite (sum_at 30356%num 30355%num 30340%num (eqn (276,36) 30356%num _ Logic.eq_refl Logic.eq_refl) (eqn (276,37) 30355%num _ Logic.eq_refl Logic.eq_refl) (eqn (276,38) 30340%num _ Logic.eq_refl Logic.eq_refl)).
 by rewrite /effective (low_low _ (leqnn 64)).
Qed.

Lemma payload_SD :
 is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc (key SD) s)=false -> flags SD s=true -> payload SD s.
Proof.
 move=>Valid Active Failed. cbn[flags] in Failed. cbn[payload].
 rewrite (route 15116%num 9772%num 15118%num 15117%num true
   (eqn (401,19) 15116%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Valid).
 have Off23905:=other_class_zero view SD row_23905 Active
   ltac:(unfold all_rows; do 36 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 15118%num 23905%num 23911%num 23910%num false
   (eqn (332,4) 15118%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off23905).
 have Off24549:=other_class_zero view SD row_24549 Active
   ltac:(unfold all_rows; do 38 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 23910%num 24549%num 24554%num 24553%num false
   (eqn (325,119) 23910%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off24549).
 have Off26844:=other_class_zero view SD row_26844 Active
   ltac:(unfold all_rows; do 58 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 24553%num 26844%num 26850%num 26849%num false
   (eqn (307,57) 24553%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off26844).
 have Off27562:=other_class_zero view SD row_27562 Active
   ltac:(unfold all_rows; do 60 right; left; reflexivity) Logic.eq_refl.
 rewrite (route 26849%num 27562%num 27567%num 27566%num false
   (eqn (300,39) 26849%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Off27562).
 rewrite (route 27566%num 28098%num 28104%num 28103%num true
   (eqn (294,125) 27566%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Active).
 rewrite (route 28104%num 28138%num 28141%num 28140%num false
   (eqn (294,105) 28104%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl Logic.eq_refl Failed).
 rewrite (sum_at 28156%num 28155%num 28140%num (eqn (294,88) 28156%num _ Logic.eq_refl Logic.eq_refl) (eqn (294,89) 28155%num _ Logic.eq_refl Logic.eq_refl) (eqn (294,90) 28140%num _ Logic.eq_refl Logic.eq_refl)).
 by rewrite /effective (low_low _ (leqnn 64)).
Qed.

Theorem flag_payload i :
 is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc (key i) s)=false -> flags i s=true -> payload i s.
Proof.
 move=>V A F. destruct i; try exact I.
 - exact (payload_LH V A F).
 - exact (payload_LW V A F).
 - exact (payload_LHU V A F).
 - exact (payload_LWU V A F).
 - exact (payload_LD V A F).
 - exact (payload_SH V A F).
 - exact (payload_SW V A F).
 - exact (payload_SD V A F).
Qed.
Theorem trigger_payload i :
 is_zero (Store.acc 9772%num s)=false -> trigger s i=true -> payload i s.
Proof.
 move=>V /andP [A F].
 exact (flag_payload i V (proj1 (enabled_true view _) A) F).
Qed.
Theorem fault_payload i :
 is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc (key i) s)=false -> event_condition i s -> payload i s.
Proof.
 move=>V A E. case:(call_or_other i)=>[Same|Other].
 - subst i. exact I.
 - exact (flag_payload i V A (proj2 (exact_alignment view i Other) E)).
Qed.
End Actual.
Print Assumptions typed.
Print Assumptions event_condition_sum.
Print Assumptions trigger_payload.
Print Assumptions fault_payload.
End IMCExceptionReferenceFaultAddress.
