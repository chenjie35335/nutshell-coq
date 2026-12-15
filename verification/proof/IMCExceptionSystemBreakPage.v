From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require BooleanNodeZero MscratchWriteOwnerSignal MscratchWriteOwnerZero
 CSRNoExceptionWriterBindings DUTBreakCaptureValues CSRExceptionCaptureFields.
From NutProof Require IMCExceptionSystemOwner IMCExceptionFaultOwnerCommit IMCExceptionReferenceWord.
Module IMCExceptionSystemBreakPage.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.
Local Opaque Store.acc TE.vtyp.

Section Flag.
Import IMCExceptionSystemFlags.IMCExceptionSystemFlags.
Context {choices phase previous inputs states} (ex:edge_view choices phase previous inputs states).
Local Notation d := (lane_store ex).
Local Notation te := (view_types ex).
(* A zero immediate kills the breakpoint compare, independently of the
   active unit, function and privilege inputs. *)
Lemma zero_immediate :
 Store.acc 43683%num d=zeros 12 -> Store.acc 43311%num d=[::false].
Proof.
 move=> Address.
 have T83 : TE.vtyp 43683%num te=Fuint 12 := proj1 (view_nodes ex 43683%num
   (@Eprim_unop VarOrder.T (Uextr 11 0) (@Eref VarOrder.T 41540%num)) (statement 14 Logic.eq_refl)).
 have [T99 V99] := node_legacy choices phase [::] te d _ _
   (view_nodes ex 43699%num (@Eprim_binop VarOrder.T (Bcomp Beq)
      (@Eref VarOrder.T 43683%num) (@Econst VarOrder.T (Fuint 1) [::true]))
      (statement 8 Logic.eq_refl)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in V99.
 cbn [LoFirrtl.type_of_fexpr] in T99,V99. rewrite T83 Address in V99. rewrite ?T83 in T99.
 change (TE.vtyp 43699%num te=Fuint 1) in T99.
 change (Store.acc 43699%num d=[::false]) in V99.
 have T98:=proj1 (view_nodes ex 43698%num (@Eprim_binop VarOrder.T (Bcomp Beq)
      (@Eref VarOrder.T 41539%num) (@Econst VarOrder.T (Fuint 1) [::false]))
      (statement 9 Logic.eq_refl)).
 have T96:=proj1 (view_nodes ex 43696%num (@Eprim_binop VarOrder.T (Bcomp Beq)
      (@Eref VarOrder.T 41494%num) (@Econst VarOrder.T (Fuint 1) [::false]))
      (statement 11 Logic.eq_refl)).
 cbn [LoFirrtl.type_of_fexpr] in T98,T96.
 rewrite ?(field_type ex 41539%num 7 Logic.eq_refl) in T98.
 rewrite ?(field_type ex 41494%num 1 Logic.eq_refl) in T96.
 change (TE.vtyp 43698%num te=Fuint 1) in T98.
 change (TE.vtyp 43696%num te=Fuint 1) in T96.
 have N97:=view_nodes ex 43697%num (@Eprim_binop VarOrder.T Band
   (@Eref VarOrder.T 43699%num) (@Eref VarOrder.T 43698%num)) (statement 10 Logic.eq_refl).
 have T97:=proj1 N97. cbn [LoFirrtl.type_of_fexpr] in T97. rewrite T99 T98 in T97.
 change (TE.vtyp 43697%num te=Fuint 1) in T97.
 have V97:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] te d
   43697%num 43699%num 43698%num T99 T98 (or_introl V99) N97.
 have N26:=view_nodes ex 43326%num (@Eprim_binop VarOrder.T Band
   (@Eref VarOrder.T 43697%num) (@Eref VarOrder.T 43696%num)) (statement 12 Logic.eq_refl).
 have T26:=proj1 N26. cbn [LoFirrtl.type_of_fexpr] in T26. rewrite T97 T96 in T26.
 change (TE.vtyp 43326%num te=Fuint 1) in T26.
 have V26:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] te d
   43326%num 43697%num 43696%num T97 T96 (or_introl V97) N26.
 exact (BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] te d
   43311%num 41543%num 43326%num (field_type ex 41543%num 1 Logic.eq_refl) T26 (or_intror V26)
   (view_nodes ex 43311%num (@Eprim_binop VarOrder.T Band
      (@Eref VarOrder.T 41543%num) (@Eref VarOrder.T 43326%num)) (statement 13 Logic.eq_refl))).
Qed.
End Flag.

Lemma valid_bit (b:bool) : is_zero [::b]=false -> [::b]=[::true].
Proof. destruct b;intro E;[reflexivity|discriminate E]. Qed.
Ltac driver := apply CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.pending;
 cbn[CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.statements List.In];tauto.

Section Actual.
Import IMCExceptionSystemOwner.IMCExceptionSystemOwner.
Context {choices phase previous inputs states p0 p1 p2 prev i0 s0 i1 s1 i2 s2}
 (capture:edge_view choices phase previous inputs states)
 (ex:edge_view choices p0 prev i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2).
Local Notation s := (lane_store capture).
Local Notation d := (lane_store ex).
Local Notation v := (lane_store obs).

(* Matching the ordinary reference key fixes all 32 bits, including bits
   1..0 = 11. No compressed breakpoint or HINT has this key. *)
Lemma matched_word :
 is_zero (Store.acc (key EBREAK) v)=false ->
 Store.acc 7678%num d=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 3388%num s) ->
 low 32 (Store.acc 3388%num s)=from_N 32 1048691.
Proof.
 move=> Key Source.
 have [Valid [_ Raw]]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw obs EBREAK Key.
 have Pattern:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern
   (selected EBREAK) obs (selected_member EBREAK) Key.
 change (andB (low 32 (Store.acc 14936%num v)) (ones 32)=from_N 32 1048691) in Pattern.
 have Commit:Store.acc 9772%num v=[::true].
 { rewrite (commit_slot ex wb obs) in Valid |- *. exact (valid_bit _ Valid). }
 have [_ [_ [Word [Event Input]]]]:=committed_instruction ex wb obs Commit.
 have Keep:=andB1 (low 32 (Store.acc 14936%num v)). rewrite size_low in Keep.
 rewrite Keep Raw Input Event Word Source fit_uint_low !(low_low _ (leqnn 32))
      !(low_low _ (Logic.eq_refl true:32<=64)) in Pattern.
 exact Pattern.
Qed.

Lemma incoming_break_clear :
 field_link s d 12 7660%num -> Store.acc 41528%num d=[::false].
Proof.
 move=> Link. unfold field_link in Link.
 rewrite (lane_reference_connection ex 41528%num 7999%num 1 (statement 10 Logic.eq_refl)
            (field_type ex 41528%num 1 Logic.eq_refl))
         (lane_reference_connection ex 7999%num 7660%num 1 (statement 11 Logic.eq_refl)
            (field_type ex 7999%num 1 Logic.eq_refl)) Link
         (CSRExceptionCaptureFields.CSRExceptionCaptureFields.actual_inputs capture 12 Logic.eq_refl).
 reflexivity.
Qed.

Theorem ordinary_gates :
 low 32 (Store.acc 3388%num s)=from_N 32 1048691 ->
 (Store.acc 3348%num s=[::true] -> Store.acc 43683%num d=low 12 (Store.acc 3333%num s)) ->
 field_link s d 12 7660%num ->
 is_zero (Store.acc 43250%num d)=false ->
 is_zero (Store.acc 49964%num s)=true /\ is_zero (Store.acc 48372%num s)=true /\
 is_zero (Store.acc 48497%num s)=true.
Proof.
 move=> Word Operand Field Won.
 have [_ [Kind Imm]]:=DUTBreakCaptureValues.DUTBreakCaptureValues.actual_capture0 capture Word.
 have Address:=Operand Kind. rewrite Imm in Address.
 rewrite (IMCExceptionSystemVector.IMCExceptionSystemVector.guard3 ex)
     /IMCExceptionSystemVector.IMCExceptionSystemVector.high (incoming_break_clear Field) in Won.
 case Gate:(~~is_zero (Store.acc 49964%num s) || ~~is_zero (Store.acc 48372%num s) ||
           ~~is_zero (Store.acc 48497%num s)) in Address.
 - have Zero:Store.acc 43683%num d=zeros 12 := Address.
   rewrite (zero_immediate ex Zero) in Won. discriminate Won.
 - case:(is_zero (Store.acc 49964%num s)) in Gate |- *;
   case:(is_zero (Store.acc 48372%num s)) in Gate |- *;
   case:(is_zero (Store.acc 48497%num s)) in Gate |- *;
   try discriminate Gate; repeat split.
Qed.

Theorem matched_breakpoint :
 is_zero (Store.acc (key EBREAK) v)=false ->
 is_zero (Store.acc 43250%num d)=false ->
 Store.acc 7678%num d=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 3388%num s) ->
 (Store.acc 3348%num s=[::true] -> Store.acc 43683%num d=low 12 (Store.acc 3333%num s)) ->
 field_link s d 12 7660%num -> field_link s d 3 7642%num ->
 is_zero (Store.acc 41517%num d)=true /\ is_zero (Store.acc 43130%num d)=true.
Proof.
 move=> Key Won Word Operand BP PF.
 have [_ [Clear _]]:=ordinary_gates (matched_word Key Word) Operand BP Won.
 have Raw:is_zero (Store.acc 41517%num d)=true.
 { unfold field_link in PF.
   rewrite (lane_reference_connection ex 41517%num 7990%num 1 (statement 8 Logic.eq_refl)
              (field_type ex 41517%num 1 Logic.eq_refl))
           (lane_reference_connection ex 7990%num 7642%num 1 (statement 9 Logic.eq_refl)
              (field_type ex 7990%num 1 Logic.eq_refl)) PF
           (CSRExceptionCaptureFields.CSRExceptionCaptureFields.actual_inputs capture 3 Logic.eq_refl).
   change (is_zero (LoCircuit.LoCircuit.fit (Fuint 1) (LoCircuit.LoCircuit.fit (Fuint 1) (LoCircuit.LoCircuit.fit (Fuint 1)
     (LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc 48372%num s)))))=true).
   rewrite !fit_idempotent. exact (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Clear). }
 split; first exact Raw.
 have Value:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left
   ex 43654%num 41517%num 41543%num ltac:(driver) Raw.
 exact (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_ref_zero
   ex 43130%num 43654%num ltac:(driver) Value).
Qed.
End Actual.
Print Assumptions zero_immediate.
Print Assumptions matched_word.
Print Assumptions ordinary_gates.
Print Assumptions matched_breakpoint.
End IMCExceptionSystemBreakPage.
