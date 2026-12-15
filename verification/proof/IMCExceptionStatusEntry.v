From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require MstatusUpdateTypes ReferenceImmediateMuxSemantics.
Module IMCExceptionStatusEntry.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.
Definition reset_word := from_nat 64 6144.

Lemma unary_ref op id store te :
 LoCircuit.LoCircuit.value (@Eprim_unop VarOrder.T op (@Eref VarOrder.T id)) store te =
 LoFirrtl.eunop_op op (TE.vtyp id te) (Store.acc id store).
Proof. reflexivity. Qed.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).

Theorem dut_entry :
 Store.acc 41901%num s=reset_word -> Store.acc 41960%num s=[::true;true] ->
 is_zero (Store.acc 42784%num s)=true ->
 Store.acc 42679%num s=reset_word.
Proof.
 move=>V41901 V41960 Nondelegated.
 have T41901:=MstatusUpdateTypes.MstatusUpdateTypes.frontier_type view 41901%num (Fuint 64) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.frontier;do 2 right;left;reflexivity).
 have T41960:=MstatusUpdateTypes.MstatusUpdateTypes.frontier_type view 41960%num (Fuint 2) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.frontier;do 3 right;left;reflexivity).
 have [T42814 V42814]:TE.vtyp 42814%num te=Fuint 64 /\ Store.acc 42814%num s=[::false;false;false;false;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,104) 42814%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T41901 in T,V.
   rewrite V41901 in V.
   split;first exact T. exact V. }
 have [T42777 V42777]:TE.vtyp 42777%num te=Fuint 1 /\ Store.acc 42777%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,105) 42777%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42776 V42776]:TE.vtyp 42776%num te=Fuint 1 /\ Store.acc 42776%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,38) 42776%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42777 in T,V.
   rewrite V42777 in V.
   split;first exact T. exact V. }
 have [T42774 V42774]:TE.vtyp 42774%num te=Fuint 1 /\ Store.acc 42774%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,39) 42774%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42776 in T,V.
   rewrite V42776 in V.
   split;first exact T. exact V. }
 have [T42798 V42798]:TE.vtyp 42798%num te=Fuint 1 /\ Store.acc 42798%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,106) 42798%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42797 V42797]:TE.vtyp 42797%num te=Fuint 1 /\ Store.acc 42797%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,19) 42797%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42798 in T,V.
   rewrite V42798 in V.
   split;first exact T. exact V. }
 have [T42780 V42780]:TE.vtyp 42780%num te=Fuint 1 /\ Store.acc 42780%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,20) 42780%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42797 in T,V.
   rewrite V42797 Nondelegated in V.
   split;first exact T. exact V. }
 have [T42778 V42778]:TE.vtyp 42778%num te=Fuint 1 /\ Store.acc 42778%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,36) 42778%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42780 in T,V.
   rewrite V42780 in V.
   split;first exact T. exact V. }
 have [T42782 V42782]:TE.vtyp 42782%num te=Fuint 1 /\ Store.acc 42782%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,107) 42782%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42781 V42781]:TE.vtyp 42781%num te=Fuint 1 /\ Store.acc 42781%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,34) 42781%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42782 in T,V.
   rewrite V42782 in V.
   split;first exact T. exact V. }
 have [T42779 V42779]:TE.vtyp 42779%num te=Fuint 1 /\ Store.acc 42779%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,35) 42779%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42781 in T,V.
   rewrite V42781 in V.
   split;first exact T. exact V. }
 have [T42775 V42775]:TE.vtyp 42775%num te=Fuint 2 /\ Store.acc 42775%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,37) 42775%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42779 ?T42778 in T,V.
   rewrite V42779 V42778 in V.
   split;first exact T. exact V. }
 have [T42764 V42764]:TE.vtyp 42764%num te=Fuint 3 /\ Store.acc 42764%num s=[::false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,40) 42764%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42775 ?T42774 in T,V.
   rewrite V42775 V42774 in V.
   split;first exact T. exact V. }
 have [T42786 V42786]:TE.vtyp 42786%num te=Fuint 1 /\ Store.acc 42786%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,108) 42786%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42785 V42785]:TE.vtyp 42785%num te=Fuint 1 /\ Store.acc 42785%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,31) 42785%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42786 in T,V.
   rewrite V42786 in V.
   split;first exact T. exact V. }
 have [T42768 V42768]:TE.vtyp 42768%num te=Fuint 1 /\ Store.acc 42768%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,32) 42768%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42785 in T,V.
   rewrite V42785 Nondelegated in V.
   split;first exact T. exact V. }
 have [T42766 V42766]:TE.vtyp 42766%num te=Fuint 1 /\ Store.acc 42766%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,45) 42766%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42768 in T,V.
   rewrite V42768 in V.
   split;first exact T. exact V. }
 have [T42772 V42772]:TE.vtyp 42772%num te=Fuint 1 /\ Store.acc 42772%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,109) 42772%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42771 V42771]:TE.vtyp 42771%num te=Fuint 1 /\ Store.acc 42771%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,42) 42771%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42772 in T,V.
   rewrite V42772 in V.
   split;first exact T. exact V. }
 have [T42769 V42769]:TE.vtyp 42769%num te=Fuint 1 /\ Store.acc 42769%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,43) 42769%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42771 in T,V.
   rewrite V42771 in V.
   split;first exact T. exact V. }
 have [T42815 V42815]:TE.vtyp 42815%num te=Fuint 64 /\ Store.acc 42815%num s=[::false;false;false;false;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,79) 42815%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T41901 in T,V.
   rewrite V41901 in V.
   split;first exact T. exact V. }
 have [T42803 V42803]:TE.vtyp 42803%num te=Fuint 1 /\ Store.acc 42803%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,81) 42803%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42815 in T,V.
   rewrite V42815 in V.
   split;first exact T. exact V. }
 have [T42802 V42802]:TE.vtyp 42802%num te=Fuint 1 /\ Store.acc 42802%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,15) 42802%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42803 in T,V.
   rewrite V42803 in V.
   split;first exact T. exact V. }
 have [T42800 V42800]:TE.vtyp 42800%num te=Fuint 1 /\ Store.acc 42800%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,16) 42800%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42802 in T,V.
   rewrite V42802 in V.
   split;first exact T. exact V. }
 have [T42801 V42801]:TE.vtyp 42801%num te=Fuint 1 /\ Store.acc 42801%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,110) 42801%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42799 V42799]:TE.vtyp 42799%num te=Fuint 1 /\ Store.acc 42799%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,17) 42799%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42801 in T,V.
   rewrite V42801 in V.
   split;first exact T. exact V. }
 have [T42773 V42773]:TE.vtyp 42773%num te=Fuint 1 /\ Store.acc 42773%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,18) 42773%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42800 ?T42799 in T,V.
   rewrite V42800 V42799 Nondelegated in V.
   split;first exact T. exact V. }
 have [T42770 V42770]:TE.vtyp 42770%num te=Fuint 1 /\ Store.acc 42770%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,41) 42770%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42773 in T,V.
   rewrite V42773 in V.
   split;first exact T. exact V. }
 have [T42767 V42767]:TE.vtyp 42767%num te=Fuint 2 /\ Store.acc 42767%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,44) 42767%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42770 ?T42769 in T,V.
   rewrite V42770 V42769 in V.
   split;first exact T. exact V. }
 have [T42765 V42765]:TE.vtyp 42765%num te=Fuint 3 /\ Store.acc 42765%num s=[::false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,46) 42765%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42767 ?T42766 in T,V.
   rewrite V42767 V42766 in V.
   split;first exact T. exact V. }
 have [T42743 V42743]:TE.vtyp 42743%num te=Fuint 6 /\ Store.acc 42743%num s=[::false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,47) 42743%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42765 ?T42764 in T,V.
   rewrite V42765 V42764 in V.
   split;first exact T. exact V. }
 have [T42759 V42759]:TE.vtyp 42759%num te=Fuint 1 /\ Store.acc 42759%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,111) 42759%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42758 V42758]:TE.vtyp 42758%num te=Fuint 1 /\ Store.acc 42758%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,51) 42758%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42759 in T,V.
   rewrite V42759 in V.
   split;first exact T. exact V. }
 have [T42756 V42756]:TE.vtyp 42756%num te=Fuint 1 /\ Store.acc 42756%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,52) 42756%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42758 in T,V.
   rewrite V42758 in V.
   split;first exact T. exact V. }
 have [T42791 V42791]:TE.vtyp 42791%num te=Fuint 1 /\ Store.acc 42791%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,112) 42791%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42788 V42788]:TE.vtyp 42788%num te=Fuint 1 /\ Store.acc 42788%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,27) 42788%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42791 in T,V.
   rewrite V42791 in V.
   split;first exact T. exact V. }
 have [T42790 V42790]:TE.vtyp 42790%num te=Fuint 1 /\ Store.acc 42790%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,83) 42790%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42815 in T,V.
   rewrite V42815 in V.
   split;first exact T. exact V. }
 have [T42789 V42789]:TE.vtyp 42789%num te=Fuint 1 /\ Store.acc 42789%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,28) 42789%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42790 in T,V.
   rewrite V42790 in V.
   split;first exact T. exact V. }
 have [T42787 V42787]:TE.vtyp 42787%num te=Fuint 1 /\ Store.acc 42787%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,29) 42787%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42789 in T,V.
   rewrite V42789 in V.
   split;first exact T. exact V. }
 have [T42762 V42762]:TE.vtyp 42762%num te=Fuint 1 /\ Store.acc 42762%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,30) 42762%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42788 ?T42787 in T,V.
   rewrite V42788 V42787 Nondelegated in V.
   split;first exact T. exact V. }
 have [T42760 V42760]:TE.vtyp 42760%num te=Fuint 1 /\ Store.acc 42760%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,49) 42760%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42762 in T,V.
   rewrite V42762 in V.
   split;first exact T. exact V. }
 have [T42805 V42805]:TE.vtyp 42805%num te=Fuint 1 /\ Store.acc 42805%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,113) 42805%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42804 V42804]:TE.vtyp 42804%num te=Fuint 1 /\ Store.acc 42804%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,13) 42804%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42805 in T,V.
   rewrite V42805 in V.
   split;first exact T. exact V. }
 have [T42763 V42763]:TE.vtyp 42763%num te=Fuint 2 /\ Store.acc 42763%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,14) 42763%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T41960 ?T42804 in T,V.
   rewrite V41960 V42804 Nondelegated in V.
   split;first exact T. exact V. }
 have [T42761 V42761]:TE.vtyp 42761%num te=Fuint 1 /\ Store.acc 42761%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,48) 42761%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42763 in T,V.
   rewrite V42763 in V.
   split;first exact T. exact V. }
 have [T42757 V42757]:TE.vtyp 42757%num te=Fuint 2 /\ Store.acc 42757%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,50) 42757%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42761 ?T42760 in T,V.
   rewrite V42761 V42760 in V.
   split;first exact T. exact V. }
 have [T42745 V42745]:TE.vtyp 42745%num te=Fuint 3 /\ Store.acc 42745%num s=[::false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,53) 42745%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42757 ?T42756 in T,V.
   rewrite V42757 V42756 in V.
   split;first exact T. exact V. }
 have [T42750 V42750]:TE.vtyp 42750%num te=Fuint 2 /\ Store.acc 42750%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,114) 42750%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42749 V42749]:TE.vtyp 42749%num te=Fuint 2 /\ Store.acc 42749%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,58) 42749%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42750 in T,V.
   rewrite V42750 in V.
   split;first exact T. exact V. }
 have [T42747 V42747]:TE.vtyp 42747%num te=Fuint 2 /\ Store.acc 42747%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,59) 42747%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42749 in T,V.
   rewrite V42749 in V.
   split;first exact T. exact V. }
 have [T42793 V42793]:TE.vtyp 42793%num te=Fuint 2 /\ Store.acc 42793%num s=[::true;true].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,115) 42793%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42792 V42792]:TE.vtyp 42792%num te=Fuint 2 /\ Store.acc 42792%num s=[::true;true].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,25) 42792%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42793 in T,V.
   rewrite V42793 in V.
   split;first exact T. exact V. }
 have [T42753 V42753]:TE.vtyp 42753%num te=Fuint 2 /\ Store.acc 42753%num s=[::true;true].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,26) 42753%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42792 ?T41960 in T,V.
   rewrite V42792 V41960 Nondelegated in V.
   split;first exact T. exact V. }
 have [T42751 V42751]:TE.vtyp 42751%num te=Fuint 2 /\ Store.acc 42751%num s=[::true;true].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,56) 42751%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42753 in T,V.
   rewrite V42753 in V.
   split;first exact T. exact V. }
 have [T42755 V42755]:TE.vtyp 42755%num te=Fuint 2 /\ Store.acc 42755%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,116) 42755%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42754 V42754]:TE.vtyp 42754%num te=Fuint 2 /\ Store.acc 42754%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,54) 42754%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42755 in T,V.
   rewrite V42755 in V.
   split;first exact T. exact V. }
 have [T42752 V42752]:TE.vtyp 42752%num te=Fuint 2 /\ Store.acc 42752%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,55) 42752%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42754 in T,V.
   rewrite V42754 in V.
   split;first exact T. exact V. }
 have [T42748 V42748]:TE.vtyp 42748%num te=Fuint 4 /\ Store.acc 42748%num s=[::true;true;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,57) 42748%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42752 ?T42751 in T,V.
   rewrite V42752 V42751 in V.
   split;first exact T. exact V. }
 have [T42746 V42746]:TE.vtyp 42746%num te=Fuint 6 /\ Store.acc 42746%num s=[::false;false;true;true;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,60) 42746%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42748 ?T42747 in T,V.
   rewrite V42748 V42747 in V.
   split;first exact T. exact V. }
 have [T42744 V42744]:TE.vtyp 42744%num te=Fuint 9 /\ Store.acc 42744%num s=[::false;false;false;false;false;true;true;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,61) 42744%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42746 ?T42745 in T,V.
   rewrite V42746 V42745 in V.
   split;first exact T. exact V. }
 have [T42695 V42695]:TE.vtyp 42695%num te=Fuint 15 /\ Store.acc 42695%num s=[::false;false;false;false;false;false;false;false;false;false;false;true;true;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,62) 42695%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42744 ?T42743 in T,V.
   rewrite V42744 V42743 in V.
   split;first exact T. exact V. }
 have [T42736 V42736]:TE.vtyp 42736%num te=Fuint 2 /\ Store.acc 42736%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,117) 42736%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42735 V42735]:TE.vtyp 42735%num te=Fuint 2 /\ Store.acc 42735%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,68) 42735%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42736 in T,V.
   rewrite V42736 in V.
   split;first exact T. exact V. }
 have [T42733 V42733]:TE.vtyp 42733%num te=Fuint 2 /\ Store.acc 42733%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,69) 42733%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42735 in T,V.
   rewrite V42735 in V.
   split;first exact T. exact V. }
 have [T42740 V42740]:TE.vtyp 42740%num te=Fuint 1 /\ Store.acc 42740%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,118) 42740%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42739 V42739]:TE.vtyp 42739%num te=Fuint 1 /\ Store.acc 42739%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,65) 42739%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42740 in T,V.
   rewrite V42740 in V.
   split;first exact T. exact V. }
 have [T42737 V42737]:TE.vtyp 42737%num te=Fuint 1 /\ Store.acc 42737%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,66) 42737%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42739 in T,V.
   rewrite V42739 in V.
   split;first exact T. exact V. }
 have [T42742 V42742]:TE.vtyp 42742%num te=Fuint 1 /\ Store.acc 42742%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,119) 42742%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42741 V42741]:TE.vtyp 42741%num te=Fuint 1 /\ Store.acc 42741%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,63) 42741%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42742 in T,V.
   rewrite V42742 in V.
   split;first exact T. exact V. }
 have [T42738 V42738]:TE.vtyp 42738%num te=Fuint 1 /\ Store.acc 42738%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,64) 42738%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42741 in T,V.
   rewrite V42741 in V.
   split;first exact T. exact V. }
 have [T42734 V42734]:TE.vtyp 42734%num te=Fuint 2 /\ Store.acc 42734%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,67) 42734%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42738 ?T42737 in T,V.
   rewrite V42738 V42737 in V.
   split;first exact T. exact V. }
 have [T42721 V42721]:TE.vtyp 42721%num te=Fuint 4 /\ Store.acc 42721%num s=[::false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,70) 42721%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42734 ?T42733 in T,V.
   rewrite V42734 V42733 in V.
   split;first exact T. exact V. }
 have [T42726 V42726]:TE.vtyp 42726%num te=Fuint 1 /\ Store.acc 42726%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,120) 42726%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42725 V42725]:TE.vtyp 42725%num te=Fuint 1 /\ Store.acc 42725%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,76) 42725%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42726 in T,V.
   rewrite V42726 in V.
   split;first exact T. exact V. }
 have [T42723 V42723]:TE.vtyp 42723%num te=Fuint 1 /\ Store.acc 42723%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,77) 42723%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42725 in T,V.
   rewrite V42725 in V.
   split;first exact T. exact V. }
 have [T42730 V42730]:TE.vtyp 42730%num te=Fuint 1 /\ Store.acc 42730%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,121) 42730%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42729 V42729]:TE.vtyp 42729%num te=Fuint 1 /\ Store.acc 42729%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,73) 42729%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42730 in T,V.
   rewrite V42730 in V.
   split;first exact T. exact V. }
 have [T42727 V42727]:TE.vtyp 42727%num te=Fuint 1 /\ Store.acc 42727%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,74) 42727%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42729 in T,V.
   rewrite V42729 in V.
   split;first exact T. exact V. }
 have [T42732 V42732]:TE.vtyp 42732%num te=Fuint 1 /\ Store.acc 42732%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,122) 42732%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42731 V42731]:TE.vtyp 42731%num te=Fuint 1 /\ Store.acc 42731%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,71) 42731%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42732 in T,V.
   rewrite V42732 in V.
   split;first exact T. exact V. }
 have [T42728 V42728]:TE.vtyp 42728%num te=Fuint 1 /\ Store.acc 42728%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,72) 42728%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42731 in T,V.
   rewrite V42731 in V.
   split;first exact T. exact V. }
 have [T42724 V42724]:TE.vtyp 42724%num te=Fuint 2 /\ Store.acc 42724%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,75) 42724%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42728 ?T42727 in T,V.
   rewrite V42728 V42727 in V.
   split;first exact T. exact V. }
 have [T42722 V42722]:TE.vtyp 42722%num te=Fuint 3 /\ Store.acc 42722%num s=[::false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,78) 42722%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42724 ?T42723 in T,V.
   rewrite V42724 V42723 in V.
   split;first exact T. exact V. }
 have [T42697 V42697]:TE.vtyp 42697%num te=Fuint 7 /\ Store.acc 42697%num s=[::false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,79) 42697%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42722 ?T42721 in T,V.
   rewrite V42722 V42721 in V.
   split;first exact T. exact V. }
 have [T42714 V42714]:TE.vtyp 42714%num te=Fuint 1 /\ Store.acc 42714%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,123) 42714%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42713 V42713]:TE.vtyp 42713%num te=Fuint 1 /\ Store.acc 42713%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,85) 42713%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42714 in T,V.
   rewrite V42714 in V.
   split;first exact T. exact V. }
 have [T42711 V42711]:TE.vtyp 42711%num te=Fuint 1 /\ Store.acc 42711%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,86) 42711%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42713 in T,V.
   rewrite V42713 in V.
   split;first exact T. exact V. }
 have [T42718 V42718]:TE.vtyp 42718%num te=Fuint 9 /\ Store.acc 42718%num s=[::false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,124) 42718%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42717 V42717]:TE.vtyp 42717%num te=Fuint 9 /\ Store.acc 42717%num s=[::false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,82) 42717%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42718 in T,V.
   rewrite V42718 in V.
   split;first exact T. exact V. }
 have [T42715 V42715]:TE.vtyp 42715%num te=Fuint 9 /\ Store.acc 42715%num s=[::false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,83) 42715%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42717 in T,V.
   rewrite V42717 in V.
   split;first exact T. exact V. }
 have [T42720 V42720]:TE.vtyp 42720%num te=Fuint 2 /\ Store.acc 42720%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,125) 42720%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42719 V42719]:TE.vtyp 42719%num te=Fuint 2 /\ Store.acc 42719%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,80) 42719%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42720 in T,V.
   rewrite V42720 in V.
   split;first exact T. exact V. }
 have [T42716 V42716]:TE.vtyp 42716%num te=Fuint 2 /\ Store.acc 42716%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,81) 42716%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42719 in T,V.
   rewrite V42719 in V.
   split;first exact T. exact V. }
 have [T42712 V42712]:TE.vtyp 42712%num te=Fuint 11 /\ Store.acc 42712%num s=[::false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,84) 42712%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42716 ?T42715 in T,V.
   rewrite V42716 V42715 in V.
   split;first exact T. exact V. }
 have [T42699 V42699]:TE.vtyp 42699%num te=Fuint 12 /\ Store.acc 42699%num s=[::false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,87) 42699%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42712 ?T42711 in T,V.
   rewrite V42712 V42711 in V.
   split;first exact T. exact V. }
 have [T42704 V42704]:TE.vtyp 42704%num te=Fuint 2 /\ Store.acc 42704%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,126) 42704%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42703 V42703]:TE.vtyp 42703%num te=Fuint 2 /\ Store.acc 42703%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,93) 42703%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42704 in T,V.
   rewrite V42704 in V.
   split;first exact T. exact V. }
 have [T42701 V42701]:TE.vtyp 42701%num te=Fuint 2 /\ Store.acc 42701%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,94) 42701%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42703 in T,V.
   rewrite V42703 in V.
   split;first exact T. exact V. }
 have [T42708 V42708]:TE.vtyp 42708%num te=Fuint 27 /\ Store.acc 42708%num s=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (161,127) 42708%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42707 V42707]:TE.vtyp 42707%num te=Fuint 27 /\ Store.acc 42707%num s=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,90) 42707%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42708 in T,V.
   rewrite V42708 in V.
   split;first exact T. exact V. }
 have [T42705 V42705]:TE.vtyp 42705%num te=Fuint 27 /\ Store.acc 42705%num s=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,91) 42705%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42707 in T,V.
   rewrite V42707 in V.
   split;first exact T. exact V. }
 have [T42710 V42710]:TE.vtyp 42710%num te=Fuint 1 /\ Store.acc 42710%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,0) 42710%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42814 in T,V.
   rewrite V42814 in V.
   split;first exact T. exact V. }
 have [T42709 V42709]:TE.vtyp 42709%num te=Fuint 1 /\ Store.acc 42709%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,88) 42709%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42710 in T,V.
   rewrite V42710 in V.
   split;first exact T. exact V. }
 have [T42706 V42706]:TE.vtyp 42706%num te=Fuint 1 /\ Store.acc 42706%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,89) 42706%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42709 in T,V.
   rewrite V42709 in V.
   split;first exact T. exact V. }
 have [T42702 V42702]:TE.vtyp 42702%num te=Fuint 28 /\ Store.acc 42702%num s=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,92) 42702%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42706 ?T42705 in T,V.
   rewrite V42706 V42705 in V.
   split;first exact T. exact V. }
 have [T42700 V42700]:TE.vtyp 42700%num te=Fuint 30 /\ Store.acc 42700%num s=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,95) 42700%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42702 ?T42701 in T,V.
   rewrite V42702 V42701 in V.
   split;first exact T. exact V. }
 have [T42698 V42698]:TE.vtyp 42698%num te=Fuint 42 /\ Store.acc 42698%num s=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,96) 42698%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42700 ?T42699 in T,V.
   rewrite V42700 V42699 in V.
   split;first exact T. exact V. }
 have [T42696 V42696]:TE.vtyp 42696%num te=Fuint 49 /\ Store.acc 42696%num s=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,97) 42696%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42698 ?T42697 in T,V.
   rewrite V42698 V42697 in V.
   split;first exact T. exact V. }
 have [T42679 V42679]:TE.vtyp 42679%num te=Fuint 64 /\ Store.acc 42679%num s=[::false;false;false;false;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (162,98) 42679%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T42696 ?T42695 in T,V.
   rewrite V42696 V42695 in V.
   split;first exact T. exact V. }
 exact V42679.
Qed.

Theorem reference_entry :
 Store.acc 9688%num s=reset_word -> Store.acc 9626%num s=[::true;true] ->
 is_zero (Store.acc 14872%num s)=true ->
 Store.acc 14814%num s=reset_word.
Proof.
 move=>V9688 V9626 Nondelegated.
 have T9688:=MstatusUpdateTypes.MstatusUpdateTypes.frontier_type view 9688%num (Fuint 64) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.frontier;do 1 right;left;reflexivity).
 have T9626:=MstatusUpdateTypes.MstatusUpdateTypes.frontier_type view 9626%num (Fuint 2) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.frontier;do 0 right;left;reflexivity).
 have [T14665 V14665]:TE.vtyp 14665%num te=Fuint 64 /\ Store.acc 14665%num s=[::false;false;false;false;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (178,101) 14665%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T9688 in T,V.
   rewrite V9688 in V.
   split;first exact T. exact V. }
 have [T15237 V15237]:TE.vtyp 15237%num te=Fuint 64 /\ Store.acc 15237%num s=[::false;false;false;false;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (399,122) 15237%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14665 in T,V.
   rewrite V14665 in V.
   split;first exact T. exact V. }
 have [T15228 V15228]:TE.vtyp 15228%num te=Fuint 1 /\ Store.acc 15228%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (399,123) 15228%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15227 V15227]:TE.vtyp 15227%num te=Fuint 1 /\ Store.acc 15227%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,31) 15227%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15228 in T,V.
   rewrite V15228 in V.
   split;first exact T. exact V. }
 have [T14867 V14867]:TE.vtyp 14867%num te=Fuint 1 /\ Store.acc 14867%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,32) 14867%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15227 in T,V.
   rewrite V15227 in V.
   split;first exact T. exact V. }
 have [T15233 V15233]:TE.vtyp 15233%num te=Fuint 1 /\ Store.acc 15233%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,25) 15233%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   split;first exact T. case:(is_zero (Store.acc 15027%num s)) in V;exact V. }
 have [T15231 V15231]:TE.vtyp 15231%num te=Fuint 1 /\ Store.acc 15231%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,26) 15231%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15233 in T,V.
   rewrite V15233 in V.
   split;first exact T. case:(is_zero (Store.acc 15018%num s)) in V;exact V. }
 have [T15232 V15232]:TE.vtyp 15232%num te=Fuint 1 /\ Store.acc 15232%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (399,124) 15232%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15230 V15230]:TE.vtyp 15230%num te=Fuint 1 /\ Store.acc 15230%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,27) 15230%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15232 in T,V.
   rewrite V15232 in V.
   split;first exact T. exact V. }
 have [T15229 V15229]:TE.vtyp 15229%num te=Fuint 1 /\ Store.acc 15229%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,28) 15229%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15231 ?T15230 in T,V.
   rewrite V15231 V15230 Nondelegated in V.
   split;first exact T. exact V. }
 have [T14869 V14869]:TE.vtyp 14869%num te=Fuint 1 /\ Store.acc 14869%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,29) 14869%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15229 in T,V.
   rewrite V15229 in V.
   split;first exact T. exact V. }
 have [T15235 V15235]:TE.vtyp 15235%num te=Fuint 1 /\ Store.acc 15235%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (399,125) 15235%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15234 V15234]:TE.vtyp 15234%num te=Fuint 1 /\ Store.acc 15234%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,23) 15234%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15235 in T,V.
   rewrite V15235 in V.
   split;first exact T. exact V. }
 have [T14870 V14870]:TE.vtyp 14870%num te=Fuint 1 /\ Store.acc 14870%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,24) 14870%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15234 in T,V.
   rewrite V15234 in V.
   split;first exact T. exact V. }
 have [T14868 V14868]:TE.vtyp 14868%num te=Fuint 2 /\ Store.acc 14868%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (402,115) 14868%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14870 ?T14869 in T,V.
   rewrite V14870 V14869 in V.
   split;first exact T. exact V. }
 have [T14861 V14861]:TE.vtyp 14861%num te=Fuint 3 /\ Store.acc 14861%num s=[::false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (402,116) 14861%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14868 ?T14867 in T,V.
   rewrite V14868 V14867 in V.
   split;first exact T. exact V. }
 have [T15215 V15215]:TE.vtyp 15215%num te=Fuint 1 /\ Store.acc 15215%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (399,126) 15215%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15213 V15213]:TE.vtyp 15213%num te=Fuint 1 /\ Store.acc 15213%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,44) 15213%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15215 in T,V.
   rewrite V15215 in V.
   split;first exact T. exact V. }
 have [T15214 V15214]:TE.vtyp 15214%num te=Fuint 1 /\ Store.acc 15214%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,45) 15214%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   split;first exact T. case:(is_zero (Store.acc 14904%num s)) in V;exact V. }
 have [T15212 V15212]:TE.vtyp 15212%num te=Fuint 1 /\ Store.acc 15212%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,46) 15212%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15214 in T,V.
   rewrite V15214 in V.
   split;first exact T. case:(is_zero (Store.acc 14895%num s)) in V;exact V. }
 have [T15211 V15211]:TE.vtyp 15211%num te=Fuint 1 /\ Store.acc 15211%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,47) 15211%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15213 ?T15212 in T,V.
   rewrite V15213 V15212 Nondelegated in V.
   split;first exact T. exact V. }
 have [T14863 V14863]:TE.vtyp 14863%num te=Fuint 1 /\ Store.acc 14863%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,48) 14863%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15211 in T,V.
   rewrite V15211 in V.
   split;first exact T. exact V. }
 have [T15217 V15217]:TE.vtyp 15217%num te=Fuint 1 /\ Store.acc 15217%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (399,127) 15217%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15216 V15216]:TE.vtyp 15216%num te=Fuint 1 /\ Store.acc 15216%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,41) 15216%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15217 in T,V.
   rewrite V15217 in V.
   split;first exact T. exact V. }
 have [T14865 V14865]:TE.vtyp 14865%num te=Fuint 1 /\ Store.acc 14865%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,42) 14865%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15216 in T,V.
   rewrite V15216 in V.
   split;first exact T. exact V. }
 have [T15238 V15238]:TE.vtyp 15238%num te=Fuint 64 /\ Store.acc 15238%num s=[::false;false;false;false;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (399,95) 15238%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14665 in T,V.
   rewrite V14665 in V.
   split;first exact T. exact V. }
 have [T15225 V15225]:TE.vtyp 15225%num te=Fuint 1 /\ Store.acc 15225%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (399,97) 15225%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15238 in T,V.
   rewrite V15238 in V.
   split;first exact T. exact V. }
 have [T15224 V15224]:TE.vtyp 15224%num te=Fuint 1 /\ Store.acc 15224%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,34) 15224%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15225 in T,V.
   rewrite V15225 in V.
   split;first exact T. exact V. }
 have [T15223 V15223]:TE.vtyp 15223%num te=Fuint 1 /\ Store.acc 15223%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,35) 15223%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15224 in T,V.
   rewrite V15224 in V.
   split;first exact T. exact V. }
 have [T15222 V15222]:TE.vtyp 15222%num te=Fuint 1 /\ Store.acc 15222%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,36) 15222%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15223 in T,V.
   rewrite V15223 in V.
   split;first exact T. case:(is_zero (Store.acc 15027%num s)) in V;exact V. }
 have [T15220 V15220]:TE.vtyp 15220%num te=Fuint 1 /\ Store.acc 15220%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,37) 15220%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15223 ?T15222 in T,V.
   rewrite V15223 V15222 in V.
   split;first exact T. case:(is_zero (Store.acc 15018%num s)) in V;exact V. }
 have [T15221 V15221]:TE.vtyp 15221%num te=Fuint 1 /\ Store.acc 15221%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,0) 15221%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15219 V15219]:TE.vtyp 15219%num te=Fuint 1 /\ Store.acc 15219%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,38) 15219%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15221 in T,V.
   rewrite V15221 in V.
   split;first exact T. exact V. }
 have [T15218 V15218]:TE.vtyp 15218%num te=Fuint 1 /\ Store.acc 15218%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,39) 15218%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15220 ?T15219 in T,V.
   rewrite V15220 V15219 Nondelegated in V.
   split;first exact T. exact V. }
 have [T14866 V14866]:TE.vtyp 14866%num te=Fuint 1 /\ Store.acc 14866%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,40) 14866%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15218 in T,V.
   rewrite V15218 in V.
   split;first exact T. exact V. }
 have [T14864 V14864]:TE.vtyp 14864%num te=Fuint 2 /\ Store.acc 14864%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (402,117) 14864%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14866 ?T14865 in T,V.
   rewrite V14866 V14865 in V.
   split;first exact T. exact V. }
 have [T14862 V14862]:TE.vtyp 14862%num te=Fuint 3 /\ Store.acc 14862%num s=[::false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (402,118) 14862%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14864 ?T14863 in T,V.
   rewrite V14864 V14863 in V.
   split;first exact T. exact V. }
 have [T14847 V14847]:TE.vtyp 14847%num te=Fuint 6 /\ Store.acc 14847%num s=[::false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (402,119) 14847%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14862 ?T14861 in T,V.
   rewrite V14862 V14861 in V.
   split;first exact T. exact V. }
 have [T15194 V15194]:TE.vtyp 15194%num te=Fuint 1 /\ Store.acc 15194%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,1) 15194%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15193 V15193]:TE.vtyp 15193%num te=Fuint 1 /\ Store.acc 15193%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,64) 15193%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15194 in T,V.
   rewrite V15194 in V.
   split;first exact T. exact V. }
 have [T14857 V14857]:TE.vtyp 14857%num te=Fuint 1 /\ Store.acc 14857%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,65) 14857%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15193 in T,V.
   rewrite V15193 in V.
   split;first exact T. exact V. }
 have [T15202 V15202]:TE.vtyp 15202%num te=Fuint 1 /\ Store.acc 15202%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,2) 15202%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15197 V15197]:TE.vtyp 15197%num te=Fuint 1 /\ Store.acc 15197%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,56) 15197%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15202 in T,V.
   rewrite V15202 in V.
   split;first exact T. exact V. }
 have [T15201 V15201]:TE.vtyp 15201%num te=Fuint 1 /\ Store.acc 15201%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (399,99) 15201%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15238 in T,V.
   rewrite V15238 in V.
   split;first exact T. exact V. }
 have [T15200 V15200]:TE.vtyp 15200%num te=Fuint 1 /\ Store.acc 15200%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,57) 15200%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15201 in T,V.
   rewrite V15201 in V.
   split;first exact T. exact V. }
 have [T15199 V15199]:TE.vtyp 15199%num te=Fuint 1 /\ Store.acc 15199%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,58) 15199%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15200 in T,V.
   rewrite V15200 in V.
   split;first exact T. exact V. }
 have [T15198 V15198]:TE.vtyp 15198%num te=Fuint 1 /\ Store.acc 15198%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,59) 15198%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15199 in T,V.
   rewrite V15199 in V.
   split;first exact T. case:(is_zero (Store.acc 14904%num s)) in V;exact V. }
 have [T15196 V15196]:TE.vtyp 15196%num te=Fuint 1 /\ Store.acc 15196%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,60) 15196%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15199 ?T15198 in T,V.
   rewrite V15199 V15198 in V.
   split;first exact T. case:(is_zero (Store.acc 14895%num s)) in V;exact V. }
 have [T15195 V15195]:TE.vtyp 15195%num te=Fuint 1 /\ Store.acc 15195%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,61) 15195%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15197 ?T15196 in T,V.
   rewrite V15197 V15196 Nondelegated in V.
   split;first exact T. exact V. }
 have [T14859 V14859]:TE.vtyp 14859%num te=Fuint 1 /\ Store.acc 14859%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,62) 14859%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15195 in T,V.
   rewrite V15195 in V.
   split;first exact T. exact V. }
 have [T14667 V14667]:TE.vtyp 14667%num te=Fuint 2 /\ Store.acc 14667%num s=[::true;true].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (178,12) 14667%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T9626 in T,V.
   rewrite V9626 in V.
   split;first exact T. exact V. }
 have [T15207 V15207]:TE.vtyp 15207%num te=Fuint 2 /\ Store.acc 15207%num s=[::true;true].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,51) 15207%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14667 in T,V.
   rewrite V14667 in V.
   split;first exact T. case:(is_zero (Store.acc 15027%num s)) in V;exact V. }
 have [T15205 V15205]:TE.vtyp 15205%num te=Fuint 2 /\ Store.acc 15205%num s=[::true;true].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,52) 15205%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14667 ?T15207 in T,V.
   rewrite V14667 V15207 in V.
   split;first exact T. case:(is_zero (Store.acc 15018%num s)) in V;exact V. }
 have [T15206 V15206]:TE.vtyp 15206%num te=Fuint 1 /\ Store.acc 15206%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,3) 15206%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15204 V15204]:TE.vtyp 15204%num te=Fuint 1 /\ Store.acc 15204%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,53) 15204%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15206 in T,V.
   rewrite V15206 in V.
   split;first exact T. exact V. }
 have [T15203 V15203]:TE.vtyp 15203%num te=Fuint 2 /\ Store.acc 15203%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,54) 15203%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15205 ?T15204 in T,V.
   rewrite V15205 V15204 Nondelegated in V.
   split;first exact T. exact V. }
 have [T14860 V14860]:TE.vtyp 14860%num te=Fuint 1 /\ Store.acc 14860%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,55) 14860%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15203 in T,V.
   rewrite V15203 in V.
   split;first exact T. exact V. }
 have [T14858 V14858]:TE.vtyp 14858%num te=Fuint 2 /\ Store.acc 14858%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (402,120) 14858%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14860 ?T14859 in T,V.
   rewrite V14860 V14859 in V.
   split;first exact T. exact V. }
 have [T14849 V14849]:TE.vtyp 14849%num te=Fuint 3 /\ Store.acc 14849%num s=[::false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (402,121) 14849%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14858 ?T14857 in T,V.
   rewrite V14858 V14857 in V.
   split;first exact T. exact V. }
 have [T15186 V15186]:TE.vtyp 15186%num te=Fuint 2 /\ Store.acc 15186%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,4) 15186%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15185 V15185]:TE.vtyp 15185%num te=Fuint 2 /\ Store.acc 15185%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,72) 15185%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15186 in T,V.
   rewrite V15186 in V.
   split;first exact T. exact V. }
 have [T14855 V14855]:TE.vtyp 14855%num te=Fuint 2 /\ Store.acc 14855%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,73) 14855%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15185 in T,V.
   rewrite V15185 in V.
   split;first exact T. exact V. }
 have [T15191 V15191]:TE.vtyp 15191%num te=Fuint 2 /\ Store.acc 15191%num s=[::true;true].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,5) 15191%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15189 V15189]:TE.vtyp 15189%num te=Fuint 2 /\ Store.acc 15189%num s=[::true;true].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,67) 15189%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15191 in T,V.
   rewrite V15191 in V.
   split;first exact T. exact V. }
 have [T15190 V15190]:TE.vtyp 15190%num te=Fuint 2 /\ Store.acc 15190%num s=[::true;true].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,68) 15190%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14667 in T,V.
   rewrite V14667 in V.
   split;first exact T. case:(is_zero (Store.acc 14904%num s)) in V;exact V. }
 have [T15188 V15188]:TE.vtyp 15188%num te=Fuint 2 /\ Store.acc 15188%num s=[::true;true].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,69) 15188%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14667 ?T15190 in T,V.
   rewrite V14667 V15190 in V.
   split;first exact T. case:(is_zero (Store.acc 14895%num s)) in V;exact V. }
 have [T15187 V15187]:TE.vtyp 15187%num te=Fuint 2 /\ Store.acc 15187%num s=[::true;true].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,70) 15187%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux !value_ref ?value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15189 ?T15188 in T,V.
   rewrite V15189 V15188 Nondelegated in V.
   split;first exact T. exact V. }
 have [T14856 V14856]:TE.vtyp 14856%num te=Fuint 2 /\ Store.acc 14856%num s=[::true;true].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,71) 14856%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15187 in T,V.
   rewrite V15187 in V.
   split;first exact T. exact V. }
 have [T14851 V14851]:TE.vtyp 14851%num te=Fuint 4 /\ Store.acc 14851%num s=[::false;false;true;true].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (402,122) 14851%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14856 ?T14855 in T,V.
   rewrite V14856 V14855 in V.
   split;first exact T. exact V. }
 have [T15182 V15182]:TE.vtyp 15182%num te=Fuint 2 /\ Store.acc 15182%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,6) 15182%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15181 V15181]:TE.vtyp 15181%num te=Fuint 2 /\ Store.acc 15181%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,77) 15181%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15182 in T,V.
   rewrite V15182 in V.
   split;first exact T. exact V. }
 have [T14853 V14853]:TE.vtyp 14853%num te=Fuint 2 /\ Store.acc 14853%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,78) 14853%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15181 in T,V.
   rewrite V15181 in V.
   split;first exact T. exact V. }
 have [T15184 V15184]:TE.vtyp 15184%num te=Fuint 2 /\ Store.acc 15184%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,7) 15184%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15183 V15183]:TE.vtyp 15183%num te=Fuint 2 /\ Store.acc 15183%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,75) 15183%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15184 in T,V.
   rewrite V15184 in V.
   split;first exact T. exact V. }
 have [T14854 V14854]:TE.vtyp 14854%num te=Fuint 2 /\ Store.acc 14854%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,76) 14854%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15183 in T,V.
   rewrite V15183 in V.
   split;first exact T. exact V. }
 have [T14852 V14852]:TE.vtyp 14852%num te=Fuint 4 /\ Store.acc 14852%num s=[::false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (402,123) 14852%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14854 ?T14853 in T,V.
   rewrite V14854 V14853 in V.
   split;first exact T. exact V. }
 have [T14850 V14850]:TE.vtyp 14850%num te=Fuint 8 /\ Store.acc 14850%num s=[::false;false;true;true;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (402,124) 14850%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14852 ?T14851 in T,V.
   rewrite V14852 V14851 in V.
   split;first exact T. exact V. }
 have [T14848 V14848]:TE.vtyp 14848%num te=Fuint 11 /\ Store.acc 14848%num s=[::false;false;false;false;false;true;true;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (402,125) 14848%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14850 ?T14849 in T,V.
   rewrite V14850 V14849 in V.
   split;first exact T. exact V. }
 have [T14821 V14821]:TE.vtyp 14821%num te=Fuint 17 /\ Store.acc 14821%num s=[::false;false;false;false;false;false;false;false;false;false;false;true;true;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (402,126) 14821%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14848 ?T14847 in T,V.
   rewrite V14848 V14847 in V.
   split;first exact T. exact V. }
 have [T15170 V15170]:TE.vtyp 15170%num te=Fuint 1 /\ Store.acc 15170%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,8) 15170%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15169 V15169]:TE.vtyp 15169%num te=Fuint 1 /\ Store.acc 15169%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,88) 15169%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15170 in T,V.
   rewrite V15170 in V.
   split;first exact T. exact V. }
 have [T14843 V14843]:TE.vtyp 14843%num te=Fuint 1 /\ Store.acc 14843%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,89) 14843%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15169 in T,V.
   rewrite V15169 in V.
   split;first exact T. exact V. }
 have [T15172 V15172]:TE.vtyp 15172%num te=Fuint 1 /\ Store.acc 15172%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,9) 15172%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15171 V15171]:TE.vtyp 15171%num te=Fuint 1 /\ Store.acc 15171%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,85) 15171%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15172 in T,V.
   rewrite V15172 in V.
   split;first exact T. exact V. }
 have [T14845 V14845]:TE.vtyp 14845%num te=Fuint 1 /\ Store.acc 14845%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,86) 14845%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15171 in T,V.
   rewrite V15171 in V.
   split;first exact T. exact V. }
 have [T15174 V15174]:TE.vtyp 15174%num te=Fuint 1 /\ Store.acc 15174%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,10) 15174%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15173 V15173]:TE.vtyp 15173%num te=Fuint 1 /\ Store.acc 15173%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,83) 15173%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15174 in T,V.
   rewrite V15174 in V.
   split;first exact T. exact V. }
 have [T14846 V14846]:TE.vtyp 14846%num te=Fuint 1 /\ Store.acc 14846%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,84) 14846%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15173 in T,V.
   rewrite V15173 in V.
   split;first exact T. exact V. }
 have [T14844 V14844]:TE.vtyp 14844%num te=Fuint 2 /\ Store.acc 14844%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (402,127) 14844%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14846 ?T14845 in T,V.
   rewrite V14846 V14845 in V.
   split;first exact T. exact V. }
 have [T14837 V14837]:TE.vtyp 14837%num te=Fuint 3 /\ Store.acc 14837%num s=[::false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (403,0) 14837%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14844 ?T14843 in T,V.
   rewrite V14844 V14843 in V.
   split;first exact T. exact V. }
 have [T15163 V15163]:TE.vtyp 15163%num te=Fuint 1 /\ Store.acc 15163%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,11) 15163%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15162 V15162]:TE.vtyp 15162%num te=Fuint 1 /\ Store.acc 15162%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,96) 15162%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15163 in T,V.
   rewrite V15163 in V.
   split;first exact T. exact V. }
 have [T14839 V14839]:TE.vtyp 14839%num te=Fuint 1 /\ Store.acc 14839%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,97) 14839%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15162 in T,V.
   rewrite V15162 in V.
   split;first exact T. exact V. }
 have [T15165 V15165]:TE.vtyp 15165%num te=Fuint 1 /\ Store.acc 15165%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,12) 15165%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15164 V15164]:TE.vtyp 15164%num te=Fuint 1 /\ Store.acc 15164%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,93) 15164%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15165 in T,V.
   rewrite V15165 in V.
   split;first exact T. exact V. }
 have [T14841 V14841]:TE.vtyp 14841%num te=Fuint 1 /\ Store.acc 14841%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,94) 14841%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15164 in T,V.
   rewrite V15164 in V.
   split;first exact T. exact V. }
 have [T15167 V15167]:TE.vtyp 15167%num te=Fuint 1 /\ Store.acc 15167%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,13) 15167%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15166 V15166]:TE.vtyp 15166%num te=Fuint 1 /\ Store.acc 15166%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,91) 15166%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15167 in T,V.
   rewrite V15167 in V.
   split;first exact T. exact V. }
 have [T14842 V14842]:TE.vtyp 14842%num te=Fuint 1 /\ Store.acc 14842%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,92) 14842%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15166 in T,V.
   rewrite V15166 in V.
   split;first exact T. exact V. }
 have [T14840 V14840]:TE.vtyp 14840%num te=Fuint 2 /\ Store.acc 14840%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (403,1) 14840%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14842 ?T14841 in T,V.
   rewrite V14842 V14841 in V.
   split;first exact T. exact V. }
 have [T14838 V14838]:TE.vtyp 14838%num te=Fuint 3 /\ Store.acc 14838%num s=[::false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (403,2) 14838%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14840 ?T14839 in T,V.
   rewrite V14840 V14839 in V.
   split;first exact T. exact V. }
 have [T14823 V14823]:TE.vtyp 14823%num te=Fuint 6 /\ Store.acc 14823%num s=[::false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (403,3) 14823%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14838 ?T14837 in T,V.
   rewrite V14838 V14837 in V.
   split;first exact T. exact V. }
 have [T15154 V15154]:TE.vtyp 15154%num te=Fuint 9 /\ Store.acc 15154%num s=[::false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,14) 15154%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15153 V15153]:TE.vtyp 15153%num te=Fuint 9 /\ Store.acc 15153%num s=[::false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,105) 15153%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15154 in T,V.
   rewrite V15154 in V.
   split;first exact T. exact V. }
 have [T14833 V14833]:TE.vtyp 14833%num te=Fuint 9 /\ Store.acc 14833%num s=[::false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,106) 14833%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15153 in T,V.
   rewrite V15153 in V.
   split;first exact T. exact V. }
 have [T15156 V15156]:TE.vtyp 15156%num te=Fuint 2 /\ Store.acc 15156%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,15) 15156%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15155 V15155]:TE.vtyp 15155%num te=Fuint 2 /\ Store.acc 15155%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,102) 15155%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15156 in T,V.
   rewrite V15156 in V.
   split;first exact T. exact V. }
 have [T14835 V14835]:TE.vtyp 14835%num te=Fuint 2 /\ Store.acc 14835%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,103) 14835%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15155 in T,V.
   rewrite V15155 in V.
   split;first exact T. exact V. }
 have [T15158 V15158]:TE.vtyp 15158%num te=Fuint 2 /\ Store.acc 15158%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,16) 15158%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15157 V15157]:TE.vtyp 15157%num te=Fuint 2 /\ Store.acc 15157%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,100) 15157%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15158 in T,V.
   rewrite V15158 in V.
   split;first exact T. exact V. }
 have [T14836 V14836]:TE.vtyp 14836%num te=Fuint 2 /\ Store.acc 14836%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,101) 14836%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15157 in T,V.
   rewrite V15157 in V.
   split;first exact T. exact V. }
 have [T14834 V14834]:TE.vtyp 14834%num te=Fuint 4 /\ Store.acc 14834%num s=[::false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (403,4) 14834%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14836 ?T14835 in T,V.
   rewrite V14836 V14835 in V.
   split;first exact T. exact V. }
 have [T14825 V14825]:TE.vtyp 14825%num te=Fuint 13 /\ Store.acc 14825%num s=[::false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (403,5) 14825%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14834 ?T14833 in T,V.
   rewrite V14834 V14833 in V.
   split;first exact T. exact V. }
 have [T15149 V15149]:TE.vtyp 15149%num te=Fuint 1 /\ Store.acc 15149%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,17) 15149%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15148 V15148]:TE.vtyp 15148%num te=Fuint 1 /\ Store.acc 15148%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,110) 15148%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15149 in T,V.
   rewrite V15149 in V.
   split;first exact T. exact V. }
 have [T14831 V14831]:TE.vtyp 14831%num te=Fuint 1 /\ Store.acc 14831%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,111) 14831%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15148 in T,V.
   rewrite V15148 in V.
   split;first exact T. exact V. }
 have [T15151 V15151]:TE.vtyp 15151%num te=Fuint 1 /\ Store.acc 15151%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,18) 15151%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15150 V15150]:TE.vtyp 15150%num te=Fuint 1 /\ Store.acc 15150%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,108) 15150%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15151 in T,V.
   rewrite V15151 in V.
   split;first exact T. exact V. }
 have [T14832 V14832]:TE.vtyp 14832%num te=Fuint 1 /\ Store.acc 14832%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,109) 14832%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15150 in T,V.
   rewrite V15150 in V.
   split;first exact T. exact V. }
 have [T14827 V14827]:TE.vtyp 14827%num te=Fuint 2 /\ Store.acc 14827%num s=[::false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (403,6) 14827%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14832 ?T14831 in T,V.
   rewrite V14832 V14831 in V.
   split;first exact T. exact V. }
 have [T15145 V15145]:TE.vtyp 15145%num te=Fuint 25 /\ Store.acc 15145%num s=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,19) 15145%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15144 V15144]:TE.vtyp 15144%num te=Fuint 25 /\ Store.acc 15144%num s=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,115) 15144%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15145 in T,V.
   rewrite V15145 in V.
   split;first exact T. exact V. }
 have [T14829 V14829]:TE.vtyp 14829%num te=Fuint 25 /\ Store.acc 14829%num s=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,116) 14829%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15144 in T,V.
   rewrite V15144 in V.
   split;first exact T. exact V. }
 have [T15147 V15147]:TE.vtyp 15147%num te=Fuint 1 /\ Store.acc 15147%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,20) 15147%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite unary_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15237 in T,V.
   rewrite V15237 in V.
   split;first exact T. exact V. }
 have [T15146 V15146]:TE.vtyp 15146%num te=Fuint 1 /\ Store.acc 15146%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,113) 15146%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15147 in T,V.
   rewrite V15147 in V.
   split;first exact T. exact V. }
 have [T14830 V14830]:TE.vtyp 14830%num te=Fuint 1 /\ Store.acc 14830%num s=[::false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (400,114) 14830%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T15146 in T,V.
   rewrite V15146 in V.
   split;first exact T. exact V. }
 have [T14828 V14828]:TE.vtyp 14828%num te=Fuint 26 /\ Store.acc 14828%num s=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (403,7) 14828%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14830 ?T14829 in T,V.
   rewrite V14830 V14829 in V.
   split;first exact T. exact V. }
 have [T14826 V14826]:TE.vtyp 14826%num te=Fuint 28 /\ Store.acc 14826%num s=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (403,8) 14826%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14828 ?T14827 in T,V.
   rewrite V14828 V14827 in V.
   split;first exact T. exact V. }
 have [T14824 V14824]:TE.vtyp 14824%num te=Fuint 41 /\ Store.acc 14824%num s=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (403,9) 14824%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14826 ?T14825 in T,V.
   rewrite V14826 V14825 in V.
   split;first exact T. exact V. }
 have [T14822 V14822]:TE.vtyp 14822%num te=Fuint 47 /\ Store.acc 14822%num s=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (403,10) 14822%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14824 ?T14823 in T,V.
   rewrite V14824 V14823 in V.
   split;first exact T. exact V. }
 have [T14814 V14814]:TE.vtyp 14814%num te=Fuint 64 /\ Store.acc 14814%num s=[::false;false;false;false;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
 { have [T V]:=node_legacy choices phase [::] _ _ _ _ (equation view (403,11) 14814%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite ?T14822 ?T14821 in T,V.
   rewrite V14822 V14821 in V.
   split;first exact T. exact V. }
 exact V14814.
Qed.
End Actual.
Print Assumptions dut_entry.
Print Assumptions reference_entry.
End IMCExceptionStatusEntry.
