From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceImmediateMuxSemantics ImmediatePayloadNodeSemantics DUTImmediatePayloadFormats ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module ReferenceCompressedMemoryImmediateLeaves.
Lemma literal_size width store te:size(LoCircuit.LoCircuit.value(@Econst VarOrder.T(Fuint width)(zeros width))store te)=width.
Proof. by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_zeros subnn zext0 size_zeros. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem rvc_lw_leaf:Store.acc 39406%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lw(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[T39802 V39802]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39802%num 14936%num 5 5 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,113)39802%num _ Logic.eq_refl Logic.eq_refl).
 have W39802:size(Store.acc 39802%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39802 size_extract.
 have[T39801 V39801]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39801%num 14936%num 12 12 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,114)39801%num _ Logic.eq_refl Logic.eq_refl).
 have W39801:size(Store.acc 39801%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39801 size_extract.
 have[T39800 V39800]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39800%num (@Eref VarOrder.T (39802%num)) (@Eref VarOrder.T (39801%num)) 1 1 _ _ Logic.eq_refl Logic.eq_refl T39802 T39801 Logic.eq_refl Logic.eq_refl W39802 W39801 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,115)39800%num _ Logic.eq_refl Logic.eq_refl).
 have W39800:size(Store.acc 39800%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 2.
 { rewrite V39800 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39802 ?W39801. reflexivity. }
 have[T39799 V39799]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39799%num 14936%num 11 11 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,116)39799%num _ Logic.eq_refl Logic.eq_refl).
 have W39799:size(Store.acc 39799%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39799 size_extract.
 have[T39796 V39796]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39796%num (@Eref VarOrder.T (39800%num)) (@Eref VarOrder.T (39799%num)) 2 1 _ _ Logic.eq_refl Logic.eq_refl T39800 T39799 Logic.eq_refl Logic.eq_refl W39800 W39799 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,117)39796%num _ Logic.eq_refl Logic.eq_refl).
 have W39796:size(Store.acc 39796%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
 { rewrite V39796 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39800 ?W39799. reflexivity. }
 have[T39798 V39798]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39798%num 14936%num 10 10 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,118)39798%num _ Logic.eq_refl Logic.eq_refl).
 have W39798:size(Store.acc 39798%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39798 size_extract.
 have[T39797 V39797]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39797%num 14936%num 6 6 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,119)39797%num _ Logic.eq_refl Logic.eq_refl).
 have W39797:size(Store.acc 39797%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39797 size_extract.
 have[T39795 V39795]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39795%num (@Eref VarOrder.T (39798%num)) (@Eref VarOrder.T (39797%num)) 1 1 _ _ Logic.eq_refl Logic.eq_refl T39798 T39797 Logic.eq_refl Logic.eq_refl W39798 W39797 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,120)39795%num _ Logic.eq_refl Logic.eq_refl).
 have W39795:size(Store.acc 39795%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 2.
 { rewrite V39795 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39798 ?W39797. reflexivity. }
 have[T39794 V39794]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39794%num (@Eref VarOrder.T (39796%num)) (@Eref VarOrder.T (39795%num)) 3 2 _ _ Logic.eq_refl Logic.eq_refl T39796 T39795 Logic.eq_refl Logic.eq_refl W39796 W39795 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,121)39794%num _ Logic.eq_refl Logic.eq_refl).
 have W39794:size(Store.acc 39794%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
 { rewrite V39794 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39796 ?W39795. reflexivity. }
 have[T39793 V39793]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39793%num (@Eref VarOrder.T (39794%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) 5 2 _ _ Logic.eq_refl Logic.eq_refl T39794 Logic.eq_refl Logic.eq_refl Logic.eq_refl W39794 (literal_size _ _ _) (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,122)39793%num _ Logic.eq_refl Logic.eq_refl).
 have W39793:size(Store.acc 39793%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 7.
 { rewrite V39793 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39794. reflexivity. }
 have[T39406 V39406]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39406%num (@Econst VarOrder.T (Fuint 57) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (39793%num)) 57 7 _ _ Logic.eq_refl Logic.eq_refl Logic.eq_refl T39793 Logic.eq_refl Logic.eq_refl (literal_size _ _ _) W39793 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,123)39406%num _ Logic.eq_refl Logic.eq_refl).
 have W39406:size(Store.acc 39406%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64.
 { rewrite V39406 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39793. reflexivity. }
 rewrite V39406 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39793 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39794 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39795 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39797 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39798 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39796 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39799 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39800 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39801 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39802 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 unfold DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lw,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lw_payload.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 rewrite /extract /high !size_low /low.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Theorem rvc_ld_leaf:Store.acc 39380%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ld(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[T40014 V40014]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 40014%num 14936%num 6 6 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,7)40014%num _ Logic.eq_refl Logic.eq_refl).
 have W40014:size(Store.acc 40014%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V40014 size_extract.
 have[T40013 V40013]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 40013%num 14936%num 5 5 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,8)40013%num _ Logic.eq_refl Logic.eq_refl).
 have W40013:size(Store.acc 40013%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V40013 size_extract.
 have[T40012 V40012]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 40012%num (@Eref VarOrder.T (40014%num)) (@Eref VarOrder.T (40013%num)) 1 1 _ _ Logic.eq_refl Logic.eq_refl T40014 T40013 Logic.eq_refl Logic.eq_refl W40014 W40013 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,9)40012%num _ Logic.eq_refl Logic.eq_refl).
 have W40012:size(Store.acc 40012%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 2.
 { rewrite V40012 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W40014 ?W40013. reflexivity. }
 have[T40011 V40011]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 40011%num 14936%num 12 12 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,10)40011%num _ Logic.eq_refl Logic.eq_refl).
 have W40011:size(Store.acc 40011%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V40011 size_extract.
 have[T40008 V40008]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 40008%num (@Eref VarOrder.T (40012%num)) (@Eref VarOrder.T (40011%num)) 2 1 _ _ Logic.eq_refl Logic.eq_refl T40012 T40011 Logic.eq_refl Logic.eq_refl W40012 W40011 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,11)40008%num _ Logic.eq_refl Logic.eq_refl).
 have W40008:size(Store.acc 40008%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
 { rewrite V40008 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W40012 ?W40011. reflexivity. }
 have[T40010 V40010]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 40010%num 14936%num 11 11 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,12)40010%num _ Logic.eq_refl Logic.eq_refl).
 have W40010:size(Store.acc 40010%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V40010 size_extract.
 have[T40009 V40009]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 40009%num 14936%num 10 10 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,13)40009%num _ Logic.eq_refl Logic.eq_refl).
 have W40009:size(Store.acc 40009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V40009 size_extract.
 have[T40007 V40007]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 40007%num (@Eref VarOrder.T (40010%num)) (@Eref VarOrder.T (40009%num)) 1 1 _ _ Logic.eq_refl Logic.eq_refl T40010 T40009 Logic.eq_refl Logic.eq_refl W40010 W40009 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,14)40007%num _ Logic.eq_refl Logic.eq_refl).
 have W40007:size(Store.acc 40007%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 2.
 { rewrite V40007 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W40010 ?W40009. reflexivity. }
 have[T40006 V40006]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 40006%num (@Eref VarOrder.T (40008%num)) (@Eref VarOrder.T (40007%num)) 3 2 _ _ Logic.eq_refl Logic.eq_refl T40008 T40007 Logic.eq_refl Logic.eq_refl W40008 W40007 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,15)40006%num _ Logic.eq_refl Logic.eq_refl).
 have W40006:size(Store.acc 40006%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
 { rewrite V40006 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W40008 ?W40007. reflexivity. }
 have[T40005 V40005]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 40005%num (@Eref VarOrder.T (40006%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) 5 3 _ _ Logic.eq_refl Logic.eq_refl T40006 Logic.eq_refl Logic.eq_refl Logic.eq_refl W40006 (literal_size _ _ _) (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,16)40005%num _ Logic.eq_refl Logic.eq_refl).
 have W40005:size(Store.acc 40005%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 8.
 { rewrite V40005 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W40006. reflexivity. }
 have[T39380 V39380]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39380%num (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (40005%num)) 56 8 _ _ Logic.eq_refl Logic.eq_refl Logic.eq_refl T40005 Logic.eq_refl Logic.eq_refl (literal_size _ _ _) W40005 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,17)39380%num _ Logic.eq_refl Logic.eq_refl).
 have W39380:size(Store.acc 39380%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64.
 { rewrite V39380 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W40005. reflexivity. }
 rewrite V39380 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40005 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40006 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40007 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40009 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40010 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40008 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40011 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40012 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40013 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40014 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 unfold DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ld,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ld_payload.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 rewrite /extract /high !size_low /low.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Theorem rvc_lwsp_leaf:Store.acc 39410%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lwsp(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[T39779 V39779]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39779%num 14936%num 3 3 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,11)39779%num _ Logic.eq_refl Logic.eq_refl).
 have W39779:size(Store.acc 39779%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39779 size_extract.
 have[T39778 V39778]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39778%num 14936%num 2 2 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,12)39778%num _ Logic.eq_refl Logic.eq_refl).
 have W39778:size(Store.acc 39778%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39778 size_extract.
 have[T39777 V39777]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39777%num (@Eref VarOrder.T (39779%num)) (@Eref VarOrder.T (39778%num)) 1 1 _ _ Logic.eq_refl Logic.eq_refl T39779 T39778 Logic.eq_refl Logic.eq_refl W39779 W39778 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,13)39777%num _ Logic.eq_refl Logic.eq_refl).
 have W39777:size(Store.acc 39777%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 2.
 { rewrite V39777 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39779 ?W39778. reflexivity. }
 have[T39776 V39776]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39776%num 14936%num 12 12 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,14)39776%num _ Logic.eq_refl Logic.eq_refl).
 have W39776:size(Store.acc 39776%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39776 size_extract.
 have[T39771 V39771]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39771%num (@Eref VarOrder.T (39777%num)) (@Eref VarOrder.T (39776%num)) 2 1 _ _ Logic.eq_refl Logic.eq_refl T39777 T39776 Logic.eq_refl Logic.eq_refl W39777 W39776 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,15)39771%num _ Logic.eq_refl Logic.eq_refl).
 have W39771:size(Store.acc 39771%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
 { rewrite V39771 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39777 ?W39776. reflexivity. }
 have[T39775 V39775]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39775%num 14936%num 6 6 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,16)39775%num _ Logic.eq_refl Logic.eq_refl).
 have W39775:size(Store.acc 39775%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39775 size_extract.
 have[T39774 V39774]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39774%num 14936%num 5 5 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,17)39774%num _ Logic.eq_refl Logic.eq_refl).
 have W39774:size(Store.acc 39774%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39774 size_extract.
 have[T39773 V39773]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39773%num (@Eref VarOrder.T (39775%num)) (@Eref VarOrder.T (39774%num)) 1 1 _ _ Logic.eq_refl Logic.eq_refl T39775 T39774 Logic.eq_refl Logic.eq_refl W39775 W39774 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,18)39773%num _ Logic.eq_refl Logic.eq_refl).
 have W39773:size(Store.acc 39773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 2.
 { rewrite V39773 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39775 ?W39774. reflexivity. }
 have[T39772 V39772]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39772%num 14936%num 4 4 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,19)39772%num _ Logic.eq_refl Logic.eq_refl).
 have W39772:size(Store.acc 39772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39772 size_extract.
 have[T39770 V39770]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39770%num (@Eref VarOrder.T (39773%num)) (@Eref VarOrder.T (39772%num)) 2 1 _ _ Logic.eq_refl Logic.eq_refl T39773 T39772 Logic.eq_refl Logic.eq_refl W39773 W39772 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,20)39770%num _ Logic.eq_refl Logic.eq_refl).
 have W39770:size(Store.acc 39770%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
 { rewrite V39770 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39773 ?W39772. reflexivity. }
 have[T39769 V39769]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39769%num (@Eref VarOrder.T (39771%num)) (@Eref VarOrder.T (39770%num)) 3 3 _ _ Logic.eq_refl Logic.eq_refl T39771 T39770 Logic.eq_refl Logic.eq_refl W39771 W39770 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,21)39769%num _ Logic.eq_refl Logic.eq_refl).
 have W39769:size(Store.acc 39769%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 6.
 { rewrite V39769 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39771 ?W39770. reflexivity. }
 have[T39768 V39768]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39768%num (@Eref VarOrder.T (39769%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) 6 2 _ _ Logic.eq_refl Logic.eq_refl T39769 Logic.eq_refl Logic.eq_refl Logic.eq_refl W39769 (literal_size _ _ _) (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,22)39768%num _ Logic.eq_refl Logic.eq_refl).
 have W39768:size(Store.acc 39768%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 8.
 { rewrite V39768 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39769. reflexivity. }
 have[T39410 V39410]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39410%num (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (39768%num)) 56 8 _ _ Logic.eq_refl Logic.eq_refl Logic.eq_refl T39768 Logic.eq_refl Logic.eq_refl (literal_size _ _ _) W39768 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,23)39410%num _ Logic.eq_refl Logic.eq_refl).
 have W39410:size(Store.acc 39410%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64.
 { rewrite V39410 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39768. reflexivity. }
 rewrite V39410 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39768 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39769 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39770 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39772 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39773 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39774 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39775 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39771 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39776 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39777 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39778 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39779 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 unfold DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lwsp,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lwsp_payload.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 rewrite /extract /high !size_low /low.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Theorem rvc_ldsp_leaf:Store.acc 39384%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ldsp(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[T39991 V39991]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39991%num 14936%num 4 4 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,33)39991%num _ Logic.eq_refl Logic.eq_refl).
 have W39991:size(Store.acc 39991%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39991 size_extract.
 have[T39990 V39990]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39990%num 14936%num 3 3 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,34)39990%num _ Logic.eq_refl Logic.eq_refl).
 have W39990:size(Store.acc 39990%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39990 size_extract.
 have[T39989 V39989]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39989%num (@Eref VarOrder.T (39991%num)) (@Eref VarOrder.T (39990%num)) 1 1 _ _ Logic.eq_refl Logic.eq_refl T39991 T39990 Logic.eq_refl Logic.eq_refl W39991 W39990 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,35)39989%num _ Logic.eq_refl Logic.eq_refl).
 have W39989:size(Store.acc 39989%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 2.
 { rewrite V39989 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39991 ?W39990. reflexivity. }
 have[T39988 V39988]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39988%num 14936%num 2 2 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,36)39988%num _ Logic.eq_refl Logic.eq_refl).
 have W39988:size(Store.acc 39988%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39988 size_extract.
 have[T39983 V39983]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39983%num (@Eref VarOrder.T (39989%num)) (@Eref VarOrder.T (39988%num)) 2 1 _ _ Logic.eq_refl Logic.eq_refl T39989 T39988 Logic.eq_refl Logic.eq_refl W39989 W39988 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,37)39983%num _ Logic.eq_refl Logic.eq_refl).
 have W39983:size(Store.acc 39983%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
 { rewrite V39983 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39989 ?W39988. reflexivity. }
 have[T39987 V39987]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39987%num 14936%num 12 12 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,38)39987%num _ Logic.eq_refl Logic.eq_refl).
 have W39987:size(Store.acc 39987%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39987 size_extract.
 have[T39986 V39986]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39986%num 14936%num 6 6 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,39)39986%num _ Logic.eq_refl Logic.eq_refl).
 have W39986:size(Store.acc 39986%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39986 size_extract.
 have[T39985 V39985]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39985%num (@Eref VarOrder.T (39987%num)) (@Eref VarOrder.T (39986%num)) 1 1 _ _ Logic.eq_refl Logic.eq_refl T39987 T39986 Logic.eq_refl Logic.eq_refl W39987 W39986 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,40)39985%num _ Logic.eq_refl Logic.eq_refl).
 have W39985:size(Store.acc 39985%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 2.
 { rewrite V39985 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39987 ?W39986. reflexivity. }
 have[T39984 V39984]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39984%num 14936%num 5 5 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,41)39984%num _ Logic.eq_refl Logic.eq_refl).
 have W39984:size(Store.acc 39984%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39984 size_extract.
 have[T39982 V39982]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39982%num (@Eref VarOrder.T (39985%num)) (@Eref VarOrder.T (39984%num)) 2 1 _ _ Logic.eq_refl Logic.eq_refl T39985 T39984 Logic.eq_refl Logic.eq_refl W39985 W39984 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,42)39982%num _ Logic.eq_refl Logic.eq_refl).
 have W39982:size(Store.acc 39982%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
 { rewrite V39982 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39985 ?W39984. reflexivity. }
 have[T39981 V39981]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39981%num (@Eref VarOrder.T (39983%num)) (@Eref VarOrder.T (39982%num)) 3 3 _ _ Logic.eq_refl Logic.eq_refl T39983 T39982 Logic.eq_refl Logic.eq_refl W39983 W39982 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,43)39981%num _ Logic.eq_refl Logic.eq_refl).
 have W39981:size(Store.acc 39981%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 6.
 { rewrite V39981 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39983 ?W39982. reflexivity. }
 have[T39980 V39980]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39980%num (@Eref VarOrder.T (39981%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) 6 3 _ _ Logic.eq_refl Logic.eq_refl T39981 Logic.eq_refl Logic.eq_refl Logic.eq_refl W39981 (literal_size _ _ _) (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,44)39980%num _ Logic.eq_refl Logic.eq_refl).
 have W39980:size(Store.acc 39980%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 9.
 { rewrite V39980 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39981. reflexivity. }
 have[T39384 V39384]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39384%num (@Econst VarOrder.T (Fuint 55) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (39980%num)) 55 9 _ _ Logic.eq_refl Logic.eq_refl Logic.eq_refl T39980 Logic.eq_refl Logic.eq_refl (literal_size _ _ _) W39980 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,45)39384%num _ Logic.eq_refl Logic.eq_refl).
 have W39384:size(Store.acc 39384%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64.
 { rewrite V39384 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39980. reflexivity. }
 rewrite V39384 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39980 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39981 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39982 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39984 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39985 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39986 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39987 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39983 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39988 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39989 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39990 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39991 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 unfold DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ldsp,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ldsp_payload.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 rewrite /extract /high !size_low /low.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Theorem rvc_sw_leaf:Store.acc 39404%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sw(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[T39812 V39812]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39812%num 14936%num 5 5 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,102)39812%num _ Logic.eq_refl Logic.eq_refl).
 have W39812:size(Store.acc 39812%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39812 size_extract.
 have[T39811 V39811]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39811%num 14936%num 12 12 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,103)39811%num _ Logic.eq_refl Logic.eq_refl).
 have W39811:size(Store.acc 39811%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39811 size_extract.
 have[T39810 V39810]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39810%num (@Eref VarOrder.T (39812%num)) (@Eref VarOrder.T (39811%num)) 1 1 _ _ Logic.eq_refl Logic.eq_refl T39812 T39811 Logic.eq_refl Logic.eq_refl W39812 W39811 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,104)39810%num _ Logic.eq_refl Logic.eq_refl).
 have W39810:size(Store.acc 39810%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 2.
 { rewrite V39810 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39812 ?W39811. reflexivity. }
 have[T39809 V39809]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39809%num 14936%num 11 11 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,105)39809%num _ Logic.eq_refl Logic.eq_refl).
 have W39809:size(Store.acc 39809%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39809 size_extract.
 have[T39806 V39806]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39806%num (@Eref VarOrder.T (39810%num)) (@Eref VarOrder.T (39809%num)) 2 1 _ _ Logic.eq_refl Logic.eq_refl T39810 T39809 Logic.eq_refl Logic.eq_refl W39810 W39809 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,106)39806%num _ Logic.eq_refl Logic.eq_refl).
 have W39806:size(Store.acc 39806%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
 { rewrite V39806 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39810 ?W39809. reflexivity. }
 have[T39808 V39808]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39808%num 14936%num 10 10 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,107)39808%num _ Logic.eq_refl Logic.eq_refl).
 have W39808:size(Store.acc 39808%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39808 size_extract.
 have[T39807 V39807]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39807%num 14936%num 6 6 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,108)39807%num _ Logic.eq_refl Logic.eq_refl).
 have W39807:size(Store.acc 39807%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39807 size_extract.
 have[T39805 V39805]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39805%num (@Eref VarOrder.T (39808%num)) (@Eref VarOrder.T (39807%num)) 1 1 _ _ Logic.eq_refl Logic.eq_refl T39808 T39807 Logic.eq_refl Logic.eq_refl W39808 W39807 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,109)39805%num _ Logic.eq_refl Logic.eq_refl).
 have W39805:size(Store.acc 39805%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 2.
 { rewrite V39805 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39808 ?W39807. reflexivity. }
 have[T39804 V39804]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39804%num (@Eref VarOrder.T (39806%num)) (@Eref VarOrder.T (39805%num)) 3 2 _ _ Logic.eq_refl Logic.eq_refl T39806 T39805 Logic.eq_refl Logic.eq_refl W39806 W39805 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,110)39804%num _ Logic.eq_refl Logic.eq_refl).
 have W39804:size(Store.acc 39804%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
 { rewrite V39804 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39806 ?W39805. reflexivity. }
 have[T39803 V39803]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39803%num (@Eref VarOrder.T (39804%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) 5 2 _ _ Logic.eq_refl Logic.eq_refl T39804 Logic.eq_refl Logic.eq_refl Logic.eq_refl W39804 (literal_size _ _ _) (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,111)39803%num _ Logic.eq_refl Logic.eq_refl).
 have W39803:size(Store.acc 39803%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 7.
 { rewrite V39803 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39804. reflexivity. }
 have[T39404 V39404]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39404%num (@Econst VarOrder.T (Fuint 57) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (39803%num)) 57 7 _ _ Logic.eq_refl Logic.eq_refl Logic.eq_refl T39803 Logic.eq_refl Logic.eq_refl (literal_size _ _ _) W39803 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,112)39404%num _ Logic.eq_refl Logic.eq_refl).
 have W39404:size(Store.acc 39404%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64.
 { rewrite V39404 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39803. reflexivity. }
 rewrite V39404 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39803 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39804 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39805 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39807 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39808 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39806 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39809 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39810 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39811 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39812 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 unfold DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sw,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sw_payload.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 rewrite /extract /high !size_low /low.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Theorem rvc_sd_leaf:Store.acc 39378%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sd(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[T40024 V40024]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 40024%num 14936%num 6 6 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(191,124)40024%num _ Logic.eq_refl Logic.eq_refl).
 have W40024:size(Store.acc 40024%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V40024 size_extract.
 have[T40023 V40023]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 40023%num 14936%num 5 5 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(191,125)40023%num _ Logic.eq_refl Logic.eq_refl).
 have W40023:size(Store.acc 40023%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V40023 size_extract.
 have[T40022 V40022]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 40022%num (@Eref VarOrder.T (40024%num)) (@Eref VarOrder.T (40023%num)) 1 1 _ _ Logic.eq_refl Logic.eq_refl T40024 T40023 Logic.eq_refl Logic.eq_refl W40024 W40023 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(191,126)40022%num _ Logic.eq_refl Logic.eq_refl).
 have W40022:size(Store.acc 40022%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 2.
 { rewrite V40022 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W40024 ?W40023. reflexivity. }
 have[T40021 V40021]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 40021%num 14936%num 12 12 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(191,127)40021%num _ Logic.eq_refl Logic.eq_refl).
 have W40021:size(Store.acc 40021%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V40021 size_extract.
 have[T40018 V40018]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 40018%num (@Eref VarOrder.T (40022%num)) (@Eref VarOrder.T (40021%num)) 2 1 _ _ Logic.eq_refl Logic.eq_refl T40022 T40021 Logic.eq_refl Logic.eq_refl W40022 W40021 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,0)40018%num _ Logic.eq_refl Logic.eq_refl).
 have W40018:size(Store.acc 40018%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
 { rewrite V40018 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W40022 ?W40021. reflexivity. }
 have[T40020 V40020]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 40020%num 14936%num 11 11 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,1)40020%num _ Logic.eq_refl Logic.eq_refl).
 have W40020:size(Store.acc 40020%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V40020 size_extract.
 have[T40019 V40019]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 40019%num 14936%num 10 10 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,2)40019%num _ Logic.eq_refl Logic.eq_refl).
 have W40019:size(Store.acc 40019%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V40019 size_extract.
 have[T40017 V40017]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 40017%num (@Eref VarOrder.T (40020%num)) (@Eref VarOrder.T (40019%num)) 1 1 _ _ Logic.eq_refl Logic.eq_refl T40020 T40019 Logic.eq_refl Logic.eq_refl W40020 W40019 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,3)40017%num _ Logic.eq_refl Logic.eq_refl).
 have W40017:size(Store.acc 40017%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 2.
 { rewrite V40017 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W40020 ?W40019. reflexivity. }
 have[T40016 V40016]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 40016%num (@Eref VarOrder.T (40018%num)) (@Eref VarOrder.T (40017%num)) 3 2 _ _ Logic.eq_refl Logic.eq_refl T40018 T40017 Logic.eq_refl Logic.eq_refl W40018 W40017 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,4)40016%num _ Logic.eq_refl Logic.eq_refl).
 have W40016:size(Store.acc 40016%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
 { rewrite V40016 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W40018 ?W40017. reflexivity. }
 have[T40015 V40015]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 40015%num (@Eref VarOrder.T (40016%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) 5 3 _ _ Logic.eq_refl Logic.eq_refl T40016 Logic.eq_refl Logic.eq_refl Logic.eq_refl W40016 (literal_size _ _ _) (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,5)40015%num _ Logic.eq_refl Logic.eq_refl).
 have W40015:size(Store.acc 40015%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 8.
 { rewrite V40015 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W40016. reflexivity. }
 have[T39378 V39378]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39378%num (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (40015%num)) 56 8 _ _ Logic.eq_refl Logic.eq_refl Logic.eq_refl T40015 Logic.eq_refl Logic.eq_refl (literal_size _ _ _) W40015 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,6)39378%num _ Logic.eq_refl Logic.eq_refl).
 have W39378:size(Store.acc 39378%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64.
 { rewrite V39378 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W40015. reflexivity. }
 rewrite V39378 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40015 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40016 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40017 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40019 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40020 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40018 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40021 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40022 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40023 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40024 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 unfold DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sd,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sd_payload.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 rewrite /extract /high !size_low /low.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Theorem rvc_swsp_leaf:Store.acc 39408%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_swsp(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[T39791 V39791]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39791%num 14936%num 8 8 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,126)39791%num _ Logic.eq_refl Logic.eq_refl).
 have W39791:size(Store.acc 39791%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39791 size_extract.
 have[T39790 V39790]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39790%num 14936%num 7 7 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,127)39790%num _ Logic.eq_refl Logic.eq_refl).
 have W39790:size(Store.acc 39790%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39790 size_extract.
 have[T39789 V39789]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39789%num (@Eref VarOrder.T (39791%num)) (@Eref VarOrder.T (39790%num)) 1 1 _ _ Logic.eq_refl Logic.eq_refl T39791 T39790 Logic.eq_refl Logic.eq_refl W39791 W39790 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,0)39789%num _ Logic.eq_refl Logic.eq_refl).
 have W39789:size(Store.acc 39789%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 2.
 { rewrite V39789 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39791 ?W39790. reflexivity. }
 have[T39788 V39788]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39788%num 14936%num 12 12 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,1)39788%num _ Logic.eq_refl Logic.eq_refl).
 have W39788:size(Store.acc 39788%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39788 size_extract.
 have[T39783 V39783]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39783%num (@Eref VarOrder.T (39789%num)) (@Eref VarOrder.T (39788%num)) 2 1 _ _ Logic.eq_refl Logic.eq_refl T39789 T39788 Logic.eq_refl Logic.eq_refl W39789 W39788 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,2)39783%num _ Logic.eq_refl Logic.eq_refl).
 have W39783:size(Store.acc 39783%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
 { rewrite V39783 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39789 ?W39788. reflexivity. }
 have[T39787 V39787]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39787%num 14936%num 11 11 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,3)39787%num _ Logic.eq_refl Logic.eq_refl).
 have W39787:size(Store.acc 39787%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39787 size_extract.
 have[T39786 V39786]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39786%num 14936%num 10 10 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,4)39786%num _ Logic.eq_refl Logic.eq_refl).
 have W39786:size(Store.acc 39786%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39786 size_extract.
 have[T39785 V39785]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39785%num (@Eref VarOrder.T (39787%num)) (@Eref VarOrder.T (39786%num)) 1 1 _ _ Logic.eq_refl Logic.eq_refl T39787 T39786 Logic.eq_refl Logic.eq_refl W39787 W39786 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,5)39785%num _ Logic.eq_refl Logic.eq_refl).
 have W39785:size(Store.acc 39785%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 2.
 { rewrite V39785 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39787 ?W39786. reflexivity. }
 have[T39784 V39784]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39784%num 14936%num 9 9 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,6)39784%num _ Logic.eq_refl Logic.eq_refl).
 have W39784:size(Store.acc 39784%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39784 size_extract.
 have[T39782 V39782]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39782%num (@Eref VarOrder.T (39785%num)) (@Eref VarOrder.T (39784%num)) 2 1 _ _ Logic.eq_refl Logic.eq_refl T39785 T39784 Logic.eq_refl Logic.eq_refl W39785 W39784 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,7)39782%num _ Logic.eq_refl Logic.eq_refl).
 have W39782:size(Store.acc 39782%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
 { rewrite V39782 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39785 ?W39784. reflexivity. }
 have[T39781 V39781]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39781%num (@Eref VarOrder.T (39783%num)) (@Eref VarOrder.T (39782%num)) 3 3 _ _ Logic.eq_refl Logic.eq_refl T39783 T39782 Logic.eq_refl Logic.eq_refl W39783 W39782 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,8)39781%num _ Logic.eq_refl Logic.eq_refl).
 have W39781:size(Store.acc 39781%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 6.
 { rewrite V39781 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39783 ?W39782. reflexivity. }
 have[T39780 V39780]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39780%num (@Eref VarOrder.T (39781%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) 6 2 _ _ Logic.eq_refl Logic.eq_refl T39781 Logic.eq_refl Logic.eq_refl Logic.eq_refl W39781 (literal_size _ _ _) (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,9)39780%num _ Logic.eq_refl Logic.eq_refl).
 have W39780:size(Store.acc 39780%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 8.
 { rewrite V39780 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39781. reflexivity. }
 have[T39408 V39408]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39408%num (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (39780%num)) 56 8 _ _ Logic.eq_refl Logic.eq_refl Logic.eq_refl T39780 Logic.eq_refl Logic.eq_refl (literal_size _ _ _) W39780 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,10)39408%num _ Logic.eq_refl Logic.eq_refl).
 have W39408:size(Store.acc 39408%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64.
 { rewrite V39408 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39780. reflexivity. }
 rewrite V39408 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39780 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39781 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39782 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39784 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39785 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39786 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39787 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39783 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39788 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39789 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39790 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39791 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 unfold DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_swsp,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_swsp_payload.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 rewrite /extract /high !size_low /low.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Theorem rvc_sdsp_leaf:Store.acc 39382%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sdsp(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[T40003 V40003]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 40003%num 14936%num 9 9 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,20)40003%num _ Logic.eq_refl Logic.eq_refl).
 have W40003:size(Store.acc 40003%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V40003 size_extract.
 have[T40002 V40002]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 40002%num 14936%num 8 8 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,21)40002%num _ Logic.eq_refl Logic.eq_refl).
 have W40002:size(Store.acc 40002%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V40002 size_extract.
 have[T40001 V40001]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 40001%num (@Eref VarOrder.T (40003%num)) (@Eref VarOrder.T (40002%num)) 1 1 _ _ Logic.eq_refl Logic.eq_refl T40003 T40002 Logic.eq_refl Logic.eq_refl W40003 W40002 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,22)40001%num _ Logic.eq_refl Logic.eq_refl).
 have W40001:size(Store.acc 40001%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 2.
 { rewrite V40001 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W40003 ?W40002. reflexivity. }
 have[T40000 V40000]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 40000%num 14936%num 7 7 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,23)40000%num _ Logic.eq_refl Logic.eq_refl).
 have W40000:size(Store.acc 40000%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V40000 size_extract.
 have[T39995 V39995]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39995%num (@Eref VarOrder.T (40001%num)) (@Eref VarOrder.T (40000%num)) 2 1 _ _ Logic.eq_refl Logic.eq_refl T40001 T40000 Logic.eq_refl Logic.eq_refl W40001 W40000 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,24)39995%num _ Logic.eq_refl Logic.eq_refl).
 have W39995:size(Store.acc 39995%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
 { rewrite V39995 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W40001 ?W40000. reflexivity. }
 have[T39999 V39999]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39999%num 14936%num 12 12 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,25)39999%num _ Logic.eq_refl Logic.eq_refl).
 have W39999:size(Store.acc 39999%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39999 size_extract.
 have[T39998 V39998]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39998%num 14936%num 11 11 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,26)39998%num _ Logic.eq_refl Logic.eq_refl).
 have W39998:size(Store.acc 39998%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39998 size_extract.
 have[T39997 V39997]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39997%num (@Eref VarOrder.T (39999%num)) (@Eref VarOrder.T (39998%num)) 1 1 _ _ Logic.eq_refl Logic.eq_refl T39999 T39998 Logic.eq_refl Logic.eq_refl W39999 W39998 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,27)39997%num _ Logic.eq_refl Logic.eq_refl).
 have W39997:size(Store.acc 39997%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 2.
 { rewrite V39997 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39999 ?W39998. reflexivity. }
 have[T39996 V39996]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 39996%num 14936%num 10 10 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,28)39996%num _ Logic.eq_refl Logic.eq_refl).
 have W39996:size(Store.acc 39996%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite V39996 size_extract.
 have[T39994 V39994]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39994%num (@Eref VarOrder.T (39997%num)) (@Eref VarOrder.T (39996%num)) 2 1 _ _ Logic.eq_refl Logic.eq_refl T39997 T39996 Logic.eq_refl Logic.eq_refl W39997 W39996 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,29)39994%num _ Logic.eq_refl Logic.eq_refl).
 have W39994:size(Store.acc 39994%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
 { rewrite V39994 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39997 ?W39996. reflexivity. }
 have[T39993 V39993]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39993%num (@Eref VarOrder.T (39995%num)) (@Eref VarOrder.T (39994%num)) 3 3 _ _ Logic.eq_refl Logic.eq_refl T39995 T39994 Logic.eq_refl Logic.eq_refl W39995 W39994 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,30)39993%num _ Logic.eq_refl Logic.eq_refl).
 have W39993:size(Store.acc 39993%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 6.
 { rewrite V39993 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39995 ?W39994. reflexivity. }
 have[T39992 V39992]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39992%num (@Eref VarOrder.T (39993%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) 6 3 _ _ Logic.eq_refl Logic.eq_refl T39993 Logic.eq_refl Logic.eq_refl Logic.eq_refl W39993 (literal_size _ _ _) (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,31)39992%num _ Logic.eq_refl Logic.eq_refl).
 have W39992:size(Store.acc 39992%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 9.
 { rewrite V39992 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39993. reflexivity. }
 have[T39382 V39382]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39382%num (@Econst VarOrder.T (Fuint 55) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (39992%num)) 55 9 _ _ Logic.eq_refl Logic.eq_refl Logic.eq_refl T39992 Logic.eq_refl Logic.eq_refl (literal_size _ _ _) W39992 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(192,32)39382%num _ Logic.eq_refl Logic.eq_refl).
 have W39382:size(Store.acc 39382%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64.
 { rewrite V39382 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_cat  ?W39992. reflexivity. }
 rewrite V39382 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39992 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39993 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39994 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39996 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39997 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39998 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39999 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V39995 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40000 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40001 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40002 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 rewrite V40003 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 unfold DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sdsp,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sdsp_payload.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 rewrite /extract /high !size_low /low.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
End Actual.
End ReferenceCompressedMemoryImmediateLeaves.
