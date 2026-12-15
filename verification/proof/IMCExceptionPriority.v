From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.

Module IMCExceptionPriority.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ActualRegisterLane.ActualRegisterLane.
Import ActualFlatEdgeView.ActualFlatEdgeView.

(* All 14 muxes in each priority encoder, starting at default zero.
   Physical widths grow from three to four bits on the DUT. The reference
   uses six bits throughout. The guards are actual circuit observations. *)
Definition positions : seq nat := [::20156;22787;20158;22790;20160;26810;20162;28518;20164;28655;20166;28680;20168;28691;20170;28698;20172;28704;20174;28925;20176;30004;20178;30007;20180;30013;20182;30018].
Definition nodes : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_20156;lo_module_0_stmt_22787;lo_module_0_stmt_20158;lo_module_0_stmt_22790;lo_module_0_stmt_20160;lo_module_0_stmt_26810;lo_module_0_stmt_20162;lo_module_0_stmt_28518;lo_module_0_stmt_20164;lo_module_0_stmt_28655;lo_module_0_stmt_20166;lo_module_0_stmt_28680;lo_module_0_stmt_20168;lo_module_0_stmt_28691;lo_module_0_stmt_20170;lo_module_0_stmt_28698;lo_module_0_stmt_20172;lo_module_0_stmt_28704;lo_module_0_stmt_20174;lo_module_0_stmt_28925;lo_module_0_stmt_20176;lo_module_0_stmt_30004;lo_module_0_stmt_20178;lo_module_0_stmt_30007;lo_module_0_stmt_20180;lo_module_0_stmt_30013;lo_module_0_stmt_20182;lo_module_0_stmt_30018].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun n=>n<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all x0_pending_filter nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids TE.vtyp.
Lemma member i : i<size nodes ->
 List.In (nth (@Sskip VarOrder.T) nodes i) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Bound. have In:=nth_list_member _ (@Sskip VarOrder.T) nodes i Bound.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=>n At. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds At).
   + by rewrite slice.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags In).
Qed.
Local Opaque LoCircuit.LoCircuit.pending.
Section Actual.
Context {choices p q older i s later j t}
 (dut:edge_view choices p older i s)
 (reference:edge_view choices q later j t).
Local Notation d := (lane_store dut).
Local Notation r := (lane_store reference).
Definition same_guard x y := is_zero (Store.acc x d)=is_zero (Store.acc y r).
Definition agreement :=
 same_guard 43276%num 41366%num /\
 same_guard 43275%num 41364%num /\
 same_guard 43273%num 37986%num /\
 same_guard 43271%num 36494%num /\
 same_guard 43269%num 36324%num /\
 same_guard 43267%num 36300%num /\
 same_guard 43265%num 36292%num /\
 same_guard 43263%num 36285%num /\
 same_guard 43261%num 36279%num /\
 same_guard 43259%num 36074%num /\
 same_guard 43257%num 35029%num /\
 same_guard 43255%num 35026%num /\
 same_guard 43253%num 35020%num /\
 same_guard 43250%num 35015%num.

Definition paired x y w :=
 TE.vtyp x (view_types dut)=Fuint w /\
 TE.vtyp y (view_types reference)=Fuint 6 /\
 size (Store.acc x d)=w /\
 Store.acc y r=zext (6-w) (Store.acc x d).

Lemma base :
 same_guard 43276%num 41366%num -> paired 43274%num 41363%num 3.
Proof.
 move=>Same. unfold same_guard in Same.
 have D:List.In lo_module_0_stmt_20156 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
   by exact(member 0 Logic.eq_refl).
 have R:List.In lo_module_0_stmt_22787 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
   by exact(member 1 Logic.eq_refl).
 unfold lo_module_0_stmt_20156 in D. unfold lo_module_0_stmt_22787 in R.
 have [DT DV]:=node_legacy _ _ _ _ _ _ _ (view_nodes dut _ _ D) Logic.eq_refl.
 have [RT RV]:=node_legacy _ _ _ _ _ _ _ (view_nodes reference _ _ R) Logic.eq_refl.
 unfold paired. split;first exact DT. split;first exact RT.
 rewrite value_mux value_ref in DV. rewrite value_mux value_ref in RV.
 rewrite DV RV Same. case:(is_zero (Store.acc 41366%num r));split;reflexivity.
Qed.

Definition coded width data w:=low w (zext (w-width) (zext (width-size data) data)).
Lemma stage x y g h dx ry u w width data literal :
 List.In (@Snode VarOrder.T x (@Emux VarOrder.T (@Eref VarOrder.T g)
   (@Econst VarOrder.T (Fuint width) data) (@Eref VarOrder.T dx))) (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 List.In (@Snode VarOrder.T y (@Emux VarOrder.T (@Eref VarOrder.T h)
   (@Econst VarOrder.T (Fuint 5) literal) (@Eref VarOrder.T ry))) (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 maxn width u=w -> Nat.max width u=w ->
 u+(w-u)=w -> u+(6-u)=6 -> (6-w)+(w-u)=6-u ->
 coded 5 literal 6=zext (6-w) (coded width data w) ->
 same_guard g h -> paired dx ry u -> paired x y w.
Proof.
 move=>D R Max Op Add Pad Sum Code Same [DT [RT [Size Link]]].
 have [TX VX]:=node_legacy _ _ _ _ _ _ _ (view_nodes dut _ _ D) Logic.eq_refl.
 have [TY VY]:=node_legacy _ _ _ _ _ _ _ (view_nodes reference _ _ R) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in VX. rewrite value_mux !value_ref value_literal in VY.
 cbn[LoFirrtl.type_of_fexpr] in TX,TY,VX,VY.
 rewrite DT Max in TX. rewrite DT Max Op in VX.
 rewrite RT in TY. rewrite RT in VY.
 unfold paired. split;first exact TX. split;first exact TY.
 rewrite fit_uint_low in VX. rewrite fit_uint_low in VY. split;first by rewrite VX size_low.
 unfold same_guard in Same. rewrite VX VY Same.
 case:(is_zero (Store.acc h r));last exact Code.
 have WD:size (zext (w-u) (Store.acc dx d))=w by rewrite size_zext Size.
 have WR:size (Store.acc ry r)=6 by rewrite Link size_zext Size.
 have LD:low w (zext (w-u) (Store.acc dx d))=zext (w-u) (Store.acc dx d)
   by rewrite -{1}WD low_size.
 have LR:low 6 (Store.acc ry r)=Store.acc ry r by rewrite -{1}WR low_size.
 change (low 6 (zext 0 (Store.acc ry r))=zext (6-w) (low w (zext (w-u) (Store.acc dx d)))).
 by rewrite zext0 LR LD Link zext_zext Sum.
Qed.

Theorem priority :
 agreement -> paired 42652%num 14917%num 4.
Proof.
 move=>[G0 [G1 [G2 [G3 [G4 [G5 [G6 [G7 [G8 [G9 [G10 [G11 [G12 G13]]]]]]]]]]]]].
 have P0:=base G0.
 (* Cause 7 *)
 have P1:=stage 43272%num 37985%num 43275%num 41364%num 43274%num 41363%num 3 3 3
    [:: true; true; true] [:: true; true; true; false; false]
    (member 2 Logic.eq_refl) (member 3 Logic.eq_refl)
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl G1 P0.
 (* Cause 13 *)
 have P2:=stage 43270%num 36493%num 43273%num 37986%num 43272%num 37985%num 3 4 4
    [:: true; false; true; true] [:: true; false; true; true; false]
    (member 4 Logic.eq_refl) (member 5 Logic.eq_refl)
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl G2 P1.
 (* Cause 15 *)
 have P3:=stage 43268%num 36323%num 43271%num 36494%num 43270%num 36493%num 4 4 4
    [:: true; true; true; true] [:: true; true; true; true; false]
    (member 6 Logic.eq_refl) (member 7 Logic.eq_refl)
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl G3 P2.
 (* Cause 4 *)
 have P4:=stage 43266%num 36299%num 43269%num 36324%num 43268%num 36323%num 4 4 3
    [:: false; false; true] [:: false; false; true; false; false]
    (member 8 Logic.eq_refl) (member 9 Logic.eq_refl)
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl G4 P3.
 (* Cause 6 *)
 have P5:=stage 43264%num 36291%num 43267%num 36300%num 43266%num 36299%num 4 4 3
    [:: false; true; true] [:: false; true; true; false; false]
    (member 10 Logic.eq_refl) (member 11 Logic.eq_refl)
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl G5 P4.
 (* Cause 8 *)
 have P6:=stage 43262%num 36284%num 43265%num 36292%num 43264%num 36291%num 4 4 4
    [:: false; false; false; true] [:: false; false; false; true; false]
    (member 12 Logic.eq_refl) (member 13 Logic.eq_refl)
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl G6 P5.
 (* Cause 9 *)
 have P7:=stage 43260%num 36278%num 43263%num 36285%num 43262%num 36284%num 4 4 4
    [:: true; false; false; true] [:: true; false; false; true; false]
    (member 14 Logic.eq_refl) (member 15 Logic.eq_refl)
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl G7 P6.
 (* Cause 11 *)
 have P8:=stage 43258%num 36073%num 43261%num 36279%num 43260%num 36278%num 4 4 4
    [:: true; true; false; true] [:: true; true; false; true; false]
    (member 16 Logic.eq_refl) (member 17 Logic.eq_refl)
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl G8 P7.
 (* Cause 0 *)
 have P9:=stage 43256%num 35028%num 43259%num 36074%num 43258%num 36073%num 4 4 1
    [:: false] [:: false; false; false; false; false]
    (member 18 Logic.eq_refl) (member 19 Logic.eq_refl)
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl G9 P8.
 (* Cause 2 *)
 have P10:=stage 43254%num 35025%num 43257%num 35029%num 43256%num 35028%num 4 4 2
    [:: false; true] [:: false; true; false; false; false]
    (member 20 Logic.eq_refl) (member 21 Logic.eq_refl)
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl G10 P9.
 (* Cause 1 *)
 have P11:=stage 43252%num 35019%num 43255%num 35026%num 43254%num 35025%num 4 4 1
    [:: true] [:: true; false; false; false; false]
    (member 22 Logic.eq_refl) (member 23 Logic.eq_refl)
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl G11 P10.
 (* Cause 12 *)
 have P12:=stage 43249%num 35014%num 43253%num 35020%num 43252%num 35019%num 4 4 4
    [:: false; false; true; true] [:: false; false; true; true; false]
    (member 24 Logic.eq_refl) (member 25 Logic.eq_refl)
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl G12 P11.
 (* Cause 3 *)
 have P13:=stage 42652%num 14917%num 43250%num 35015%num 43249%num 35014%num 4 4 2
    [:: true; true] [:: true; true; false; false; false]
    (member 26 Logic.eq_refl) (member 27 Logic.eq_refl)
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl G13 P12.
 exact P13.
Qed.

Theorem word_agreement :
 agreement ->
 zext 60 (low 4 (Store.acc 42652%num d))=zext 58 (low 6 (Store.acc 14917%num r)).
Proof.
 move=>Matched. have [_ [_ [WD Link]]]:=priority Matched.
 have WR:size (Store.acc 14917%num r)=6 by rewrite Link size_zext WD.
 have LD:low 4 (Store.acc 42652%num d)=Store.acc 42652%num d by rewrite -WD low_size.
 have LR:low 6 (Store.acc 14917%num r)=Store.acc 14917%num r by rewrite -WR low_size.
 rewrite LD LR Link zext_zext. reflexivity.
Qed.
End Actual.
Print Assumptions priority.
Print Assumptions word_agreement.
End IMCExceptionPriority.
