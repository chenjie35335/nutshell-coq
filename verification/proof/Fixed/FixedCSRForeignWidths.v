From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot FixedCSRTypePath.
Module FixedCSRForeignWidths.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::(11611%num)].
Definition ss : seq C.stmt := [::lo_module_0_stmt_26307;
lo_module_0_stmt_26308;
lo_module_0_stmt_26309;
lo_module_0_stmt_26668;
lo_module_0_stmt_26669;
lo_module_0_stmt_26725;
lo_module_0_stmt_26726;
lo_module_0_stmt_28429;
lo_module_0_stmt_28430;
lo_module_0_stmt_28437;
lo_module_0_stmt_28438;
lo_module_0_stmt_32685;
lo_module_0_stmt_32686;
lo_module_0_stmt_28449;
lo_module_0_stmt_28450;
lo_module_0_stmt_28451;
lo_module_0_stmt_28452;
lo_module_0_stmt_28460;
lo_module_0_stmt_28461;
lo_module_0_stmt_28469;
lo_module_0_stmt_28470;
lo_module_0_stmt_28471;
lo_module_0_stmt_28472;
lo_module_0_stmt_28473;
lo_module_0_stmt_28474;
lo_module_0_stmt_28475;
lo_module_0_stmt_28487;
lo_module_0_stmt_28488;
lo_module_0_stmt_26945;
lo_module_0_stmt_26946].
Definition positions : seq nat := [::26307;
26308;
26309;
26668;
26669;
26725;
26726;
28429;
28430;
28437;
28438;
32685;
32686;
28449;
28450;
28451;
28452;
28460;
28461;
28469;
28470;
28471;
28472;
28473;
28474;
28475;
28487;
28488;
26945;
26946].
Definition required : seq (VarOrder.T * nat) := [::((19145%num),32);
((75505%num),1);
((75454%num),1);
((74006%num),1);
((74002%num),1);
((70265%num),1);
((73996%num),1);
((73992%num),1);
((73983%num),1);
((73979%num),1);
((75253%num),1)].
Lemma locations : select positions = ss.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma no_nodes : all (fun v=>S.lookup v S.table == None) leaves.
Proof. vm_compute. reflexivity. Qed.
Lemma ready : T.ready leaves ss = true.
Proof. vm_compute. reflexivity. Qed.
Lemma verified : let te := T.infer S.base ss in
 all (fun kv => TE.vtyp kv.1 te == Fuint kv.2) required = true.
Proof. vm_compute. reflexivity. Qed.
Lemma available : let ids := T.outputs leaves ss in
 all (fun kv => kv.1 \in ids) required = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp T.infer T.outputs ss leaves positions required.
Lemma member st : List.In st ss -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Lemma widths {choices phase states state te} (snap:S.snapshot choices phase states state te) i w :
 (i,w) \in required -> TE.vtyp i te = Fuint w.
Proof.
 move=> H. have M : List.In (i,w) required.
 { move: H. generalize required. elim=> [|p ps IH] //=. rewrite inE.
   move/orP=> [/eqP ->|H]; [by left|right; exact (IH H)]. }
 have Nodes v e : List.In (@Snode VarOrder.T v e) ss -> TE.vtyp v te = L.type_of_fexpr e te.
 { move=> Incl. exact (proj1 (S.nodes snap _ _ (member _ Incl))). }
 have Base : T.agrees leaves te S.base.
 { move=> v H0. exact (S.frame snap v (eqP (N.all_list_member _ _ _ _ no_nodes H0))). }
 have Ag := T.infer_sound te ss leaves S.base Nodes ready Base.
 have Av := N.all_list_member _ _ _ _ available M.
 have Verified := N.all_list_member _ _ _ _ verified M.
 rewrite (Ag i (T.available _ _ Av)). exact (eqP Verified).
Qed.
Print Assumptions widths.
End FixedCSRForeignWidths.
