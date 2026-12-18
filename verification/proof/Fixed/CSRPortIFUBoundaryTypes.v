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
Module CSRPortIFUBoundaryTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::81441%num;81703%num;81705%num;81715%num;81779%num;81781%num;81785%num;86754%num;86756%num;86760%num;86762%num].
Definition ss : seq C.stmt := [::lo_module_0_stmt_9734;lo_module_0_stmt_9735;lo_module_0_stmt_9713;lo_module_0_stmt_9715;lo_module_0_stmt_9736;lo_module_0_stmt_9737;lo_module_0_stmt_9738;lo_module_0_stmt_9739;lo_module_0_stmt_9740;lo_module_0_stmt_9741;lo_module_0_stmt_9742;lo_module_0_stmt_9743;lo_module_0_stmt_9744;lo_module_0_stmt_9745;lo_module_0_stmt_9746;lo_module_0_stmt_9747;lo_module_0_stmt_9748;lo_module_0_stmt_9749;lo_module_0_stmt_9750;lo_module_0_stmt_9751;lo_module_0_stmt_9752;lo_module_0_stmt_9753;lo_module_0_stmt_9754;lo_module_0_stmt_9755;lo_module_0_stmt_9756;lo_module_0_stmt_9757;lo_module_0_stmt_9758;lo_module_0_stmt_9759;lo_module_0_stmt_9760;lo_module_0_stmt_9761;lo_module_0_stmt_9762;lo_module_0_stmt_9763;lo_module_0_stmt_9764;lo_module_0_stmt_9765;lo_module_0_stmt_9766;lo_module_0_stmt_9767;lo_module_0_stmt_9768;lo_module_0_stmt_9769;lo_module_0_stmt_9770;lo_module_0_stmt_9771;lo_module_0_stmt_9772;lo_module_0_stmt_9773;lo_module_0_stmt_9774;lo_module_0_stmt_9775;lo_module_0_stmt_9776;lo_module_0_stmt_9777;lo_module_0_stmt_9778;lo_module_0_stmt_9779;lo_module_0_stmt_9780;lo_module_0_stmt_9781;lo_module_0_stmt_9782;lo_module_0_stmt_9783;lo_module_0_stmt_9819;lo_module_0_stmt_9820;lo_module_0_stmt_9821;lo_module_0_stmt_9822;lo_module_0_stmt_9823;lo_module_0_stmt_9824;lo_module_0_stmt_9825;lo_module_0_stmt_9826;lo_module_0_stmt_9827;lo_module_0_stmt_9828;lo_module_0_stmt_9961;lo_module_0_stmt_9962;lo_module_0_stmt_9831;lo_module_0_stmt_9874;lo_module_0_stmt_9913;lo_module_0_stmt_9917;lo_module_0_stmt_9921;lo_module_0_stmt_9930;lo_module_0_stmt_9939;lo_module_0_stmt_9963;lo_module_0_stmt_9964;lo_module_0_stmt_9965;lo_module_0_stmt_9805;lo_module_0_stmt_9806;lo_module_0_stmt_9807;lo_module_0_stmt_9808;lo_module_0_stmt_9809;lo_module_0_stmt_9810;lo_module_0_stmt_9784;lo_module_0_stmt_9811;lo_module_0_stmt_9966;lo_module_0_stmt_9856;lo_module_0_stmt_9855;lo_module_0_stmt_9851;lo_module_0_stmt_9829].
Definition positions : seq nat := [::9734;9735;9713;9715;9736;9737;9738;9739;9740;9741;9742;9743;9744;9745;9746;9747;9748;9749;9750;9751;9752;9753;9754;9755;9756;9757;9758;9759;9760;9761;9762;9763;9764;9765;9766;9767;9768;9769;9770;9771;9772;9773;9774;9775;9776;9777;9778;9779;9780;9781;9782;9783;9819;9820;9821;9822;9823;9824;9825;9826;9827;9828;9961;9962;9831;9874;9913;9917;9921;9930;9939;9963;9964;9965;9805;9806;9807;9808;9809;9810;9784;9811;9966;9856;9855;9851;9829].
Definition required : seq (VarOrder.T * nat) := [::(86792%num,1);(86878%num,1);(86875%num,1);(86868%num,1);(86864%num,1);(86885%num,1);(86802%num,1);(81785%num,1);(86770%num,1);(86928%num,1);(86931%num,1);(86932%num,1);(86786%num,1);(86784%num,1);(86785%num,1);(81705%num,1);(81441%num,1);(86809%num,1);(86826%num,1);(86841%num,1);(86849%num,1);(86854%num,1);(86846%num,1);(86831%num,1);(86813%num,1);(86921%num,3);(86874%num,3);(81715%num,4);(81781%num,39);(81779%num,39);(86760%num,3);(86756%num,39);(86754%num,39)].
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
End CSRPortIFUBoundaryTypes.
