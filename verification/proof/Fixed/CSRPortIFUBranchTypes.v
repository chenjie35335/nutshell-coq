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
Module CSRPortIFUBranchTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::8406%num;76111%num;76112%num;76116%num;76117%num;76119%num;76480%num].
Definition ss : seq C.stmt := [::lo_module_0_stmt_17460;lo_module_0_stmt_17515;lo_module_0_stmt_17516;lo_module_0_stmt_17524;lo_module_0_stmt_17463;lo_module_0_stmt_17461;lo_module_0_stmt_17462;lo_module_0_stmt_17464;lo_module_0_stmt_17525;lo_module_0_stmt_17527;lo_module_0_stmt_17526;lo_module_0_stmt_17528;lo_module_0_stmt_17530;lo_module_0_stmt_17529;lo_module_0_stmt_17531;lo_module_0_stmt_17517;lo_module_0_stmt_17518;lo_module_0_stmt_17538;lo_module_0_stmt_17539;lo_module_0_stmt_17541;lo_module_0_stmt_17519;lo_module_0_stmt_17576;lo_module_0_stmt_17540;lo_module_0_stmt_17542;lo_module_0_stmt_17543;lo_module_0_stmt_17577;lo_module_0_stmt_17568;lo_module_0_stmt_17569;lo_module_0_stmt_17570;lo_module_0_stmt_17571;lo_module_0_stmt_17572;lo_module_0_stmt_17573;lo_module_0_stmt_17574;lo_module_0_stmt_17535;lo_module_0_stmt_17575].
Definition positions : seq nat := [::17460;17515;17516;17524;17463;17461;17462;17464;17525;17527;17526;17528;17530;17529;17531;17517;17518;17538;17539;17541;17519;17576;17540;17542;17543;17577;17568;17569;17570;17571;17572;17573;17574;17535;17575].
Definition required : seq (VarOrder.T * nat) := [::(80788%num,1);(80819%num,1);(80999%num,1);(81003%num,1);(81001%num,1);(76119%num,1);(80852%num,1);(80781%num,1);(80973%num,1);(80972%num,39);(80789%num,39);(76111%num,39);(76480%num,39);(8406%num,39);(80782%num,39)].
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
End CSRPortIFUBranchTypes.
