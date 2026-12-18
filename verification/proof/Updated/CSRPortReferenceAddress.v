From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import CSRPortOwnerTypes CSRPortOwnerFlow DUTAdd64Cone CSRPortThreeView.
Module CSRPortReferenceAddress.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData.
Module Width := CSRPortOwnerTypes.CSRPortOwnerTypes.
Module Flow := CSRPortOwnerFlow.CSRPortOwnerFlow.
Definition positions : seq nat := [::32807;32806;32805;32804;32803;32802;32801;32800;32794;32795;32796;32797;32798;32799;27381;27380;27379;27378;27377;27376;27375;27374;27373;26615;26614;26613;26612;26611;26610;26609;26608;26607;26476;26479;26482;26485;26488;26491;26494;26619;26623;26627;26631;26635;26639;26643].
Definition statements : seq C.stmt := [::lo_module_0_stmt_32807;lo_module_0_stmt_32806;lo_module_0_stmt_32805;lo_module_0_stmt_32804;lo_module_0_stmt_32803;lo_module_0_stmt_32802;lo_module_0_stmt_32801;lo_module_0_stmt_32800;lo_module_0_stmt_32794;lo_module_0_stmt_32795;lo_module_0_stmt_32796;lo_module_0_stmt_32797;lo_module_0_stmt_32798;lo_module_0_stmt_32799;lo_module_0_stmt_27381;lo_module_0_stmt_27380;lo_module_0_stmt_27379;lo_module_0_stmt_27378;lo_module_0_stmt_27377;lo_module_0_stmt_27376;lo_module_0_stmt_27375;lo_module_0_stmt_27374;lo_module_0_stmt_27373;lo_module_0_stmt_26615;lo_module_0_stmt_26614;lo_module_0_stmt_26613;lo_module_0_stmt_26612;lo_module_0_stmt_26611;lo_module_0_stmt_26610;lo_module_0_stmt_26609;lo_module_0_stmt_26608;lo_module_0_stmt_26607;lo_module_0_stmt_26476;lo_module_0_stmt_26479;lo_module_0_stmt_26482;lo_module_0_stmt_26485;lo_module_0_stmt_26488;lo_module_0_stmt_26491;lo_module_0_stmt_26494;lo_module_0_stmt_26619;lo_module_0_stmt_26623;lo_module_0_stmt_26627;lo_module_0_stmt_26631;lo_module_0_stmt_26635;lo_module_0_stmt_26639;lo_module_0_stmt_26643].
Lemma locations : CheckerWiring.select positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Definition decoded (s:Store.t) := active s (19553%num) || (active s (21887%num) || (active s (24051%num) || (active s (26247%num) || (active s (28418%num) || (active s (30588%num)))))).
Definition address (word:bits) := extract 31 20 word.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Local Notation part := (Flow.portion s).
Lemma reference : active s 11610%num = true -> decoded s = true ->
 Store.acc 19671%num s = address (Store.acc 19145%num s).
Proof.
 move=> Live Dec.
 have T70129 := Width.widths snap (70129%num) 12 Logic.eq_refl.
 have T70130 := Width.widths snap (70130%num) 12 Logic.eq_refl.
 have T70131 := Width.widths snap (70131%num) 12 Logic.eq_refl.
 have T70132 := Width.widths snap (70132%num) 12 Logic.eq_refl.
 have T70133 := Width.widths snap (70133%num) 12 Logic.eq_refl.
 have T70134 := Width.widths snap (70134%num) 12 Logic.eq_refl.
 have T70135 := Width.widths snap (70135%num) 12 Logic.eq_refl.
 have T70136 := Width.widths snap (70136%num) 12 Logic.eq_refl.
 have T70137 := Width.widths snap (70137%num) 12 Logic.eq_refl.
 have T70138 := Width.widths snap (70138%num) 12 Logic.eq_refl.
 have T70139 := Width.widths snap (70139%num) 12 Logic.eq_refl.
 have T70140 := Width.widths snap (70140%num) 12 Logic.eq_refl.
 have T70141 := Width.widths snap (70141%num) 12 Logic.eq_refl.
 have T74827 := Width.widths snap (74827%num) 64 Logic.eq_refl.
 have T74828 := Width.widths snap (74828%num) 64 Logic.eq_refl.
 have T74829 := Width.widths snap (74829%num) 64 Logic.eq_refl.
 have T74830 := Width.widths snap (74830%num) 64 Logic.eq_refl.
 have T74831 := Width.widths snap (74831%num) 64 Logic.eq_refl.
 have T74832 := Width.widths snap (74832%num) 64 Logic.eq_refl.
 have T74833 := Width.widths snap (74833%num) 64 Logic.eq_refl.
 have T74834 := Width.widths snap (74834%num) 64 Logic.eq_refl.
 have T74835 := Width.widths snap (74835%num) 64 Logic.eq_refl.
 have T74836 := Width.widths snap (74836%num) 64 Logic.eq_refl.
 have T74837 := Width.widths snap (74837%num) 64 Logic.eq_refl.
 have T74838 := Width.widths snap (74838%num) 64 Logic.eq_refl.
 have T74839 := Width.widths snap (74839%num) 64 Logic.eq_refl.
 have T74840 := Width.widths snap (74840%num) 64 Logic.eq_refl.
 have T74841 := Width.widths snap (74841%num) 64 Logic.eq_refl.
 have T74842 := Width.widths snap (74842%num) 64 Logic.eq_refl.
 have T74998 := Width.widths snap (74998%num) 12 Logic.eq_refl.
 have T75509 := Width.widths snap (75509%num) 52 Logic.eq_refl.
 have T75512 := Width.widths snap (75512%num) 52 Logic.eq_refl.
 have T75515 := Width.widths snap (75515%num) 52 Logic.eq_refl.
 have T75518 := Width.widths snap (75518%num) 52 Logic.eq_refl.
 have T75521 := Width.widths snap (75521%num) 52 Logic.eq_refl.
 have T75524 := Width.widths snap (75524%num) 52 Logic.eq_refl.
 have T75527 := Width.widths snap (75527%num) 52 Logic.eq_refl.
 have T75530 := Width.widths snap (75530%num) 12 Logic.eq_refl.
 have T75531 := Width.widths snap (75531%num) 12 Logic.eq_refl.
 have T75532 := Width.widths snap (75532%num) 12 Logic.eq_refl.
 have T75533 := Width.widths snap (75533%num) 12 Logic.eq_refl.
 have T75534 := Width.widths snap (75534%num) 12 Logic.eq_refl.
 have T75535 := Width.widths snap (75535%num) 12 Logic.eq_refl.
 have T75536 := Width.widths snap (75536%num) 12 Logic.eq_refl.
 have T75537 := Width.widths snap (75537%num) 12 Logic.eq_refl.
 have T75538 := Width.widths snap (75538%num) 12 Logic.eq_refl.
 have T75539 := Width.widths snap (75539%num) 12 Logic.eq_refl.
 have T75540 := Width.widths snap (75540%num) 12 Logic.eq_refl.
 have T75541 := Width.widths snap (75541%num) 12 Logic.eq_refl.
 have T75542 := Width.widths snap (75542%num) 12 Logic.eq_refl.
 have T75543 := Width.widths snap (75543%num) 12 Logic.eq_refl.
 have T75544 := Width.widths snap (75544%num) 12 Logic.eq_refl.
 have T75545 := Width.widths snap (75545%num) 12 Logic.eq_refl.
 have E19671 := S.nodes snap _ _ (member lo_module_0_stmt_32807 ltac:(by left)).
 have E70129 := S.nodes snap _ _ (member lo_module_0_stmt_32806 ltac:(do 1 right;by left)).
 have E70130 := S.nodes snap _ _ (member lo_module_0_stmt_32805 ltac:(do 2 right;by left)).
 have E70131 := S.nodes snap _ _ (member lo_module_0_stmt_32804 ltac:(do 3 right;by left)).
 have E70133 := S.nodes snap _ _ (member lo_module_0_stmt_32803 ltac:(do 4 right;by left)).
 have E70135 := S.nodes snap _ _ (member lo_module_0_stmt_32802 ltac:(do 5 right;by left)).
 have E70137 := S.nodes snap _ _ (member lo_module_0_stmt_32801 ltac:(do 6 right;by left)).
 have E70139 := S.nodes snap _ _ (member lo_module_0_stmt_32800 ltac:(do 7 right;by left)).
 have E70132 := S.nodes snap _ _ (member lo_module_0_stmt_32794 ltac:(do 8 right;by left)).
 have E70134 := S.nodes snap _ _ (member lo_module_0_stmt_32795 ltac:(do 9 right;by left)).
 have E70136 := S.nodes snap _ _ (member lo_module_0_stmt_32796 ltac:(do 10 right;by left)).
 have E70138 := S.nodes snap _ _ (member lo_module_0_stmt_32797 ltac:(do 11 right;by left)).
 have E70140 := S.nodes snap _ _ (member lo_module_0_stmt_32798 ltac:(do 12 right;by left)).
 have E70141 := S.nodes snap _ _ (member lo_module_0_stmt_32799 ltac:(do 13 right;by left)).
 have E52564 := S.nodes snap _ _ (member lo_module_0_stmt_27381 ltac:(do 14 right;by left)).
 have E74827 := S.nodes snap _ _ (member lo_module_0_stmt_27380 ltac:(do 15 right;by left)).
 have E74828 := S.nodes snap _ _ (member lo_module_0_stmt_27379 ltac:(do 16 right;by left)).
 have E74829 := S.nodes snap _ _ (member lo_module_0_stmt_27378 ltac:(do 17 right;by left)).
 have E74831 := S.nodes snap _ _ (member lo_module_0_stmt_27377 ltac:(do 18 right;by left)).
 have E74833 := S.nodes snap _ _ (member lo_module_0_stmt_27376 ltac:(do 19 right;by left)).
 have E74835 := S.nodes snap _ _ (member lo_module_0_stmt_27375 ltac:(do 20 right;by left)).
 have E74837 := S.nodes snap _ _ (member lo_module_0_stmt_27374 ltac:(do 21 right;by left)).
 have E74839 := S.nodes snap _ _ (member lo_module_0_stmt_27373 ltac:(do 22 right;by left)).
 have E74998 := S.nodes snap _ _ (member lo_module_0_stmt_26615 ltac:(do 23 right;by left)).
 have E75530 := S.nodes snap _ _ (member lo_module_0_stmt_26614 ltac:(do 24 right;by left)).
 have E75531 := S.nodes snap _ _ (member lo_module_0_stmt_26613 ltac:(do 25 right;by left)).
 have E75532 := S.nodes snap _ _ (member lo_module_0_stmt_26612 ltac:(do 26 right;by left)).
 have E75534 := S.nodes snap _ _ (member lo_module_0_stmt_26611 ltac:(do 27 right;by left)).
 have E75536 := S.nodes snap _ _ (member lo_module_0_stmt_26610 ltac:(do 28 right;by left)).
 have E75538 := S.nodes snap _ _ (member lo_module_0_stmt_26609 ltac:(do 29 right;by left)).
 have E75540 := S.nodes snap _ _ (member lo_module_0_stmt_26608 ltac:(do 30 right;by left)).
 have E75542 := S.nodes snap _ _ (member lo_module_0_stmt_26607 ltac:(do 31 right;by left)).
 have E75533 := S.nodes snap _ _ (member lo_module_0_stmt_26476 ltac:(do 32 right;by left)).
 have E75535 := S.nodes snap _ _ (member lo_module_0_stmt_26479 ltac:(do 33 right;by left)).
 have E75537 := S.nodes snap _ _ (member lo_module_0_stmt_26482 ltac:(do 34 right;by left)).
 have E75539 := S.nodes snap _ _ (member lo_module_0_stmt_26485 ltac:(do 35 right;by left)).
 have E75541 := S.nodes snap _ _ (member lo_module_0_stmt_26488 ltac:(do 36 right;by left)).
 have E75543 := S.nodes snap _ _ (member lo_module_0_stmt_26491 ltac:(do 37 right;by left)).
 have E75545 := S.nodes snap _ _ (member lo_module_0_stmt_26494 ltac:(do 38 right;by left)).
 have E74830 := S.nodes snap _ _ (member lo_module_0_stmt_26619 ltac:(do 39 right;by left)).
 have E74832 := S.nodes snap _ _ (member lo_module_0_stmt_26623 ltac:(do 40 right;by left)).
 have E74834 := S.nodes snap _ _ (member lo_module_0_stmt_26627 ltac:(do 41 right;by left)).
 have E74836 := S.nodes snap _ _ (member lo_module_0_stmt_26631 ltac:(do 42 right;by left)).
 have E74838 := S.nodes snap _ _ (member lo_module_0_stmt_26635 ltac:(do 43 right;by left)).
 have E74840 := S.nodes snap _ _ (member lo_module_0_stmt_26639 ltac:(do 44 right;by left)).
 have E74842 := S.nodes snap _ _ (member lo_module_0_stmt_26643 ltac:(do 45 right;by left)).
 have Z19671 := Flow.link _ _ _ _ _ _ _ E19671 T70129.
 have Z70129 := Flow.accept _ _ _ _ _ _ _ _ _ E70129 T70130 Logic.eq_refl Live.
 have Z70130 := Flow.select _ _ _ _ _ _ _ _ _ E70130 T70132 T70131 Logic.eq_refl.
 have Z70131 := Flow.select _ _ _ _ _ _ _ _ _ E70131 T70134 T70133 Logic.eq_refl.
 have Z70133 := Flow.select _ _ _ _ _ _ _ _ _ E70133 T70136 T70135 Logic.eq_refl.
 have Z70135 := Flow.select _ _ _ _ _ _ _ _ _ E70135 T70138 T70137 Logic.eq_refl.
 have Z70137 := Flow.select _ _ _ _ _ _ _ _ _ E70137 T70140 T70139 Logic.eq_refl.
 have Z70139 := Flow.accept _ _ _ _ _ _ _ _ _ E70139 T70141 Logic.eq_refl.
 have Z70132 := Flow.slice _ _ _ _ _ _ _ _ E70132.
 have Z70134 := Flow.slice _ _ _ _ _ _ _ _ E70134.
 have Z70136 := Flow.slice _ _ _ _ _ _ _ _ E70136.
 have Z70138 := Flow.slice _ _ _ _ _ _ _ _ E70138.
 have Z70140 := Flow.slice _ _ _ _ _ _ _ _ E70140.
 have Z70141 := Flow.slice _ _ _ _ _ _ _ _ E70141.
 have Z52564 := Flow.link _ _ _ _ _ _ _ E52564 T74827.
 have Z74827 := Flow.accept _ _ _ _ _ _ _ _ _ E74827 T74828 Logic.eq_refl Live.
 have Z74828 := Flow.select _ _ _ _ _ _ _ _ _ E74828 T74830 T74829 Logic.eq_refl.
 have Z74829 := Flow.select _ _ _ _ _ _ _ _ _ E74829 T74832 T74831 Logic.eq_refl.
 have Z74831 := Flow.select _ _ _ _ _ _ _ _ _ E74831 T74834 T74833 Logic.eq_refl.
 have Z74833 := Flow.select _ _ _ _ _ _ _ _ _ E74833 T74836 T74835 Logic.eq_refl.
 have Z74835 := Flow.select _ _ _ _ _ _ _ _ _ E74835 T74838 T74837 Logic.eq_refl.
 have Z74837 := Flow.select _ _ _ _ _ _ _ _ _ E74837 T74840 T74839 Logic.eq_refl.
 have Z74839 := Flow.select _ _ _ _ _ _ _ _ _ E74839 T74842 T74841 Logic.eq_refl.
 have Z74998 := Flow.link _ _ _ _ _ _ _ E74998 T75530.
 have Z75530 := Flow.accept _ _ _ _ _ _ _ _ _ E75530 T75531 Logic.eq_refl Live.
 have Z75531 := Flow.select _ _ _ _ _ _ _ _ _ E75531 T75533 T75532 Logic.eq_refl.
 have Z75532 := Flow.select _ _ _ _ _ _ _ _ _ E75532 T75535 T75534 Logic.eq_refl.
 have Z75534 := Flow.select _ _ _ _ _ _ _ _ _ E75534 T75537 T75536 Logic.eq_refl.
 have Z75536 := Flow.select _ _ _ _ _ _ _ _ _ E75536 T75539 T75538 Logic.eq_refl.
 have Z75538 := Flow.select _ _ _ _ _ _ _ _ _ E75538 T75541 T75540 Logic.eq_refl.
 have Z75540 := Flow.select _ _ _ _ _ _ _ _ _ E75540 T75543 T75542 Logic.eq_refl.
 have Z75542 := Flow.select _ _ _ _ _ _ _ _ _ E75542 T75545 T75544 Logic.eq_refl.
 have Z75533 := Flow.slice _ _ _ _ _ _ _ _ E75533.
 have Z75535 := Flow.slice _ _ _ _ _ _ _ _ E75535.
 have Z75537 := Flow.slice _ _ _ _ _ _ _ _ E75537.
 have Z75539 := Flow.slice _ _ _ _ _ _ _ _ E75539.
 have Z75541 := Flow.slice _ _ _ _ _ _ _ _ E75541.
 have Z75543 := Flow.slice _ _ _ _ _ _ _ _ E75543.
 have Z75545 := Flow.slice _ _ _ _ _ _ _ _ E75545.
 have A : Store.acc 74998%num s = address (Store.acc 19145%num s).
 { rewrite Z74998 dut_fit_uint_low. change (part 75530%num = extract 31 20 (Store.acc 19145%num s)).
 rewrite Z75530 Z75531 Z75532 Z75534 Z75536 Z75538 Z75540 Z75542.
 rewrite /Flow.portion Z75533 Z75535 Z75537 Z75539 Z75541 Z75543 Z75545 (Flow.fitted _ (size_extract 31 20 (Store.acc 19145%num s))).
 move: Dec. rewrite /decoded.
 case:(active s (19546%num)); first by move=> _.
 case:(active s (19553%num)); first by move=> _.
 case:(active s (21887%num)); first by move=> _.
 case:(active s (24051%num)); first by move=> _.
 case:(active s (26247%num)); first by move=> _.
 case:(active s (28418%num)); first by move=> _.
 case:(active s (30588%num)); first by move=> _.
 discriminate.
 }
 have Len : size (Store.acc 74998%num s) = 12 by rewrite A /address size_extract.
 have Z74830 := Flow.combine _ _ _ _ _ _ _ E74830 T75527 T74998 Len.
 have Z74832 := Flow.combine _ _ _ _ _ _ _ E74832 T75524 T74998 Len.
 have Z74834 := Flow.combine _ _ _ _ _ _ _ E74834 T75521 T74998 Len.
 have Z74836 := Flow.combine _ _ _ _ _ _ _ E74836 T75518 T74998 Len.
 have Z74838 := Flow.combine _ _ _ _ _ _ _ E74838 T75515 T74998 Len.
 have Z74840 := Flow.combine _ _ _ _ _ _ _ E74840 T75512 T74998 Len.
 have Z74842 := Flow.combine _ _ _ _ _ _ _ E74842 T75509 T74998 Len.
 have B : part 52564%num = address (Store.acc 19145%num s).
 { rewrite /Flow.portion Z52564 (Flow.narrow 64 _ Logic.eq_refl).
   change (part 74827%num = address (Store.acc 19145%num s)).
   rewrite Z74827 Z74828 Z74829 Z74831 Z74833 Z74835 Z74837 Z74839.
   rewrite Z74830 Z74832 Z74834 Z74836 Z74838 Z74840 Z74842 A.
 move: Dec. rewrite /decoded.
 case:(active s (19546%num)); first by move=> _.
 case:(active s (19553%num)); first by move=> _.
 case:(active s (21887%num)); first by move=> _.
 case:(active s (24051%num)); first by move=> _.
 case:(active s (26247%num)); first by move=> _.
 case:(active s (28418%num)); first by move=> _.
 case:(active s (30588%num)); first by move=> _.
 discriminate.
 }
 rewrite Z19671 dut_fit_uint_low. change (part 70129%num = address (Store.acc 19145%num s)).
 rewrite Z70129 Z70130 Z70131 Z70133 Z70135 Z70137.
 have L (i:VarOrder.T) : Store.acc i s = extract 11 0 (Store.acc 52564%num s) ->
   part i = address (Store.acc 19145%num s).
 { move=> H. rewrite /Flow.portion H Flow.bottom. change (low 12 (low 12 (Store.acc 52564%num s)) = address (Store.acc 19145%num s)).
   rewrite low_low //; exact B. }
 rewrite (L _ Z70132) (L _ Z70134) (L _ Z70136) (L _ Z70138) (L _ Z70140).
 move: Dec. rewrite /decoded.
 case:(active s (19553%num)); first by move=> _.
 case:(active s (21887%num)); first by move=> _.
 case:(active s (24051%num)); first by move=> _.
 case:(active s (26247%num)); first by move=> _.
 case:(active s (28418%num)); first by move=> _.
 change (active s 30588%num = true -> part 70139%num = address (Store.acc 19145%num s)). move=> Last.
 rewrite (Z70139 Last). exact (L _ Z70141).
Qed.
End Snapshot.
Print Assumptions reference.
End CSRPortReferenceAddress.
