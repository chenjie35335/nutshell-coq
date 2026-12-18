From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 LSUResponseTransition LSUResponseStateCone LSUResponsePredecessor LSURequestCapture.
From NutFixed Require Import RFPortJointTokenLaw RFPortJointTokenEquation.
From NutFixed Require Import RFPortJointExitLaw RFPortJointExitPins RFPortJointExitFresh
 RFPortJointTokenHistory RFPortJointExitState PCPortRegisters.
Module RFJointExitExact.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointTokenLaw RFJointExitLaw RFJointExitState.
Lemma equal (a b:bool):[::a]=[::b] -> a=b.
Proof. move=> H. by injection H. Qed.
Lemma high a (b:bool):a=[::b] -> b=true -> a=[::true].
Proof. move=> -> ->. reflexivity. Qed.
Lemma reset (p:Prop):~p -> tracked p false false (zeros 2).
Proof. move=> Bad. split;first by move=> H;case:(Bad H). by split;discriminate. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition guard s:= Store.acc 3566%num s=[::true] -> Store.acc 3542%num s=[::false] ->
 Store.acc 80458%num s=[::true;false] ->
 Store.acc 4936%num s=[::false] -> Store.acc 4953%num s=[::true] ->
 Store.acc 80464%num s=[::false].
Theorem advance choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 from_cpu (lane_store view) ->
 retained (lane_store view) (C.next_registers (view_state view)) ->
 guard (lane_store view) ->
 coherent (lane_store view) ->
 coherent (C.next_registers (view_state view)).
Proof.
 move=> Init Exec Resp Carry Page [buf [mark [T [M Prior]]]].
 have [finish [enable [valid [reqready [ready [reqvalid [pf [partial [a [b [Front Step]]]]]]]]]]] :=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs phase previous sample states view Init Exec.
 have Valid:Store.acc 80196%num (lane_store view)=[::reqvalid].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have Ready:Store.acc 80162%num (lane_store view)=[::reqready].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have Enabled:Store.acc 80157%num (lane_store view)=[::enable].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have Done:Store.acc 80154%num (lane_store view)=[::finish].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have Curr:Store.acc 80458%num (lane_store view)=[::a;b].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have DR:Store.acc 80190%num (lane_store view)=[::ready].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have DV:Store.acc 80161%num (lane_store view)=[::valid].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have P:Store.acc 80464%num (lane_store view)=[::pf].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have [z [out [f [R0 [Cache [Link [Out [Fin [Buf Mark]]]]]]]]]:=RFJointExitPins.pins view _ _ _ _ _ T M Valid Ready Enabled.
 have Z:reqvalid=true -> [::a;b]=[::false;false].
 { move=> Req. rewrite Req in Valid.
   have [_ [_ [_ S0]]]:=LSURequestCapture.LSURequestCapture.source choices init start xs phase previous sample states view Init Exec Valid.
   exact (Logic.eq_trans (Logic.eq_sym Curr) S0). }
 rewrite Curr in Prior.
 exists (is_zero (Store.acc 80175%num (lane_store view)) && (if ~~enable || z then out else buf)),
        (is_zero (Store.acc 80175%num (lane_store view)) && keep mark (~~enable || z) out).
 split;first exact Buf. split;first exact Mark.
 rewrite Step. case Low:(is_zero (Store.acc 80175%num (lane_store view))).
 - apply (move_phase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prior Z Link).
   + move=> O Clear. rewrite O in Out. rewrite Clear in M.
     have [Tok PF]:=RFJointExitFresh.active (PCPortRegisters.PCPortRegisters.snap view) Out.
     have [old [Root Prev]]:=RFJointTokenHistory.history choices init start Init xs previous Exec.
     have [a0 [b0 [X [Y L]]]]:=RFJointTokenHistory.current choices phase previous sample states view old Root Prev.
     rewrite X in Tok. have X1:a0=true by destruct a0;first done;discriminate.
     have State:=L X1 (equal _ _ (Logic.eq_trans (Logic.eq_sym Y) M)).
     split;first by rewrite -Curr.
     split.
     * apply (equal finish true). by rewrite -Done Fin O Clear.
     * apply (equal pf false). rewrite -P. case:PF=>[H|H];first exact H. exact (Page (Logic.eq_trans X (f_equal (fun b=> [::b]) X1)) M State (proj1 H) (proj2 H)).
   + move/andP=> [A B]. apply Resp. exact (conj (high _ _ DR A) (high _ _ DV B)).
   + move=> Next. have [_ [[A B]|[C0 D]]]:=Carry Next.
     * left. exact (conj (equal _ _ (Logic.eq_trans (Logic.eq_sym R0) A)) (equal _ _ (Logic.eq_trans (Logic.eq_sym Cache) B))).
     * right. split;first exact C0.
       case H:(ready && valid);last reflexivity. move/andP:H=>[A B].
       exfalso. apply D. exact (conj (high _ _ DR A) (high _ _ DV B)).
 - apply reset. move=> H. have [Bad _]:=Carry H. have Clash:=Logic.eq_trans (Logic.eq_sym Low) Bad. discriminate Clash.
Qed.
Print Assumptions advance.
End RFJointExitExact.
