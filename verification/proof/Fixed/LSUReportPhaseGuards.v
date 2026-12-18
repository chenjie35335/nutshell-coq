From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution LSUResponseTransition LSUResponsePredecessor LSUResponseStateCone LSUResponseOutput.
From NutFixed Require Import LSUNormalCompletion LSUResponseRegister.
From NutFixed Require Import LSUCompletionSeparation LoadReportPipelineMath.
Module LSUReportPhaseGuards.
Import ActualFlatEdgeView ActualRegisterLane.
Definition partial s:=Store.acc 80458%num s == [::true;true].
Definition normal s:=((Store.acc 80464%num s == [::false]) && (Store.acc 80187%num s == [::false]) &&
 (Store.acc 80186%num s == [::false]) && (Store.acc 80472%num s == [::true])).
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem waiting choices init start xs p0 p1 previous input state next_input next_state
 (v:edge_view choices p0 previous input state)(w:edge_view choices p1 state next_input next_state):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 80458%num(lane_store w)=[::false;true] ->
 partial(lane_store w)=false /\ normal(lane_store v)=false.
Proof.
 move=> Init Trace State. split.
 - unfold partial. rewrite State. reflexivity.
 - case E:(normal(lane_store v));last reflexivity.
   have Condition:normal(lane_store v) by rewrite E.
   unfold normal in Condition. move/andP:Condition=>[X D].
   move/andP:X=>[Y S]. move/andP:Y=>[P L].
   move/eqP:P=>PF. move/eqP:L=>LMA. move/eqP:S=>SMA. move/eqP:D=>Done.
   have Bad:=LSUCompletionSeparation.LSUCompletionSeparation.no_wait_after choices init start xs p0 p1 previous input state next_input next_state v w Init Trace PF LMA SMA Done.
   exfalso. exact(Bad State).
Qed.
Theorem partial_clears choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->partial(lane_store view)=true ->
 Store.acc 80458%num(LoCircuit.LoCircuit.next_registers(view_state view))=zeros 2.
Proof.
 move=> Init Trace /eqP Part.
 have[finish[enable[valid[reqready[ready[reqvalid[pf[narrow[a[b[Front Next]]]]]]]]]]]:=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs phase previous sample states view Init Trace.
 have State:=LSUResponsePredecessor.LSUResponsePredecessor.frontier_value _ _ _ 80458%num(Fuint 2)[::a;b]Front
 ltac:(unfold LSUResponseStateCone.LSUResponseStateCone.frontier; do 8 right; by left).
 change(Store.acc 80458%num(lane_store view)=[::true;true])in Part.
 rewrite Part in State. injection State as A B. subst a b.
 rewrite Next. case:(is_zero(Store.acc 80175%num(lane_store view)));reflexivity.
Qed.
Theorem no_partial_after_partial choices init start xs p0 p1 previous input state next_input next_state
 (v:edge_view choices p0 previous input state)(w:edge_view choices p1 state next_input next_state):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->partial(lane_store v)=true ->partial(lane_store w)=false.
Proof.
 move=> Init Trace Part.
 have Zero:=partial_clears choices init start xs p0 previous input state v Init Trace Part.
 unfold partial. rewrite(LSUResponseRegister.LSUResponseRegister.current_carry w _ (view_root v))Zero.
 reflexivity.
Qed.
Theorem normal_clears choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->normal(lane_store view)=true ->
 Store.acc 80458%num(LoCircuit.LoCircuit.next_registers(view_state view))=zeros 2.
Proof.
 move=> Init Trace /andP[X D]. move/andP:X=>[Y S]. move/andP:Y=>[P L].
 move/eqP:P=>PF. move/eqP:L=>LMA. move/eqP:S=>SMA. move/eqP:D=>Done.
 exact(LSUNormalCompletion.LSUNormalCompletion.clears choices init start xs phase previous sample states view Init Trace PF LMA SMA Done).
Qed.
Theorem normal_state choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->normal(lane_store view)=true ->
 Store.acc 80458%num(lane_store view)=[::false;true] \/ Store.acc 80458%num(lane_store view)=[::true;true].
Proof.
 move=> Init Trace /andP[X D]. move/andP:X=>[Y S]. move/andP:Y=>[P L].
 move/eqP:P=>PF. move/eqP:L=>LMA. move/eqP:S=>SMA. move/eqP:D=>Done.
 have[finish[enable[valid[reqready[ready[reqvalid[pf[narrow[a[b[Front Next]]]]]]]]]]]:=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs phase previous sample states view Init Trace.
 have Part:=LSUResponsePredecessor.LSUResponsePredecessor.frontier_value _ _ _ 80519%num(Fuint 1)[::narrow]Front
 ltac:(unfold LSUResponseStateCone.LSUResponseStateCone.frontier; do 7 right; by left).
 have State:=LSUResponseOutput.LSUResponseOutput.normal choices init start xs phase previous sample states view narrow Init Trace PF LMA SMA Part Done.
 destruct narrow;[right;exact State|left;exact(proj2(proj2 State))].
Qed.
Theorem normal_separates choices init start xs ys p0 p1 previous input state next_input next_state
 (v:edge_view choices p0 previous input state)(w:edge_view choices p1 state next_input next_state):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->ProtocolRun.execute choices start ys state ->
 normal(lane_store v)=true ->partial(lane_store w)=false /\ normal(lane_store w)=false.
Proof.
 move=> Init Before Current Live.
 have Zero:=normal_clears choices init start xs p0 previous input state v Init Before Live.
 have State:Store.acc 80458%num(lane_store w)=zeros 2.
 { rewrite(LSUResponseRegister.LSUResponseRegister.current_carry w _ (view_root v)). exact Zero. }
 split;first by rewrite /partial State.
 case E:(normal(lane_store w));last reflexivity.
 have Bad:=normal_state choices init start ys p1 state next_input next_state w Init Current E.
 case:Bad;rewrite State;discriminate.
Qed.
Theorem no_partial_two_after_normal choices init start xs ys p0 p1 p2 previous input state next_input next_state last_input last_state
 (v:edge_view choices p0 previous input state)(w:edge_view choices p1 state next_input next_state)
 (u:edge_view choices p2 next_state last_input last_state):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->ProtocolRun.execute choices start ys state ->
 normal(lane_store v)=true ->partial(lane_store u)=false.
Proof.
 move=> Init Before Current Live.
 have Zero:=normal_clears choices init start xs p0 previous input state v Init Before Live.
 have State:Store.acc 80458%num(lane_store w)=zeros 2.
 { rewrite(LSUResponseRegister.LSUResponseRegister.current_carry w _ (view_root v)). exact Zero. }
 case E:(partial(lane_store u));last reflexivity.
 have Part:Store.acc 80458%num(lane_store u)=[::true;true] by move/eqP:E.
 have Next:Store.acc 80458%num(LoCircuit.LoCircuit.next_registers(view_state w))=[::true;true].
 { rewrite -(LSUResponseRegister.LSUResponseRegister.current_carry u _ (view_root w)). exact Part. }
 have[Wait _]:=LSUResponsePredecessor.LSUResponsePredecessor.actual choices init start ys p1 state next_input next_state w Init Current Next.
 rewrite State in Wait. discriminate Wait.
Qed.
Lemma masked_onehot a b c ra rb rc:
 (b=true ->a=false) ->(c=true ->a=false /\ b=false) ->
 LoadReportPipelineMath.LoadReportPipelineMath.onehot(a && ra)(b && rb)(c && rc).
Proof.
 destruct a,b,c,ra,rb,rc;
 unfold LoadReportPipelineMath.LoadReportPipelineMath.onehot; simpl; intuition discriminate.
Qed.
Theorem phases_disjoint read_partial read_pending read_retiring choices init start xs ys zs p0 p1 p2 previous input state next_input next_state last_input last_state
 (v:edge_view choices p0 previous input state)(w:edge_view choices p1 state next_input next_state)
 (u:edge_view choices p2 next_state last_input last_state):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->ProtocolRun.execute choices start ys state ->
 ProtocolRun.execute choices start zs next_state ->
 LoadReportPipelineMath.LoadReportPipelineMath.onehot
 (partial(lane_store u) && read_partial)(normal(lane_store w) && read_pending)(normal(lane_store v) && read_retiring).
Proof.
 move=> Init Before Current After. apply masked_onehot.
 - move=> Live.
   exact(proj1(normal_separates choices init start ys zs p1 p2 state next_input next_state last_input last_state w u Init Current After Live)).
 - move=> Live. split.
   + exact(no_partial_two_after_normal choices init start xs ys p0 p1 p2 previous input state next_input next_state last_input last_state v w u Init Before Current Live).
   + exact(proj2(normal_separates choices init start xs ys p0 p1 previous input state next_input next_state v w Init Before Current Live)).
Qed.
Print Assumptions waiting.
Print Assumptions partial_clears.
Print Assumptions no_partial_after_partial.
Print Assumptions normal_clears.
Print Assumptions normal_state.
Print Assumptions normal_separates.
Print Assumptions no_partial_two_after_normal.
Print Assumptions phases_disjoint.
End LSUReportPhaseGuards.
