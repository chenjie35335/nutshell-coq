From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require X0ConnectionEquations.
Module CSRReplayWriteClockGuard.
Definition enable_body (guard : VarOrder.T) := @Emux VarOrder.T (@Eref VarOrder.T guard) (@Econst VarOrder.T (Fuint 1) [::true]) (@Econst VarOrder.T (Fuint 1) [::false]).
Definition clock_body (guard parent : VarOrder.T) := @Evalidif VarOrder.T (@Eref VarOrder.T guard) (@Eref VarOrder.T parent).
Lemma reference_value choices phase path types store sink source :
 X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase path types store sink (@Eref VarOrder.T source) ->
 Store.acc sink store = LoCircuit.LoCircuit.fit (TE.vtyp sink types) (Store.acc source store).
Proof.
 intros [word [Value Equal]]. cbn [LoFormalExpr.LoFormalExpr.formal_value] in Value. injection Value as Word. subst word. exact Equal.
Qed.
Theorem enabled_clock choices phase path types store guard en_node clk_node parent en_port clk_port :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path types store en_node (enable_body guard) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path types store clk_node (clock_body guard parent) ->
 X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase path types store en_port (@Eref VarOrder.T en_node) ->
 X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase path types store clk_port (@Eref VarOrder.T clk_node) ->
 TE.vtyp en_port types = Fuint 1 -> TE.vtyp clk_port types = Fclock -> TE.vtyp parent types = Fclock ->
 Store.acc parent store = [::true] -> Store.acc en_port store = [::true] -> Store.acc clk_port store = [::true].
Proof.
 intros [_ [enable_word [Enable EnableStore]]] [_ [clock_word [Clock ClockStore]]] EnablePort ClockPort EnableType ClockType ParentType Parent Enabled.
 have PortEnable:=reference_value choices phase path types store en_port en_node EnablePort.
 have PortClock:=reference_value choices phase path types store clk_port clk_node ClockPort.
 cbn [enable_body LoFormalExpr.LoFormalExpr.formal_value] in Enable.
 case Zero:(is_zero (Store.acc guard store)) in Enable.
 - injection Enable as Word. subst enable_word.
   cbn [enable_body LoFirrtl.type_of_fexpr] in EnableStore.
   rewrite PortEnable EnableType EnableStore in Enabled. rewrite Zero in Enabled. cbn in Enabled. discriminate.
 - change (LoFormalExpr.LoFormalExpr.formal_value choices phase path (LoFormalExpr.LoFormalExpr.NodeBody clk_node) (clock_body guard parent) store types = Some clock_word) in Clock.
   unfold clock_body, LoFormalExpr.LoFormalExpr.formal_value in Clock. cbn [LoFormalExpr.LoFormalExpr.formal_value_at] in Clock. rewrite Zero in Clock.
   injection Clock as Word. subst clock_word.
   cbn [clock_body LoFirrtl.type_of_fexpr] in ClockStore.
   rewrite PortClock ClockType ClockStore ParentType Parent. reflexivity.
Qed.
Print Assumptions enabled_clock.
End CSRReplayWriteClockGuard.
