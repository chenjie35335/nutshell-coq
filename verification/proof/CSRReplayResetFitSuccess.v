From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalExpr.
From NutProof Require NutCoreModel CSRReplayResetPayloads SettlementActionTransport.
Module CSRReplayResetFitSuccess.
Local Opaque NutCoreModel.lo_module_0_stmts.
Theorem actual_reset_fit choices phase path known store types :
 LoFormalExpr.LoFormalExpr.well_formed_choices choices ->
 (forall r, List.In (@Sreg VarOrder.T r) NutCoreModel.lo_module_0_stmts -> Store.acc (clock r) store = [::true]) ->
 (forall r condition body, List.In (@Sreg VarOrder.T r) NutCoreModel.lo_module_0_stmts -> reset r = Rst condition body -> LoCircuit.LoCircuit.ready condition known = true /\ LoCircuit.LoCircuit.ready body known = true) ->
 forall ss initial, List.incl ss NutCoreModel.lo_module_0_stmts -> exists final,
 LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase path ss known store types initial = Some final.
Proof.
 intros Well Clocks Ready. induction ss as [|st tail IH]; intros initial Included.
 - exists initial. reflexivity.
 - have Rest : List.incl tail NutCoreModel.lo_module_0_stmts.
   { intros x Member. apply Included. right. exact Member. }
   have Member:=Included st (or_introl Logic.eq_refl).
   destruct st as [|id typ|r|mem|inst|sink body|sink body|sink|c a b|c cond code];
    cbn [LoFormalCircuit.LoFormalCircuit.reset_and_fit]; try exact (IH initial Rest).
   rewrite (Clocks r Member) eqxx.
   case Reset:(reset r)=>[|condition body].
   + exact (IH _ Rest).
   + have [ConditionReady BodyReady]:=Ready r condition body Member Reset.
     have [ConditionPayload BodyPayload]:=CSRReplayResetPayloads.CSRReplayResetPayloads.actual_reset_explicit r condition body types Member Reset.
     rewrite ConditionReady BodyReady.
     have [condition_word Condition]:=SettlementActionTransport.SettlementActionTransport.expression_total choices phase path (LoFormalExpr.LoFormalExpr.RegisterResetCondition (rid r)) condition types store Well ConditionPayload.
     rewrite Condition. case Zero:(is_zero condition_word).
     * exact (IH _ Rest).
     * have [word Value]:=SettlementActionTransport.SettlementActionTransport.expression_total choices phase path (LoFormalExpr.LoFormalExpr.RegisterResetValue (rid r)) body types store Well BodyPayload.
       rewrite Value. exact (IH _ Rest).
Qed.
Print Assumptions actual_reset_fit.
End CSRReplayResetFitSuccess.
