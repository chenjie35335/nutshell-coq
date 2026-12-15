From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel ActualRegisterLane LoExpressionFacts.
From NutProof Require ReferenceTValCSRBindings ReferenceMemoryZeroWriteValues ReferenceFrontendIMCSRChoice FrontendIMInstructionDomain MisaNonCSRReferenceStep RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutProof Require IMNoExceptionExecutionDomain ReferenceMTValNormalBindings ReferenceJumpNoExceptionPC ReferenceBranchNoExceptionPC.
Module ReferenceMTValNormalZero.












Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp Store.acc.
Ltac member:=apply ReferenceMTValNormalBindings.ReferenceMTValNormalBindings.pending;cbn[ReferenceMTValNormalBindings.ReferenceMTValNormalBindings.statements List.In];tauto.


Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem normal_zero:
 is_zero(Store.acc 14716%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.reference_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 19917%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 18992%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 18066%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 17133%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 16207%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 15276%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 14808%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Old NoExc Reset C19917 C18992 C18066 C17133 C16207 C15276.
 have Z32894:is_zero(Store.acc 32894%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { refine(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32894%num 33018%num 33019%num 14716%num _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32894%num (@Emux VarOrder.T (@Eref VarOrder.T (33018%num)) (@Eref VarOrder.T (33019%num)) (@Eref VarOrder.T (14716%num)))ltac:(member))).
   case Active:(is_zero(Store.acc 33018%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first exact Old.
   have Success:=ReferenceJumpNoExceptionPC.ReferenceJumpNoExceptionPC.jal_success view Active NoExc Reset.
   exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 33019%num 33088%num 14716%num 33089%num ltac:(rewrite Success;exact Old)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 33019%num (@Emux VarOrder.T (@Eref VarOrder.T (33088%num)) (@Eref VarOrder.T (14716%num)) (@Eref VarOrder.T (33089%num)))ltac:(member))). }
 have Z32869:is_zero(Store.acc 32869%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { refine(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32869%num 32893%num 32895%num 32894%num _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32869%num (@Emux VarOrder.T (@Eref VarOrder.T (32893%num)) (@Eref VarOrder.T (32895%num)) (@Eref VarOrder.T (32894%num)))ltac:(member))).
   case Active:(is_zero(Store.acc 32893%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first exact Z32894.
   have Success:=ReferenceJumpNoExceptionPC.ReferenceJumpNoExceptionPC.jalr_success view Active NoExc Reset.
   exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32895%num 32968%num 32894%num 32969%num ltac:(rewrite Success;exact Z32894)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32895%num (@Emux VarOrder.T (@Eref VarOrder.T (32968%num)) (@Eref VarOrder.T (32894%num)) (@Eref VarOrder.T (32969%num)))ltac:(member))). }
 have Z32844:is_zero(Store.acc 32844%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { refine(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32844%num 32868%num 32870%num 32869%num _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32844%num (@Emux VarOrder.T (@Eref VarOrder.T (32868%num)) (@Eref VarOrder.T (32870%num)) (@Eref VarOrder.T (32869%num)))ltac:(member))).
   case Active:(is_zero(Store.acc 32868%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first exact Z32869.
   refine(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32870%num 32880%num 32881%num 32869%num _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32870%num (@Emux VarOrder.T (@Eref VarOrder.T (32880%num)) (@Eref VarOrder.T (32881%num)) (@Eref VarOrder.T (32869%num)))ltac:(member))).
   case Taken:(is_zero(Store.acc 32880%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first exact Z32869.
   have Success:=ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.taken_success view 0 ltac:(reflexivity) Active NoExc Reset Taken.
   exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32881%num 32884%num 32869%num 32885%num ltac:(rewrite Success;exact Z32869)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32881%num (@Emux VarOrder.T (@Eref VarOrder.T (32884%num)) (@Eref VarOrder.T (32869%num)) (@Eref VarOrder.T (32885%num)))ltac:(member))). }
 have Z32819:is_zero(Store.acc 32819%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { refine(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32819%num 32843%num 32845%num 32844%num _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32819%num (@Emux VarOrder.T (@Eref VarOrder.T (32843%num)) (@Eref VarOrder.T (32845%num)) (@Eref VarOrder.T (32844%num)))ltac:(member))).
   case Active:(is_zero(Store.acc 32843%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first exact Z32844.
   refine(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32845%num 32855%num 32856%num 32844%num _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32845%num (@Emux VarOrder.T (@Eref VarOrder.T (32855%num)) (@Eref VarOrder.T (32856%num)) (@Eref VarOrder.T (32844%num)))ltac:(member))).
   case Taken:(is_zero(Store.acc 32855%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first exact Z32844.
   have Success:=ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.taken_success view 1 ltac:(reflexivity) Active NoExc Reset Taken.
   exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32856%num 32859%num 32844%num 32860%num ltac:(rewrite Success;exact Z32844)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32856%num (@Emux VarOrder.T (@Eref VarOrder.T (32859%num)) (@Eref VarOrder.T (32844%num)) (@Eref VarOrder.T (32860%num)))ltac:(member))). }
 have Z32794:is_zero(Store.acc 32794%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { refine(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32794%num 32818%num 32820%num 32819%num _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32794%num (@Emux VarOrder.T (@Eref VarOrder.T (32818%num)) (@Eref VarOrder.T (32820%num)) (@Eref VarOrder.T (32819%num)))ltac:(member))).
   case Active:(is_zero(Store.acc 32818%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first exact Z32819.
   refine(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32820%num 32830%num 32831%num 32819%num _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32820%num (@Emux VarOrder.T (@Eref VarOrder.T (32830%num)) (@Eref VarOrder.T (32831%num)) (@Eref VarOrder.T (32819%num)))ltac:(member))).
   case Taken:(is_zero(Store.acc 32830%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first exact Z32819.
   have Success:=ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.taken_success view 2 ltac:(reflexivity) Active NoExc Reset Taken.
   exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32831%num 32834%num 32819%num 32835%num ltac:(rewrite Success;exact Z32819)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32831%num (@Emux VarOrder.T (@Eref VarOrder.T (32834%num)) (@Eref VarOrder.T (32819%num)) (@Eref VarOrder.T (32835%num)))ltac:(member))). }
 have Z32769:is_zero(Store.acc 32769%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { refine(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32769%num 32793%num 32795%num 32794%num _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32769%num (@Emux VarOrder.T (@Eref VarOrder.T (32793%num)) (@Eref VarOrder.T (32795%num)) (@Eref VarOrder.T (32794%num)))ltac:(member))).
   case Active:(is_zero(Store.acc 32793%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first exact Z32794.
   refine(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32795%num 32805%num 32806%num 32794%num _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32795%num (@Emux VarOrder.T (@Eref VarOrder.T (32805%num)) (@Eref VarOrder.T (32806%num)) (@Eref VarOrder.T (32794%num)))ltac:(member))).
   case Taken:(is_zero(Store.acc 32805%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first exact Z32794.
   have Success:=ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.taken_success view 4 ltac:(reflexivity) Active NoExc Reset Taken.
   exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32806%num 32809%num 32794%num 32810%num ltac:(rewrite Success;exact Z32794)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32806%num (@Emux VarOrder.T (@Eref VarOrder.T (32809%num)) (@Eref VarOrder.T (32794%num)) (@Eref VarOrder.T (32810%num)))ltac:(member))). }
 have Z32744:is_zero(Store.acc 32744%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { refine(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32744%num 32768%num 32770%num 32769%num _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32744%num (@Emux VarOrder.T (@Eref VarOrder.T (32768%num)) (@Eref VarOrder.T (32770%num)) (@Eref VarOrder.T (32769%num)))ltac:(member))).
   case Active:(is_zero(Store.acc 32768%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first exact Z32769.
   refine(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32770%num 32780%num 32781%num 32769%num _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32770%num (@Emux VarOrder.T (@Eref VarOrder.T (32780%num)) (@Eref VarOrder.T (32781%num)) (@Eref VarOrder.T (32769%num)))ltac:(member))).
   case Taken:(is_zero(Store.acc 32780%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first exact Z32769.
   have Success:=ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.taken_success view 3 ltac:(reflexivity) Active NoExc Reset Taken.
   exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32781%num 32784%num 32769%num 32785%num ltac:(rewrite Success;exact Z32769)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32781%num (@Emux VarOrder.T (@Eref VarOrder.T (32784%num)) (@Eref VarOrder.T (32769%num)) (@Eref VarOrder.T (32785%num)))ltac:(member))). }
 have Z19933:is_zero(Store.acc 19933%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { refine(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 19933%num 32743%num 32745%num 32744%num _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 19933%num (@Emux VarOrder.T (@Eref VarOrder.T (32743%num)) (@Eref VarOrder.T (32745%num)) (@Eref VarOrder.T (32744%num)))ltac:(member))).
   case Active:(is_zero(Store.acc 32743%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first exact Z32744.
   refine(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32745%num 32755%num 32756%num 32744%num _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32745%num (@Emux VarOrder.T (@Eref VarOrder.T (32755%num)) (@Eref VarOrder.T (32756%num)) (@Eref VarOrder.T (32744%num)))ltac:(member))).
   case Taken:(is_zero(Store.acc 32755%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first exact Z32744.
   have Success:=ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.taken_success view 5 ltac:(reflexivity) Active NoExc Reset Taken.
   exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 32756%num 32759%num 32744%num 32760%num ltac:(rewrite Success;exact Z32744)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32756%num (@Emux VarOrder.T (@Eref VarOrder.T (32759%num)) (@Eref VarOrder.T (32744%num)) (@Eref VarOrder.T (32760%num)))ltac:(member))). }
 have Z19023:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 19023%num 19917%num 19934%num 19933%num ltac:(rewrite C19917;exact Z19933)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 19023%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19934%num)) (@Eref VarOrder.T (19933%num)))ltac:(member)).
 have Z18097:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 18097%num 18992%num 19024%num 19023%num ltac:(rewrite C18992;exact Z19023)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 18097%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19024%num)) (@Eref VarOrder.T (19023%num)))ltac:(member)).
 have Z17164:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 17164%num 18066%num 18098%num 18097%num ltac:(rewrite C18066;exact Z18097)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 17164%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18098%num)) (@Eref VarOrder.T (18097%num)))ltac:(member)).
 have Z16238:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 16238%num 17133%num 17165%num 17164%num ltac:(rewrite C17133;exact Z17164)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 16238%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17165%num)) (@Eref VarOrder.T (17164%num)))ltac:(member)).
 have Z15307:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 15307%num 16207%num 16239%num 16238%num ltac:(rewrite C16207;exact Z16238)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 15307%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16239%num)) (@Eref VarOrder.T (16238%num)))ltac:(member)).
 have Z14808:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 14808%num 15276%num 15308%num 15307%num ltac:(rewrite C15276;exact Z15307)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14808%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15308%num)) (@Eref VarOrder.T (15307%num)))ltac:(member)).
 exact Z14808.
Qed.
End Actual.
End ReferenceMTValNormalZero.
Print Assumptions ReferenceMTValNormalZero.normal_zero.
