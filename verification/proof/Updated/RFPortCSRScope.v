From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes.
Import ReferenceTypes.
From NutUpdated Require Import RFPortCSRLogic.
From NutUpdated Require Import RFPortCSRBank RFPortCSRDUT RFPortCSRBinding RFPortCSRColumns RFPortCSRHas.
Module RFCSRScope.
Import CSRRead CSRColumns.
Module H := CSRHas.
(* The illegal-address selector has opposite polarity to hasCSR. *)
Definition default_bit (b:bool) (o:option id) := if o is Some x then ref x else num 1 [::~~b].
Definition test b r o := gate (ref (B.decision r)) (num 1 [::b]) (default_bit b o).
Fixpoint check adr b xs := if xs is r::rs then
 ((branch adr (B.tag r) (B.decision r) && hit (B.driver r) (test b r (B.start rs))) && check adr b rs)
 else true.
Definition result (b:bool) a xs := if a \in H.keys xs then b else ~~ b.
Definition out s (b:bool) o := if o is Some x then Store.acc x s else [::~~b].
Definition front := [::B.R [:: true; true; false; false; false; false; false; false; true; true; false; false] 82314%num 82296%num (Lit 1 [::true]);
 B.R [:: false; true; false; false; false; false; false; false; true; true; false; false] 82317%num 82313%num (Lit 1 [::true]);
 B.R [:: true; false; true; true; false; false; true; false; true; false; false; false] 82319%num 82316%num (Lit 1 [::true]);
 B.R [:: false; false; false; false; false; false; false; true; true; false; false; false] 82321%num 82318%num (Lit 1 [::true]);
 B.R [:: false; false; true; false; false; false; true; false; true; false; false; false] 82323%num 82320%num (Lit 1 [::true]);
 B.R [:: true; true; false; false; false; false; true; false; true; false; false; false] 82325%num 82322%num (Lit 1 [::true]);
 B.R [:: false; true; false; false; false; false; true; false; true; false; false; false] 82327%num 82324%num (Lit 1 [::true]);
 B.R [:: true; false; false; false; false; false; true; false; true; false; false; false] 82329%num 82326%num (Lit 1 [::true]);
 B.R [:: false; false; false; false; false; false; true; false; true; false; false; false] 82331%num 82328%num (Lit 1 [::true]);
 B.R [:: false; false; false; false; false; true; false; false; true; false; false; false] 82333%num 82330%num (Lit 1 [::true]);
 B.R [:: false; true; false; true; false; false; false; false; true; false; false; false] 82335%num 82332%num (Lit 1 [::true]);
 B.R [:: false; true; true; false; false; false; false; false; true; false; false; false] 82337%num 82334%num (Lit 1 [::true]);
 B.R [:: true; false; true; false; false; false; false; false; true; false; false; false] 82339%num 82336%num (Lit 1 [::true]);
 B.R [:: false; false; true; false; false; false; false; false; true; false; false; false] 82341%num 82338%num (Lit 1 [::true]);
 B.R [:: false; false; false; false; false; false; false; false; true; false; false; false] 82343%num 82340%num (Lit 1 [::true]);
 B.R [:: false; true; true; false; false; false; false; false; true; true; false; false] 82345%num 82342%num (Lit 1 [::true]);
 B.R [:: false; true; false; true; false; false; false; false; true; true; false; false] 82347%num 82344%num (Lit 1 [::true]);
 B.R [:: false; true; false; false; false; false; false; false; false; false; true; true] 82349%num 82346%num (Lit 1 [::true]);
 B.R [:: false; false; false; false; false; false; false; false; false; false; true; true] 82351%num 82348%num (Lit 1 [::true]);
 B.R [:: true; true; true; true; false; true; true; true; true; true; false; false] 82353%num 82350%num (Lit 1 [::true]);
 B.R [:: false; true; true; true; false; true; true; true; true; true; false; false] 82355%num 82352%num (Lit 1 [::true]);
 B.R [:: true; false; true; true; false; true; true; true; true; true; false; false] 82357%num 82354%num (Lit 1 [::true]);
 B.R [:: false; false; true; true; false; true; true; true; true; true; false; false] 82359%num 82356%num (Lit 1 [::true]);
 B.R [:: true; true; false; true; false; true; true; true; true; true; false; false] 82361%num 82358%num (Lit 1 [::true]);
 B.R [:: false; true; false; true; false; true; true; true; true; true; false; false] 82363%num 82360%num (Lit 1 [::true]);
 B.R [:: true; false; false; true; false; true; true; true; true; true; false; false] 82365%num 82362%num (Lit 1 [::true]);
 B.R [:: false; false; false; true; false; true; true; true; true; true; false; false] 82367%num 82364%num (Lit 1 [::true]);
 B.R [:: true; true; true; false; false; true; true; true; true; true; false; false] 82369%num 82366%num (Lit 1 [::true]);
 B.R [:: false; true; true; false; false; true; true; true; true; true; false; false] 82371%num 82368%num (Lit 1 [::true]);
 B.R [:: true; false; true; false; false; true; true; true; true; true; false; false] 82373%num 82370%num (Lit 1 [::true]);
 B.R [:: false; false; true; false; false; true; true; true; true; true; false; false] 82375%num 82372%num (Lit 1 [::true]);
 B.R [:: true; true; false; false; false; true; true; true; true; true; false; false] 82377%num 82374%num (Lit 1 [::true]);
 B.R [:: false; true; false; false; false; true; true; true; true; true; false; false] 82379%num 82376%num (Lit 1 [::true]);
 B.R [:: true; false; false; false; false; true; true; true; true; true; false; false] 82381%num 82378%num (Lit 1 [::true]);
 B.R [:: false; false; false; false; false; true; true; true; true; true; false; false] 82383%num 82380%num (Lit 1 [::true]);
 B.R [:: true; true; true; true; true; false; true; true; true; true; false; false] 82385%num 82382%num (Lit 1 [::true]);
 B.R [:: false; true; true; true; true; false; true; true; true; true; false; false] 82387%num 82384%num (Lit 1 [::true]);
 B.R [:: true; false; true; true; true; false; true; true; true; true; false; false] 82389%num 82386%num (Lit 1 [::true]);
 B.R [:: false; false; true; true; true; false; true; true; true; true; false; false] 82391%num 82388%num (Lit 1 [::true]);
 B.R [:: true; true; false; true; true; false; true; true; true; true; false; false] 82393%num 82390%num (Lit 1 [::true]);
 B.R [:: false; true; false; true; true; false; true; true; true; true; false; false] 82395%num 82392%num (Lit 1 [::true]);
 B.R [:: true; false; false; true; true; false; true; true; true; true; false; false] 82397%num 82394%num (Lit 1 [::true]);
 B.R [:: false; false; false; true; true; false; true; true; true; true; false; false] 82399%num 82396%num (Lit 1 [::true]);
 B.R [:: true; true; true; false; true; false; true; true; true; true; false; false] 82401%num 82398%num (Lit 1 [::true]);
 B.R [:: false; true; true; false; true; false; true; true; true; true; false; false] 82403%num 82400%num (Lit 1 [::true]);
 B.R [:: true; false; true; false; true; false; true; true; true; true; false; false] 82405%num 82402%num (Lit 1 [::true]);
 B.R [:: false; false; true; false; true; false; true; true; true; true; false; false] 82407%num 82404%num (Lit 1 [::true]);
 B.R [:: true; true; false; false; true; false; true; true; true; true; false; false] 82409%num 82406%num (Lit 1 [::true]);
 B.R [:: false; true; false; false; true; false; true; true; true; true; false; false] 82411%num 82408%num (Lit 1 [::true]);
 B.R [:: true; false; false; false; true; false; true; true; true; true; false; false] 82413%num 82410%num (Lit 1 [::true]);
 B.R [:: false; false; false; false; true; false; true; true; true; true; false; false] 82415%num 82412%num (Lit 1 [::true]);
 B.R [:: true; true; true; true; false; false; true; true; true; true; false; false] 82417%num 82414%num (Lit 1 [::true]);
 B.R [:: false; true; true; true; false; false; true; true; true; true; false; false] 82419%num 82416%num (Lit 1 [::true]);
 B.R [:: true; false; true; true; false; false; true; true; true; true; false; false] 82421%num 82418%num (Lit 1 [::true]);
 B.R [:: false; false; true; true; false; false; true; true; true; true; false; false] 82423%num 82420%num (Lit 1 [::true]);
 B.R [:: true; true; false; true; false; false; true; true; true; true; false; false] 82425%num 82422%num (Lit 1 [::true]);
 B.R [:: false; true; false; true; false; false; true; true; true; true; false; false] 82427%num 82424%num (Lit 1 [::true]);
 B.R [:: true; false; false; true; false; false; true; true; true; true; false; false] 82429%num 82426%num (Lit 1 [::true]);
 B.R [:: false; false; false; true; false; false; true; true; true; true; false; false] 82431%num 82428%num (Lit 1 [::true]);
 B.R [:: true; true; true; false; false; false; true; true; true; true; false; false] 82433%num 82430%num (Lit 1 [::true]);
 B.R [:: false; true; true; false; false; false; true; true; true; true; false; false] 82435%num 82432%num (Lit 1 [::true]);
 B.R [:: true; false; true; false; false; false; true; true; true; true; false; false] 82437%num 82434%num (Lit 1 [::true]);
 B.R [:: false; false; true; false; false; false; true; true; true; true; false; false] 82439%num 82436%num (Lit 1 [::true]);
 B.R [:: true; true; false; false; false; false; true; true; true; true; false; false] 82441%num 82438%num (Lit 1 [::true]);
 B.R [:: false; true; false; false; false; false; true; true; true; true; false; false] 82443%num 82440%num (Lit 1 [::true]);
 B.R [:: true; false; false; false; false; false; true; true; true; true; false; false] 82445%num 82442%num (Lit 1 [::true]);
 B.R [:: false; false; false; false; false; false; true; true; true; true; false; false] 82447%num 82444%num (Lit 1 [::true]);
 B.R [:: true; true; true; true; true; true; false; true; true; true; false; false] 82449%num 82446%num (Lit 1 [::true]);
 B.R [:: false; true; true; true; true; true; false; true; true; true; false; false] 82451%num 82448%num (Lit 1 [::true]);
 B.R [:: true; false; true; true; true; true; false; true; true; true; false; false] 82453%num 82450%num (Lit 1 [::true]);
 B.R [:: false; false; true; true; true; true; false; true; true; true; false; false] 82455%num 82452%num (Lit 1 [::true]);
 B.R [:: true; true; false; true; true; true; false; true; true; true; false; false] 82457%num 82454%num (Lit 1 [::true]);
 B.R [:: false; true; false; true; true; true; false; true; true; true; false; false] 82459%num 82456%num (Lit 1 [::true]);
 B.R [:: true; false; false; true; true; true; false; true; true; true; false; false] 82461%num 82458%num (Lit 1 [::true]);
 B.R [:: false; false; false; true; true; true; false; true; true; true; false; false] 82463%num 82460%num (Lit 1 [::true]);
 B.R [:: true; true; true; false; true; true; false; true; true; true; false; false] 82465%num 82462%num (Lit 1 [::true]);
 B.R [:: false; true; true; false; true; true; false; true; true; true; false; false] 82467%num 82464%num (Lit 1 [::true]);
 B.R [:: true; false; true; false; true; true; false; true; true; true; false; false] 82469%num 82466%num (Lit 1 [::true]);
 B.R [:: false; false; true; false; true; true; false; true; true; true; false; false] 82471%num 82468%num (Lit 1 [::true]);
 B.R [:: true; true; false; false; true; true; false; true; true; true; false; false] 82473%num 82470%num (Lit 1 [::true]);
 B.R [:: false; true; false; false; true; true; false; true; true; true; false; false] 82475%num 82472%num (Lit 1 [::true]);
 B.R [:: true; false; false; false; true; true; false; true; true; true; false; false] 82477%num 82474%num (Lit 1 [::true]);
 B.R [:: false; false; false; false; true; true; false; true; true; true; false; false] 82479%num 82476%num (Lit 1 [::true]);
 B.R [:: true; true; true; true; false; true; false; true; true; true; false; false] 82481%num 82478%num (Lit 1 [::true]);
 B.R [:: false; true; true; true; false; true; false; true; true; true; false; false] 82483%num 82480%num (Lit 1 [::true]);
 B.R [:: true; false; true; true; false; true; false; true; true; true; false; false] 82485%num 82482%num (Lit 1 [::true]);
 B.R [:: false; false; true; true; false; true; false; true; true; true; false; false] 82487%num 82484%num (Lit 1 [::true]);
 B.R [:: true; true; false; true; false; true; false; true; true; true; false; false] 82489%num 82486%num (Lit 1 [::true]);
 B.R [:: false; true; false; true; false; true; false; true; true; true; false; false] 82491%num 82488%num (Lit 1 [::true]);
 B.R [:: true; false; false; true; false; true; false; true; true; true; false; false] 82493%num 82490%num (Lit 1 [::true]);
 B.R [:: false; false; false; true; false; true; false; true; true; true; false; false] 82495%num 82492%num (Lit 1 [::true]);
 B.R [:: true; true; true; false; false; true; false; true; true; true; false; false] 82497%num 82494%num (Lit 1 [::true]);
 B.R [:: false; true; true; false; false; true; false; true; true; true; false; false] 82499%num 82496%num (Lit 1 [::true]);
 B.R [:: true; false; true; false; false; true; false; true; true; true; false; false] 82501%num 82498%num (Lit 1 [::true]);
 B.R [:: false; false; true; false; false; true; false; true; true; true; false; false] 82503%num 82500%num (Lit 1 [::true]);
 B.R [:: true; true; false; false; false; true; false; true; true; true; false; false] 82505%num 82502%num (Lit 1 [::true]);
 B.R [:: false; true; false; false; false; true; false; true; true; true; false; false] 82507%num 82504%num (Lit 1 [::true]);
 B.R [:: true; false; false; false; false; true; false; true; true; true; false; false] 82509%num 82506%num (Lit 1 [::true]);
 B.R [:: false; false; false; false; false; true; false; true; true; true; false; false] 82511%num 82508%num (Lit 1 [::true]);
 B.R [:: true; true; true; true; true; true; false; false; true; true; false; false] 82513%num 82510%num (Lit 1 [::true]);
 B.R [:: false; true; true; true; true; true; false; false; true; true; false; false] 82515%num 82512%num (Lit 1 [::true]);
 B.R [:: true; false; true; true; true; true; false; false; true; true; false; false] 82517%num 82514%num (Lit 1 [::true]);
 B.R [:: false; false; true; true; true; true; false; false; true; true; false; false] 82519%num 82516%num (Lit 1 [::true]);
 B.R [:: true; true; false; true; true; true; false; false; true; true; false; false] 82521%num 82518%num (Lit 1 [::true]);
 B.R [:: false; true; false; true; true; true; false; false; true; true; false; false] 82523%num 82520%num (Lit 1 [::true]);
 B.R [:: true; false; false; true; true; true; false; false; true; true; false; false] 82525%num 82522%num (Lit 1 [::true]);
 B.R [:: false; false; false; true; true; true; false; false; true; true; false; false] 82527%num 82524%num (Lit 1 [::true]);
 B.R [:: true; true; true; false; true; true; false; false; true; true; false; false] 82529%num 82526%num (Lit 1 [::true]);
 B.R [:: false; true; true; false; true; true; false; false; true; true; false; false] 82531%num 82528%num (Lit 1 [::true]);
 B.R [:: true; false; true; false; true; true; false; false; true; true; false; false] 82533%num 82530%num (Lit 1 [::true]);
 B.R [:: false; false; true; false; true; true; false; false; true; true; false; false] 82535%num 82532%num (Lit 1 [::true]);
 B.R [:: true; true; false; false; true; true; false; false; true; true; false; false] 82537%num 82534%num (Lit 1 [::true]);
 B.R [:: false; true; false; false; true; true; false; false; true; true; false; false] 82539%num 82536%num (Lit 1 [::true]);
 B.R [:: true; false; false; false; true; true; false; false; true; true; false; false] 82541%num 82538%num (Lit 1 [::true]);
 B.R [:: false; false; false; false; true; true; false; false; true; true; false; false] 82543%num 82540%num (Lit 1 [::true]);
 B.R [:: true; true; true; true; false; true; false; false; true; true; false; false] 82545%num 82542%num (Lit 1 [::true]);
 B.R [:: false; true; true; true; false; true; false; false; true; true; false; false] 82547%num 82544%num (Lit 1 [::true]);
 B.R [:: true; false; true; true; false; true; false; false; true; true; false; false] 82549%num 82546%num (Lit 1 [::true]);
 B.R [:: false; false; true; true; false; true; false; false; true; true; false; false] 82551%num 82548%num (Lit 1 [::true]);
 B.R [:: true; true; false; true; false; true; false; false; true; true; false; false] 82553%num 82550%num (Lit 1 [::true]);
 B.R [:: false; true; false; true; false; true; false; false; true; true; false; false] 82555%num 82552%num (Lit 1 [::true]);
 B.R [:: true; false; false; true; false; true; false; false; true; true; false; false] 82557%num 82554%num (Lit 1 [::true]);
 B.R [:: false; false; false; true; false; true; false; false; true; true; false; false] 82559%num 82556%num (Lit 1 [::true]);
 B.R [:: true; true; true; false; false; true; false; false; true; true; false; false] 82561%num 82558%num (Lit 1 [::true]);
 B.R [:: false; true; true; false; false; true; false; false; true; true; false; false] 82563%num 82560%num (Lit 1 [::true]);
 B.R [:: true; false; true; false; false; true; false; false; true; true; false; false] 82565%num 82562%num (Lit 1 [::true]);
 B.R [:: false; false; true; false; false; true; false; false; true; true; false; false] 82567%num 82564%num (Lit 1 [::true]);
 B.R [:: true; true; false; false; false; true; false; false; true; true; false; false] 82569%num 82566%num (Lit 1 [::true]);
 B.R [:: true; true; true; true; true; false; false; false; true; true; false; true] 82571%num 82568%num (Lit 1 [::true]);
 B.R [:: false; true; true; true; true; false; false; false; true; true; false; true] 82573%num 82570%num (Lit 1 [::true]);
 B.R [:: true; false; true; true; true; false; false; false; true; true; false; true] 82575%num 82572%num (Lit 1 [::true]);
 B.R [:: false; false; true; true; true; false; false; false; true; true; false; true] 82577%num 82574%num (Lit 1 [::true]);
 B.R [:: true; true; false; true; true; false; false; false; true; true; false; true] 82579%num 82576%num (Lit 1 [::true]);
 B.R [:: false; true; false; true; true; false; false; false; true; true; false; true] 82581%num 82578%num (Lit 1 [::true]);
 B.R [:: true; false; false; true; true; false; false; false; true; true; false; true] 82583%num 82580%num (Lit 1 [::true]);
 B.R [:: false; false; false; true; true; false; false; false; true; true; false; true] 82585%num 82582%num (Lit 1 [::true]);
 B.R [:: true; true; true; false; true; false; false; false; true; true; false; true] 82587%num 82584%num (Lit 1 [::true]);
 B.R [:: false; true; true; false; true; false; false; false; true; true; false; true] 82589%num 82586%num (Lit 1 [::true]);
 B.R [:: true; false; true; false; true; false; false; false; true; true; false; true] 82591%num 82588%num (Lit 1 [::true]);
 B.R [:: false; false; true; false; true; false; false; false; true; true; false; true] 82593%num 82590%num (Lit 1 [::true]);
 B.R [:: true; true; false; false; true; false; false; false; true; true; false; true] 82595%num 82592%num (Lit 1 [::true]);
 B.R [:: false; true; false; false; true; false; false; false; true; true; false; true] 82597%num 82594%num (Lit 1 [::true]);
 B.R [:: true; false; false; false; true; false; false; false; true; true; false; true] 82599%num 82596%num (Lit 1 [::true]);
 B.R [:: false; false; false; false; true; false; false; false; true; true; false; true] 82601%num 82598%num (Lit 1 [::true]);
 B.R [:: true; true; true; true; false; false; false; false; true; true; false; true] 82603%num 82600%num (Lit 1 [::true]);
 B.R [:: false; true; true; true; false; false; false; false; true; true; false; true] 82605%num 82602%num (Lit 1 [::true]);
 B.R [:: true; false; true; true; false; false; false; false; true; true; false; true] 82607%num 82604%num (Lit 1 [::true]);
 B.R [:: false; false; true; true; false; false; false; false; true; true; false; true] 82609%num 82606%num (Lit 1 [::true]);
 B.R [:: true; true; false; true; false; false; false; false; true; true; false; true] 82611%num 82608%num (Lit 1 [::true]);
 B.R [:: false; true; false; true; false; false; false; false; true; true; false; true] 82613%num 82610%num (Lit 1 [::true]);
 B.R [:: true; false; false; true; false; false; false; false; true; true; false; true] 82615%num 82612%num (Lit 1 [::true]);
 B.R [:: false; false; false; true; false; false; false; false; true; true; false; true] 82617%num 82614%num (Lit 1 [::true]);
 B.R [:: true; true; true; false; false; false; false; false; true; true; false; true] 82619%num 82616%num (Lit 1 [::true]);
 B.R [:: false; true; true; false; false; false; false; false; true; true; false; true] 82621%num 82618%num (Lit 1 [::true]);
 B.R [:: true; false; true; false; false; false; false; false; true; true; false; true] 82623%num 82620%num (Lit 1 [::true]);
 B.R [:: false; false; true; false; false; false; false; false; true; true; false; true] 82625%num 82622%num (Lit 1 [::true]);
 B.R [:: true; true; false; false; false; false; false; false; true; true; false; true] 82627%num 82624%num (Lit 1 [::true]);
 B.R [:: false; false; false; false; false; true; false; false; true; true; false; false] 82629%num 82626%num (Lit 1 [::true]);
 B.R [:: false; true; false; false; false; false; false; false; true; true; false; true] 82631%num 82628%num (Lit 1 [::true]);
 B.R [:: false; false; false; false; false; false; false; false; true; true; false; true] 82633%num 82630%num (Lit 1 [::true]);
 B.R [:: true; true; true; false; false; false; true; false; true; true; true; false] 82635%num 82632%num (Lit 1 [::true]);
 B.R [:: true; true; false; false; false; false; true; false; true; true; false; false] 82637%num 82634%num (Lit 1 [::true]);
 B.R [:: false; false; true; false; false; false; true; false; true; true; false; false] 82639%num 82636%num (Lit 1 [::true]);
 B.R [:: false; true; false; false; false; false; true; false; true; true; false; false] 82641%num 82638%num (Lit 1 [::true]);
 B.R [:: true; false; false; false; false; false; true; false; true; true; false; false] 82643%num 82640%num (Lit 1 [::true]);
 B.R [:: false; false; false; false; false; false; true; false; true; true; false; false] 82645%num 82642%num (Lit 1 [::true]);
 B.R [:: true; false; true; false; false; false; false; false; true; true; false; false] 82647%num 82644%num (Lit 1 [::true]);
 B.R [:: false; false; true; false; false; false; false; false; true; true; false; false] 82649%num 82646%num (Lit 1 [::true]);
 B.R [:: true; false; false; false; false; false; false; false; true; true; false; false] 82651%num 82648%num (Lit 1 [::true]);
 B.R [:: false; false; false; false; false; false; false; false; true; true; false; false] 82653%num 82650%num (Lit 1 [::true]);
 B.R [:: true; false; true; false; true; false; false; false; true; true; true; true] 82655%num 82652%num (Lit 1 [::true]);
 B.R [:: false; false; true; false; true; false; false; false; true; true; true; true] 82657%num 82654%num (Lit 1 [::true]);
 B.R [:: true; true; false; false; true; false; false; false; true; true; true; true] 82659%num 82656%num (Lit 1 [::true]);
 B.R [:: false; true; false; false; true; false; false; false; true; true; true; true] 82661%num 82658%num (Lit 1 [::true]);
 B.R [:: true; false; false; false; true; false; false; false; true; true; true; true] 82662%num 82660%num (Lit 1 [::true])].
Definition dut := [::B.R [:: false; true; false; false; false; false; true; false; true] 78928%num 78521%num (Lit 1 [::false]);
 B.R [:: false; false; false; false; false; true; false; true; true; true] 78930%num 78927%num (Lit 1 [::false]);
 B.R [:: false; true; true; false; false; false; false; false; true] 78932%num 78929%num (Lit 1 [::false]);
 B.R [:: true; true; false; false; false; false; true; false; true; true] 78934%num 78931%num (Lit 1 [::false]);
 B.R [:: true; false; false; false; false; false; true; false; true; true] 78936%num 78933%num (Lit 1 [::false]);
 B.R [:: false; false; true; false; true; false; false; false; true; true; true; true] 78938%num 78935%num (Lit 1 [::false]);
 B.R [:: false; false; false; false; false; false; true; false; true; true] 78940%num 78937%num (Lit 1 [::false]);
 B.R [:: true; false; false; false; false; true; false; true; true; true] 78942%num 78939%num (Lit 1 [::false]);
 B.R [:: true; true; false; false; true; false; false; false; true; true; true; true] 78944%num 78941%num (Lit 1 [::false]);
 B.R [:: false; true; false; false; true; true; false; true; true; true] 78946%num 78943%num (Lit 1 [::false]);
 B.R [:: true; true; false; false; false; false; false; false; true; true] 78948%num 78945%num (Lit 1 [::false]);
 B.R [:: true; true; false; false; false; true; false; true; true; true] 78950%num 78947%num (Lit 1 [::false]);
 B.R [:: false; true; false; false; false; false; false; false; true; true; false; true] 78952%num 78949%num (Lit 1 [::false]);
 B.R [:: false; false; true; false; false; false; true; false; true; true] 78954%num 78951%num (Lit 1 [::false]);
 B.R [:: false; false; false; false; true; true; false; true; true; true] 78956%num 78953%num (Lit 1 [::false]);
 B.R [:: false; false; false; false; false; false; false; false; true; true; false; true] 78958%num 78955%num (Lit 1 [::false]);
 B.R [:: false; false; false; false; false; false; false; false; true; true] 78960%num 78957%num (Lit 1 [::false]);
 B.R [:: true; false; false; false; false; false; false; false; true; true] 78962%num 78959%num (Lit 1 [::false]);
 B.R [:: true; true; false; false; false; false; true; false; true] 78964%num 78961%num (Lit 1 [::false]);
 B.R [:: true; true; false; false; true; true; false; true; true; true] 78966%num 78963%num (Lit 1 [::false]);
 B.R [:: true; false; false; false; false; false; false; false; true; true; false; true] 78968%num 78965%num (Lit 1 [::false]);
 B.R [:: false; false; true; false; false; false; false; false; true; true] 78970%num 78967%num (Lit 1 [::false]);
 B.R [:: true; false; true; false; false; false; false; false; true; true] 78972%num 78969%num (Lit 1 [::false]);
 B.R [:: false; false; false; false; false; false; false; false; true] 78974%num 78971%num (Lit 1 [::false]);
 B.R [:: false; false; true; false; false; false; true; false; true] 78976%num 78973%num (Lit 1 [::false]);
 B.R [:: false; false; true; false; false; false; false; false; true] 78978%num 78975%num (Lit 1 [::false]);
 B.R [:: true; false; false; false; true; false; false; false; true; true; true; true] 78980%num 78977%num (Lit 1 [::false]);
 B.R [:: false; true; true; false; false; false; false; false; true; true] 78982%num 78979%num (Lit 1 [::false]);
 B.R [:: false; true; false; false; false; false; true; false; true; true] 78984%num 78981%num (Lit 1 [::false]);
 B.R [:: true; false; false; false; false; false; true; false; true] 78986%num 78983%num (Lit 1 [::false]);
 B.R [:: true; false; true; false; false; false; false; false; true] 78988%num 78985%num (Lit 1 [::false]);
 B.R [:: false; true; false; false; false; false; false; false; true; true] 78990%num 78987%num (Lit 1 [::false]);
 B.R [:: false; false; false; false; false; false; true; false; true] 78992%num 78989%num (Lit 1 [::false]);
 B.R [:: false; true; false; false; false; true; false; true; true; true] 78994%num 78991%num (Lit 1 [::false]);
 B.R [:: true; false; false; false; true; true; false; true; true; true] 78996%num 78993%num (Lit 1 [::false]);
 B.R [:: false; false; false; false; false; false; false; true; true] 78998%num 78995%num (Lit 1 [::false]);
 B.R [:: false; true; false; false; true; false; false; false; true; true; true; true] 78999%num 78997%num (Lit 1 [::false])].
Definition allowed := H.keys front.
Definition mapped := H.keys dut.
Definition only_front := filter (fun a=>a \notin mapped) allowed.
Definition only_dut := filter (fun a=>a \notin allowed) mapped.
Definition shared := filter (fun a=>a \in mapped) allowed.
Lemma locations :
 (check 82315%num true front && check 78886%num false dut) &&
 (hit 82315%num (@Eprim_unop VarOrder.T (Uextr 31 20) (ref 82018%num)) && hit 78520%num (ref 78521%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma same : allowed=H.keys (old RW) /\ mapped=map CSRDUT.code CSRBinding.entries.
Proof. vm_compute. by split. Qed.
Theorem counts :
 uniq allowed /\ uniq mapped /\
 size allowed = 175 /\ size mapped = 37 /\ size shared = 36 /\
 size only_front = 139 /\ only_dut=[::from_nat 12 2817].
Proof. vm_compute. repeat split;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma flag_value b r o : hit (B.driver r) (test b r o) -> H.typed te o -> size (out s b o) = 1 ->
 TE.vtyp (B.driver r) te=Fuint 1 /\
 Store.acc (B.driver r) s=(if enabled s (B.decision r) then [::b] else out s b o).
Proof.
 move=> H W Size. have Free:T.F.invalid_free (test b r o)=true by destruct o.
 have [Ty V]:=read snap _ _ H Free.
 rewrite -Ty /test /gate T.value_mux T.value_ref in V.
 have R:E.type_of_fexpr (default_bit b o) te=Fuint 1 by destruct o.
 change (TE.vtyp (B.driver r) te=
 match E.type_of_fexpr (default_bit b o) te with Fuint n=>Fuint(maxn 1 n)|_=>TE.deftyp end) in Ty.
 rewrite R in Ty V. split; first exact Ty.
 have W1:TE.vtyp (B.driver r) te=Fuint 1:=Ty.
 rewrite W1 T.fit_uint_low in V.
 have Eq: C.value (default_bit b o) s te=out s b o by destruct o.
 rewrite Eq in V. rewrite V /enabled. case: (~~is_zero _); first reflexivity.
 change (low 1 (zext 0 (out s b o))=out s b o).
 by rewrite zext0 -T.fit_uint_low (T.fit_at_width _ _ Size).
Qed.
Lemma truth adr b xs : TE.vtyp adr te=Fuint 12 -> size (Store.acc adr s) = 12 ->
 check adr b xs ->
 H.typed te (B.start xs) /\ out s b (B.start xs)=[::result b (Store.acc adr s) xs].
Proof.
 move=> A B0. induction xs as [|r rs IH]; first by split.
 cbn [check]. move/andP=> [/andP [E0 G] Good]. have [W V]:=IH Good.
 have Size:size(out s b (B.start rs)) = 1 by rewrite V.
 have [T D]:=flag_value _ _ _ G W Size. split; first exact T.
 cbn [B.start out]. rewrite D (cmp snap _ _ _ E0 A B0) V /result /H.keys in_cons /predicate.
 by case: (_ == _).
Qed.
Lemma frontend : Store.acc 82296%num s=[::Store.acc 82315%num s \in allowed].
Proof.
 have [/andP [Front _] /andP [Clip _]]:=andP locations.
 have [T0 [w [_ Eq]]]:=S.nodes snap _ _ (find_member _ Clip).
 have Ty:TE.vtyp 82315%num te=Fuint 12:=T0.
 have Size:size(Store.acc 82315%num s) = 12 by rewrite Eq -T0 Ty T.fit_uint_low size_low.
 have [_ V]:=truth _ _ _ Ty Size Front.
 change (Store.acc 82296%num s=[::if Store.acc 82315%num s \in allowed then true else false]) in V.
 by rewrite V; case: (_ \in _).
Qed.
Lemma illegal : Store.acc 78520%num s=[::Store.acc 78886%num s \notin mapped].
Proof.
 have [/andP [_ Dut] /andP [_ Link]]:=andP locations.
 have [W0 _]:=andP CSRBinding.address_ty. have [H0 _]:=andP CSRBinding.address_node.
 have [Ty V]:=truth _ _ _ (W.width snap _ _ W0) (CSRBinding.sizes snap _ _ _ H0 W0) Dut.
 have [_ Eq]:=read snap _ _ Link Logic.eq_refl.
 change (TE.vtyp 78521%num te=Fuint 1) in Ty.
 change (Store.acc 78521%num s=[::if Store.acc 78886%num s \in mapped then false else true]) in V.
 change (Store.acc 78520%num s=C.fit (TE.vtyp 78521%num te) (Store.acc 78521%num s)) in Eq.
 by rewrite Eq Ty V; case: (_ \in _).
Qed.
End Runtime.
Print Assumptions counts.
Print Assumptions frontend.
Print Assumptions illegal.
End RFCSRScope.
