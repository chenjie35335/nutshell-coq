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
Module FixedCSRReadPorts.
Inductive port := ReadRW|ReadRS|ReadRC|ReadRWI|ReadRSI|ReadRCI|SourceRS|SourceRC|SourceRSI|SourceRCI.
Definition read f := match f with | RW=>ReadRW | RS=>ReadRS | RC=>ReadRC | RWI=>ReadRWI | RSI=>ReadRSI | RCI=>ReadRCI end.
Definition operand f := match f with | RW=>None | RS=>Some SourceRS | RC=>Some SourceRC | RWI=>None | RSI=>Some SourceRSI | RCI=>Some SourceRCI end.
Definition result f := match f with | ReadRW=>(43896%num) | ReadRS=>(29383%num) | ReadRC=>(27213%num) | ReadRWI=>(25042%num) | ReadRSI=>(22846%num) | ReadRCI=>(20514%num) | SourceRS=>(45407%num) | SourceRC=>(46612%num) | SourceRSI=>(47823%num) | SourceRCI=>(49028%num) end.
Definition xl f := match f with | ReadRW=>(43898%num) | ReadRS=>(29385%num) | ReadRC=>(27215%num) | ReadRWI=>(25044%num) | ReadRSI=>(22848%num) | ReadRCI=>(20516%num) | SourceRS=>(45408%num) | SourceRC=>(46614%num) | SourceRSI=>(47824%num) | SourceRCI=>(49030%num) end.
Definition ordinary f := match f with | ReadRW=>(43904%num) | ReadRS=>(29391%num) | ReadRC=>(27221%num) | ReadRWI=>(25050%num) | ReadRSI=>(22854%num) | ReadRCI=>(20522%num) | SourceRS=>(45414%num) | SourceRC=>(46620%num) | SourceRSI=>(47830%num) | SourceRCI=>(49036%num) end.
Definition present f := match f with | ReadRW=>(43915%num) | ReadRS=>(29402%num) | ReadRC=>(27232%num) | ReadRWI=>(25061%num) | ReadRSI=>(22865%num) | ReadRCI=>(20535%num) | SourceRS=>(45420%num) | SourceRC=>(46626%num) | SourceRSI=>(47836%num) | SourceRCI=>(49042%num) end.
Definition masked f := match f with | ReadRW=>(43914%num) | ReadRS=>(29401%num) | ReadRC=>(27231%num) | ReadRWI=>(25060%num) | ReadRSI=>(22864%num) | ReadRCI=>(20534%num) | SourceRS=>(45419%num) | SourceRC=>(46625%num) | SourceRSI=>(47835%num) | SourceRCI=>(49041%num) end.
Definition sliced f := match f with | ReadRW=>(43917%num) | ReadRS=>(29404%num) | ReadRC=>(27234%num) | ReadRWI=>(25063%num) | ReadRSI=>(22867%num) | ReadRCI=>(20537%num) | SourceRS=>(45422%num) | SourceRC=>(46628%num) | SourceRSI=>(47838%num) | SourceRCI=>(49044%num) end.
Definition raw f := match f with | ReadRW=>(43918%num) | ReadRS=>(29405%num) | ReadRC=>(27235%num) | ReadRWI=>(25064%num) | ReadRSI=>(22868%num) | ReadRCI=>(20538%num) | SourceRS=>(45423%num) | SourceRC=>(46629%num) | SourceRSI=>(47839%num) | SourceRCI=>(49045%num) end.
Definition mask f := match f with | ReadRW=>(43916%num) | ReadRS=>(29403%num) | ReadRC=>(27233%num) | ReadRWI=>(25062%num) | ReadRSI=>(22866%num) | ReadRCI=>(20536%num) | SourceRS=>(45421%num) | SourceRC=>(46627%num) | SourceRSI=>(47837%num) | SourceRCI=>(49043%num) end.
End FixedCSRReadPorts.
