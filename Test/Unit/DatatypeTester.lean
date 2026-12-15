import Smt

/-! Steps with datatype testers, which cvc5 uses to split on the constructors of a term. -/

inductive Core where
  | a | b | c

inductive Two where
  | a | b

inductive Single where
  | a

theorem split (g : Two → Two) (h : ∀ x, g x ≠ x) : g .a = .b := by
  smt [h]

theorem splitThree (x : Core) (p : Core → Prop) (ha : p .a) (hb : p .b) (hc : p .c) : p x := by
  smt [ha, hb, hc]

theorem splitNested (f : Core → Two) (x : Core) (ha : f .a = .a) (hb : f .b = .a) (hx : f x = .b) :
    x = .c := by
  smt [ha, hb, hx]

theorem single (x y : Single) : x = y := by
  smt

theorem quantified (p : Two → Two → Prop) (h : ∀ x, p x .a ∧ p x .b) : ∀ x y, p x y := by
  smt [h]

#print axioms split
#print axioms splitThree
#print axioms splitNested
#print axioms single
#print axioms quantified

open Lean Meta in
/-- Prove that the SMT-LIB `query` is unsatisfiable, with `xs` for its free constants, and have the
kernel check the proof. -/
def refute (query : String) (xs : Array Expr := #[]) : MetaM Unit := do
  let .unsat (some pf) [] _ ← Smt.solveAndReconstructProof query | throwError "no complete proof"
  let pf ← mkLambdaFVars xs (← instantiateMVars pf)
  let type ← inferType pf
  addDecl <| .thmDecl { name := ← mkAuxDeclName, levelParams := [], type, value := pf }
  logInfo m!"{type}"

-- Testers applied to constructors, and one that always holds.
#eval refute "(set-logic ALL)
(declare-datatypes ((Two 0)) (((Two.a) (Two.b))))
(assert (not ((_ is Two.a) Two.a)))"

#eval refute "(set-logic ALL)
(declare-datatypes ((Two 0)) (((Two.a) (Two.b))))
(assert ((_ is Two.a) Two.b))"

open Lean Meta in
#eval withLocalDeclD `x (mkConst ``Single) fun x => refute "(set-logic ALL)
(declare-datatypes ((Single 0)) (((Single.a))))
(declare-const x Single)
(assert (not ((_ is Single.a) x)))" #[x]
