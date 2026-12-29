(* Tests for sml-rewrite.

   Reference vectors:
     - classic Robinson unification cases incl. occurs-check failures;
     - one-way matching;
     - Peano addition/multiplication as a confluent terminating TRS;
     - lexicographic path order facts;
     - Knuth-Bendix completion of the group axioms, checked via the word
       problem (known group identities have equal normal forms). *)

structure Tests =
struct
  open Harness
  structure R = Rewrite

  (* term builders *)
  fun v s = R.Var s
  fun c s = R.App (s, [])
  fun f1 s a = R.App (s, [a])
  fun f2 s a b = R.App (s, [a, b])

  val x = v "x" and y = v "y" and z = v "z"

  fun unifies a b =
    case R.unify a b of
      NONE => false
    | SOME s => R.termEq (R.apply s a) (R.apply s b)
  fun noUnify a b = (R.unify a b = NONE)

  fun matches p t =
    case R.match p t of
      NONE => false
    | SOME s => R.termEq (R.apply s p) t

  (* Peano: 0, s, plus, times *)
  val zero = c "0"
  fun s t = f1 "s" t
  fun nat 0 = zero | nat n = s (nat (n - 1))
  fun plus a b = f2 "+" a b
  fun times a b = f2 "*" a b

  val peano =
    [ (plus zero y, y)
    , (plus (s x) y, s (plus x y))
    , (times zero y, zero)
    , (times (s x) y, plus (times x y) y) ]

  (* group theory: e, i(_), x*y *)
  val e = c "e"
  fun inv a = f1 "i" a
  fun mul a b = f2 "*" a b
  val groupEqs =
    [ (mul e x, x)
    , (mul (inv x) x, e)
    , (mul (mul x y) z, mul x (mul y z)) ]
  val groupPrec = R.precedenceOf ["i", "*", "e"]

  fun runAll () =
    let
      val () = section "toString / size / vars"
      val () = checkString "constant"   ("0", R.toString zero)
      val () = checkString "f(a,b)"     ("+(x,y)", R.toString (plus x y))
      val () = checkInt    "size s(s 0)" (3, R.size (s (s zero)))
      val () = checkStringList "vars sorted/unique"
                 (["x", "y"], R.vars (mul (plus x y) x))

      val () = section "matching"
      val () = checkBool "var matches anything" (true, matches x (s zero))
      val () = checkBool "f(x,x) vs f(a,a)" (true, matches (f2 "p" x x) (f2 "p" (c "a") (c "a")))
      val () = checkBool "f(x,x) vs f(a,b) fails"
                 (false, isSome (R.match (f2 "p" x x) (f2 "p" (c "a") (c "b"))))
      val () = checkBool "matching is one-way (no var on rhs)"
                 (false, isSome (R.match (c "a") x))

      val () = section "unification"
      val () = checkBool "x =?= a"            (true, unifies x (c "a"))
      val () = checkBool "f(x,b) =?= f(a,y)"  (true, unifies (f2 "f" x (c "b")) (f2 "f" (c "a") y))
      val () = checkBool "x =?= f(x) occurs"  (true, noUnify x (f1 "f" x))
      val () = checkBool "f(x) =?= g(x) clash" (true, noUnify (f1 "f" x) (f1 "g" x))
      val () = checkBool "f(x,y) =?= f(y,a)"  (true, unifies (f2 "f" x y) (f2 "f" y (c "a")))
      (* solved form: f(x, g(y)) =?= f(g(z), x) => x=g(z), y=z up to ... check apply *)
      val () =
        let val a = f2 "f" x (f1 "g" y)
            val b = f2 "f" (f1 "g" z) x
        in checkBool "nested unify consistent" (true, unifies a b) end
      val () = checkBool "same var both sides" (true, unifies x x)

      val () = section "rewriting: Peano addition"
      val () = checkBool "2+3 = 5"
                 (true, R.termEq (R.normalize peano (plus (nat 2) (nat 3))) (nat 5))
      val () = checkBool "0+x normal-forms to x"
                 (true, R.termEq (R.normalize peano (plus zero (v "w"))) (v "w"))
      val () = checkBool "2*3 = 6"
                 (true, R.termEq (R.normalize peano (times (nat 2) (nat 3))) (nat 6))
      val () = checkBool "3*0 = 0"
                 (true, R.termEq (R.normalize peano (times (nat 3) zero)) zero)
      val () = checkBool "one step on (s 0)+y"
                 (true, isSome (R.rewrite1 peano (plus (s zero) y)))
      val () = checkBool "normal form has no redex"
                 (false, isSome (R.rewrite1 peano (nat 4)))
      val () = checkBool "joinable: (1+1) and 2"
                 (true, R.joinable peano (plus (nat 1) (nat 1)) (nat 2))

      val () = section "step caps of normalizeBounded"
      fun nb cap t =
        case R.normalizeBounded cap peano t of
          NONE => "NONE" | SOME u => R.toString u
      val () = checkString "one step, cap 1" ("y", nb 1 (plus zero y))
      val () = checkString "one step, cap 0" ("NONE", nb 0 (plus zero y))
      val () = checkString "normal form, cap 0" ("y", nb 0 y)
      val () = checkString "one step, negative cap" ("NONE", nb ~1 (plus zero y))
      val () = checkString "normal form, negative cap" ("y", nb ~1 y)
      val () = checkString "2+0 takes three steps, cap 3" ("s(s(0))", nb 3 (plus (nat 2) zero))
      val () = checkString "2+0 takes three steps, cap 2" ("NONE", nb 2 (plus (nat 2) zero))

      val () = section "lexicographic path order"
      val () = checkBool "i(x)*x >lpo e"
                 (true, R.lpoGt groupPrec (mul (inv x) x) e)
      val () = checkBool "e*x >lpo x"
                 (true, R.lpoGt groupPrec (mul e x) x)
      val () = checkBool "assoc orients left->right"
                 (true, R.lpoGt groupPrec (mul (mul x y) z) (mul x (mul y z)))
      val () = checkBool "not (x >lpo s(x))"
                 (false, R.lpoGt groupPrec x (s x))
      val () = checkBool "subterm property: s(x) >lpo x"
                 (true, R.lpoGt groupPrec (s x) x)

      val () = section "critical pairs"
      (* f(f(x)) -> x  overlaps itself: f(f(f(x))) gives the pair (f(x), f(x)) -> trivial,
         so the only real overlap is removed; a genuine overlapping system: *)
      val r1 = (f2 "+" (f2 "+" x y) z, f2 "+" x (f2 "+" y z))  (* associativity rule *)
      val () = checkBool "assoc rule has critical pairs with itself"
                 (true, not (List.null (R.criticalPairs r1 r1)))

      val () = section "Knuth-Bendix completion of the group axioms"
      val completed = R.complete groupPrec 2000 groupEqs
      val () = checkBool "completion succeeds" (true, isSome completed)
      val G = valOf completed
      (* word problem: classic group identities must have equal normal forms *)
      fun gj a b = R.joinable G a b
      val () = checkBool "left axiom: e*x = x"      (true, gj (mul e x) x)
      val () = checkBool "left inverse: i(x)*x = e" (true, gj (mul (inv x) x) e)
      val () = checkBool "right identity: x*e = x"  (true, gj (mul x e) x)
      val () = checkBool "right inverse: x*i(x) = e" (true, gj (mul x (inv x)) e)
      val () = checkBool "i(e) = e"                 (true, gj (inv e) e)
      val () = checkBool "i(i(x)) = x"              (true, gj (inv (inv x)) x)
      val () = checkBool "i(x*y) = i(y)*i(x)"
                 (true, gj (inv (mul x y)) (mul (inv y) (inv x)))
      val () = checkBool "assoc: (x*y)*z = x*(y*z)"
                 (true, gj (mul (mul x y) z) (mul x (mul y z)))
      (* a non-identity must NOT be joinable: x*y vs y*x (groups aren't abelian) *)
      val () = checkBool "x*y is NOT y*x (non-abelian)"
                 (false, gj (mul x y) (mul y x))
      val () = checkBool "completed system is terminating+confluent (all CPs joinable)"
                 (true,
                  List.all (fn r1 => List.all (fn r2 =>
                      List.all (fn (a, b) => R.joinable G a b)
                               (R.criticalPairs r1 r2)) G) G)

      val () = section "completion: already-complete Peano stays decidable"
      val pc = R.complete (R.precedenceOf ["*", "+", "s", "0"]) 2000 peano
      val () = checkBool "peano completes" (true, isSome pc)
      val () = checkBool "completed peano: 2+2 = 4"
                 (true, R.joinable (valOf pc) (plus (nat 2) (nat 2)) (nat 4))

      val () = section "completion: step caps"
      val ab = R.precedenceOf ["a", "b"]
      fun comp cap eqs =
        case R.complete ab cap eqs of
          NONE => "NONE"
        | SOME rs => String.concatWith ";"
                       (List.map (fn (l, r) => R.toString l ^ "->" ^ R.toString r) rs)
      val () = checkString "one equation, cap 1" ("a->b", comp 1 [(c "a", c "b")])
      val () = checkString "one equation, cap 0" ("NONE", comp 0 [(c "a", c "b")])
      val () = checkString "no equations, cap 0" ("", comp 0 [])
      val () = checkString "no equations, negative cap" ("", comp ~1 [])
      (* 60*60 needs 106321 rewrite steps, over the cap inside `normalize` *)
      val big = peano @ [(c "c", times (nat 60) (nat 60))]
      val () = checkBool "normalisation over its cap gives NONE, not Loop"
                 (true,
                  not (isSome (R.complete (R.precedenceOf ["c", "*", "+", "s", "0"]) 2000 big))
                  handle R.Loop => false)
    in
      Harness.run ()
    end

  val run = runAll
end
