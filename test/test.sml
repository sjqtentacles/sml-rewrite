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

  (* ================================================================
     Tests for the additions.  All test data below was written for this
     file.  Random cases come from a linear congruential generator with a
     fixed seed (multiplier and increment from Numerical Recipes, 2nd ed.,
     section 7.1), in Word32 so both compilers wrap alike.
     ================================================================ *)

  val ts = R.toString
  fun rs2s rs = String.concatWith "; " (List.map R.ruleToString rs)
  fun eq2s (a, b) = ts a ^ " = " ^ ts b
  fun eqs2s es = String.concatWith "; " (List.map eq2s es)
  fun opt2s NONE = "NONE"
    | opt2s (SOME t) = ts t
  fun pos2s p = "[" ^ String.concatWith "," (List.map Int.toString p) ^ "]"
  fun oc2s (R.Completed rs) = "Completed {" ^ rs2s rs ^ "}"
    | oc2s (R.Unorientable (rs, es)) = "Unorientable {" ^ rs2s rs ^ "} {" ^ eqs2s es ^ "}"
    | oc2s (R.StepLimit (rs, es)) = "StepLimit {" ^ rs2s rs ^ "} {" ^ eqs2s es ^ "}"
    | oc2s (R.SizeLimit (rs, es)) = "SizeLimit {" ^ rs2s rs ^ "} {" ^ eqs2s es ^ "}"
  fun inf2s (R.Delete e) = "delete " ^ eq2s e
    | inf2s (R.Orient (e, r)) = "orient " ^ eq2s e ^ " as " ^ R.ruleToString r
    | inf2s (R.Postpone e) = "postpone " ^ eq2s e
    | inf2s (R.Collapse (r, n)) = "collapse " ^ R.ruleToString r ^ " by " ^ R.ruleToString n
    | inf2s (R.Simplify (r, n)) = "simplify " ^ R.ruleToString r ^ " to " ^ R.ruleToString n
    | inf2s (R.Deduce e) = "deduce " ^ eq2s e

  (* parse with x, y, z, u, v, w as the variables *)
  val xyz = ["x", "y", "z", "u", "v", "w"]
  fun T str =
    case R.parseTerm xyz str of
      SOME t => t
    | NONE => raise Fail ("test term does not parse: " ^ str)
  fun RL str =
    case R.parseRules xyz str of
      SOME rs => rs
    | NONE => raise Fail ("test rules do not parse: " ^ str)
  fun EQS strs =
    List.map (fn str =>
                 case R.parseEquation xyz str of
                   SOME e => e
                 | NONE => raise Fail ("test equation does not parse: " ^ str)) strs

  val seed = ref (0wx2545F491 : Word32.word)
  fun rnd n =
    (seed := !seed * 0w1664525 + 0w1013904223;
     Word32.toInt (Word32.>> (!seed, 0w16)) mod n)
  fun pick xs = List.nth (xs, rnd (List.length xs))

  (* random term over f/2, g/1, h/3, a, b and the given variables *)
  fun genTerm vs depth =
    let
      fun leaf () =
        if List.null vs orelse rnd 3 = 0 then c (pick ["a", "b"]) else v (pick vs)
    in
      if depth <= 0 then leaf ()
      else
        case rnd 6 of
          0 => leaf ()
        | 1 => f1 "g" (genTerm vs (depth - 1))
        | 2 => R.App ("h", [genTerm vs (depth - 1), genTerm vs (depth - 1),
                            genTerm vs (depth - 1)])
        | _ => f2 "f" (genTerm vs (depth - 1)) (genTerm vs (depth - 1))
    end
  fun genSubst vs depth = List.map (fn x => (x, genTerm ["x", "y"] depth)) vs

  (* random group term *)
  fun genGroup depth =
    if depth <= 0 then (case rnd 4 of 0 => e | 1 => x | 2 => y | _ => c "a")
    else
      case rnd 4 of
        0 => inv (genGroup (depth - 1))
      | 1 => (case rnd 3 of 0 => e | 1 => x | _ => c "a")
      | _ => mul (genGroup (depth - 1)) (genGroup (depth - 1))

  (* count the cases among n where `prop` fails *)
  fun failures n prop =
    let fun go 0 bad = bad
          | go k bad = go (k - 1) (if prop () then bad else bad + 1)
    in go n 0 end

  fun sameOpt (NONE, NONE) = true
    | sameOpt (SOME a, SOME b) = R.termEq a b
    | sameOpt _ = false

  (* large inputs: a chain of depth n and a node with n arguments *)
  fun chain n = let fun go (0, t) = t | go (k, t) = go (k - 1, s t) in go (n, zero) end
  fun wide n = R.App ("w", List.tabulate (n, fn _ => c "a"))
  val big = 100000

  (* ---- row 3: what the old tests did not touch ---- *)
  fun testsOld () =
    let
      val () = section "isVar, Loop, exact results of the original functions"
      val () = checkBool "isVar on a variable" (true, R.isVar x)
      val () = checkBool "isVar on a constant" (false, R.isVar zero)
      val () = checkBool "isVar on an application" (false, R.isVar (s x))
      val () = checkBool "normalize raises Loop on a -> a"
                 (true, (ignore (R.normalize [(c "a", c "a")] (c "a")); false)
                        handle R.Loop => true)
      val () = checkBool "joinable raises Loop on a -> a"
                 (true, (ignore (R.joinable [(c "a", c "a")] (c "a") (c "b")); false)
                        handle R.Loop => true)
      val () = checkString "normalizeBounded over the cap" ("NONE",
                 opt2s (R.normalizeBounded 50 [(c "a", c "a")] (c "a")))
      val () = checkBool "complete: commutativity cannot be oriented"
                 (false, isSome (R.complete (R.precedenceOf ["+"]) 100 (EQS ["+(x,y) = +(y,x)"])))
      val () = checkBool "complete: cap of 3 is too small for groups"
                 (false, isSome (R.complete groupPrec 3 groupEqs))
      val m = valOf (R.match (T "f(x,g(y))") (T "f(a,g(h(b,b,b)))"))
      val () = checkStringList "match binds x and y" (["x", "y"], R.domain m)
      val () = checkString "match binding of x" ("a", ts (R.apply m x))
      val () = checkString "match binding of y" ("h(b,b,b)", ts (R.apply m y))
      val u = valOf (R.unify (T "f(x,b)") (T "f(a,y)"))
      val () = checkStringList "unify binds x and y" (["x", "y"], R.domain u)
      val () = checkString "unify binding of x" ("a", ts (R.apply u x))
      val () = checkString "unify binding of y" ("b", ts (R.apply u y))
      val u2 = valOf (R.unify (T "f(x,g(y))") (T "f(g(z),x)"))
      val () = checkString "unify resolves through bindings"
                 ("f(g(z),g(z))", ts (R.apply u2 (T "f(x,g(y))")))
      val assoc = (T "+(+(x,y),z)", T "+(x,+(y,z))")
      val () = checkString "the one critical pair of associativity with itself"
                 ("+(+(@2_x,@2_y),+(@2_z,@1_z)) = +(+(@2_x,+(@2_y,@2_z)),@1_z)",
                  eqs2s (R.criticalPairs assoc assoc))
      val () = checkString "complete: the ten group rules, in order"
                 ("*(e,x) -> x; *(i(x),x) -> e; *(*(x,y),z) -> *(x,*(y,z)); "
                  ^ "*(i(x),*(x,y)) -> y; i(e) -> e; i(i(x)) -> x; *(x,e) -> x; "
                  ^ "*(x,i(x)) -> e; *(x,*(i(x),y)) -> y; i(*(x,y)) -> *(i(y),i(x))",
                  rs2s (valOf (R.complete groupPrec 2000 groupEqs)))
      val p = R.precedenceOf ["a", "b", "a", "c"]
      val () = checkBool "precedenceOf: listed order" (true, p ("a", "b") andalso p ("b", "c"))
      val () = checkBool "precedenceOf: not reflexive" (false, p ("a", "a"))
      val () = checkBool "precedenceOf: a repeat counts at its first place" (false, p ("b", "a"))
      val () = checkBool "precedenceOf: unlisted symbols are unrelated"
                 (false, p ("a", "q") orelse p ("q", "a") orelse p ("q", "r"))
      val () = checkInt "lpoGt is irreflexive on 500 random terms"
                 (0, failures 500 (fn () =>
                       let val t = genTerm ["x", "y"] 4
                       in not (R.lpoGt (R.precedenceOf ["h", "f", "g", "a", "b"]) t t) end))
      val () = checkBool "lpoGt: one symbol at two arities, neither way"
                 (false, R.lpoGt groupPrec (T "f(a,b)") (T "f(a)")
                         orelse R.lpoGt groupPrec (T "f(a)") (T "f(a,b)"))
    in
      ()
    end

  (* ---- row 6 and 14: term and substitution utilities ---- *)
  fun testsTerms () =
    let
      val () = section "compare, subterms, symbols, arities, wellFormed"
      fun ord2s LESS = "LESS" | ord2s EQUAL = "EQUAL" | ord2s GREATER = "GREATER"
      fun cmp a b = ord2s (R.compare (T a, T b))
      val () = checkString "variable below application" ("LESS", cmp "x" "a")
      val () = checkString "variables by name" ("GREATER", cmp "y" "x")
      val () = checkString "symbols by name" ("LESS", cmp "f(b)" "g(a)")
      val () = checkString "first argument decides" ("LESS", cmp "f(a,c)" "f(b,a)")
      val () = checkString "a prefix is smaller" ("LESS", cmp "f(a)" "f(a,a)")
      val () = checkString "a longer list is greater" ("GREATER", cmp "f(a,a)" "f(a)")
      val () = checkString "equal terms" ("EQUAL", cmp "f(x,g(a))" "f(x,g(a))")
      val () = checkInt "compare agrees with termEq and is antisymmetric, 3000 pairs"
                 (0, failures 3000 (fn () =>
                       let
                         val a = genTerm ["x", "y"] 3
                         val b = if rnd 4 = 0 then a else genTerm ["x", "y"] 3
                         val ab = R.compare (a, b) and ba = R.compare (b, a)
                       in
                         (ab = EQUAL) = R.termEq a b
                         andalso (case ab of LESS => ba = GREATER
                                           | GREATER => ba = LESS
                                           | EQUAL => ba = EQUAL)
                       end))
      val () = checkInt "compare is transitive, 3000 triples"
                 (0, failures 3000 (fn () =>
                       let
                         val a = genTerm ["x"] 2 and b = genTerm ["x"] 2 and d = genTerm ["x"] 2
                       in
                         not (R.compare (a, b) = LESS andalso R.compare (b, d) = LESS)
                         orelse R.compare (a, d) = LESS
                       end))
      val t = T "f(g(x),h(a,y,g(x)))"
      val () = checkStringList "subterms in pre-order"
                 (["f(g(x),h(a,y,g(x)))", "g(x)", "x", "h(a,y,g(x))", "a", "y", "g(x)", "x"],
                  List.map ts (R.subterms t))
      val () = checkStringList "symbols sorted and unique" (["a", "f", "g", "h"], R.symbols t)
      val () = checkStringList "symbols of a variable" ([], R.symbols x)
      fun ar2s ps = String.concatWith " " (List.map (fn (f, n) => f ^ "/" ^ Int.toString n) ps)
      val () = checkString "arities over several terms"
                 ("a/0 f/1 f/2 g/1 h/3", ar2s (R.arities [t, T "f(a)", T "g(g(a))"]))
      val () = checkString "arities of nothing" ("", ar2s (R.arities []))
      val sg = R.arities [t]
      val () = checkBool "wellFormed on its own signature" (true, R.wellFormed sg t)
      val () = checkBool "wellFormed rejects another arity" (false, R.wellFormed sg (T "f(a)"))
      val () = checkBool "wellFormed rejects an unknown symbol" (false, R.wellFormed sg (T "g(k)"))
      val () = checkBool "wellFormed accepts any variable" (true, R.wellFormed [] (v "q"))

      val () = section "rule predicates and ruleToString"
      fun rule str = case R.parseRule xyz str of SOME r => r | NONE => raise Fail str
      val () = checkString "ruleToString" ("f(x,a) -> g(x)", R.ruleToString (rule "f(x,a) -> g(x)"))
      val () = checkBool "isRule" (true, R.isRule (rule "f(x,y) -> g(x)"))
      val () = checkBool "isRule: variable left side" (false, R.isRule (rule "x -> a"))
      val () = checkBool "isRule: new variable on the right" (false, R.isRule (rule "f(x) -> g(y)"))
      val () = checkBool "isLeftLinear" (true, R.isLeftLinear (RL "f(x,y) -> x; g(x) -> f(x,x)"))
      val () = checkBool "isLeftLinear: repeated variable" (false, R.isLeftLinear (RL "f(x,x) -> x"))
      val () = checkBool "isLeftLinear: no rules" (true, R.isLeftLinear [])
      val () = checkBool "isCollapsing" (true, R.isCollapsing (rule "f(x,y) -> y"))
      val () = checkBool "isCollapsing: application" (false, R.isCollapsing (rule "f(x,y) -> g(y)"))
      val () = checkBool "isDuplicating" (true, R.isDuplicating (rule "g(x) -> f(x,x)"))
      val () = checkBool "isDuplicating: same count" (false, R.isDuplicating (rule "f(x,x) -> h(x,a,x)"))
      val () = checkBool "isErasing" (true, R.isErasing (rule "f(x,y) -> g(x)"))
      val () = checkBool "isErasing: all kept" (false, R.isErasing (rule "f(x,y) -> f(y,x)"))
      val () = checkBool "isGroundRule" (true, R.isGroundRule (rule "f(a) -> b"))
      val () = checkBool "isGroundRule: variable on the left" (false, R.isGroundRule (rule "f(x) -> b"))
      val () = checkInt "ruleToString and toStringInfix [] agree with toString, 2000 terms"
                 (0, failures 2000 (fn () =>
                       let val a = genTerm ["x", "y"] 4 and b = genTerm ["x"] 2
                       in R.ruleToString (a, b) = ts a ^ " -> " ^ ts b
                          andalso R.toStringInfix [] a = ts a
                       end))

      val () = section "compose, domain, restrict"
      val s1 = [("x", T "f(y,a)"), ("z", T "b")]
      val s2 = [("y", T "g(z)"), ("x", T "a")]
      val () = checkString "compose then apply"
                 ("h(f(g(z),a),g(z),b)", ts (R.apply (R.compose s2 s1) (T "h(x,y,z)")))
      val () = checkInt "apply (compose s2 s1) = apply s2 o apply s1, 2000 cases"
                 (0, failures 2000 (fn () =>
                       let
                         val a = genSubst ["x", "y", "z"] 2 and b = genSubst ["y", "z", "u"] 2
                         val t = genTerm ["x", "y", "z", "u", "v"] 3
                       in
                         R.termEq (R.apply (R.compose b a) t) (R.apply b (R.apply a t))
                       end))
      val () = checkStringList "domain sorted and unique"
                 (["a", "m", "z"], R.domain [("z", x), ("a", x), ("m", y), ("a", y)])
      val () = checkStringList "domain of the empty substitution" ([], R.domain [])
      val () = checkStringList "restrict keeps order"
                 (["z", "a"], List.map (fn (k, _) => k)
                                (R.restrict ["a", "z", "q"] [("z", x), ("m", y), ("a", y)]))
      val () = checkInt "restrict to nothing" (0, List.length (R.restrict [] s1))

      val () = section "isInstance, isVariant, ruleSubsumes, renameApart, lgg, unifyAll"
      val () = checkBool "isInstance" (true, R.isInstance (T "f(g(a),b)") (T "f(x,y)"))
      val () = checkBool "isInstance is one-way" (false, R.isInstance (T "f(x,y)") (T "f(g(a),b)"))
      val () = checkBool "isInstance: repeated variable" (false, R.isInstance (T "f(a,b)") (T "f(x,x)"))
      val () = checkBool "isInstance: arity" (false, R.isInstance (T "f(a)") (T "f(x,y)"))
      val () = checkBool "isVariant" (true, R.isVariant (T "f(x,g(y))") (T "f(u,g(w))"))
      val () = checkBool "isVariant: merged variables" (false, R.isVariant (T "f(x,y)") (T "f(u,u)"))
      val () = checkBool "isVariant: instance only" (false, R.isVariant (T "f(x)") (T "f(a)"))
      val () = checkBool "ruleSubsumes" (true,
                 R.ruleSubsumes (rule "f(x,y) -> g(x)") (rule "f(a,g(z)) -> g(a)"))
      val () = checkBool "ruleSubsumes: sides need one substitution" (false,
                 R.ruleSubsumes (rule "f(x,y) -> g(x)") (rule "f(a,b) -> g(b)"))
      val () = checkInt "isInstance agrees with match, 3000 pairs"
                 (0, failures 3000 (fn () =>
                       let
                         val p = genTerm ["x", "y", "z"] 3
                         val t = if rnd 2 = 0 then R.apply (genSubst ["x", "y", "z"] 2) p
                                 else genTerm ["x", "y"] 3
                       in R.isInstance t p = isSome (R.match p t) end))
      val () = checkString "renameApart" ("f(x_1,y,g(z_1))",
                 ts (R.renameApart ["x", "z", "q"] (T "f(x,y,g(z))")))
      val () = checkString "renameApart skips taken names" ("f(x_3,x_1,x_2_1)",
                 ts (R.renameApart ["x", "x_2"] (R.App ("f", [x, v "x_1", v "x_2"]))))
      val () = checkString "renameApart with nothing to avoid" ("f(x,y)",
                 ts (R.renameApart [] (T "f(x,y)")))
      val () = checkInt "renameApart: a variant clear of the avoided names, 2000 cases"
                 (0, failures 2000 (fn () =>
                       let
                         val t = genTerm ["x", "y", "z", "x_1"] 3
                         val avoid = List.filter (fn _ => rnd 2 = 0) ["x", "y", "x_1", "y_1", "k"]
                         val t' = R.renameApart avoid t
                         fun mem a xs = List.exists (fn b => a = b) xs
                       in
                         R.isVariant t t'
                         andalso List.all (fn a => not (mem a avoid)) (R.vars t')
                         andalso List.all (fn a => mem a avoid orelse mem a (R.vars t')) (R.vars t)
                       end))
      val () = checkString "lgg" ("f(g1,g(g2),g1)",
                 ts (R.lgg (T "f(a,g(a),a)") (T "f(b,g(x),b)")))
      val () = checkString "lgg keeps a shared variable" ("f(x,g1)", ts (R.lgg (T "f(x,a)") (T "f(x,y)")))
      val () = checkString "lgg of different roots" ("g1", ts (R.lgg (T "f(a)") (T "g(a)")))
      val () = checkString "lgg skips names in use" ("f(g2)",
                 ts (R.lgg (R.App ("f", [v "g1"])) (T "f(a)")))
      val () = checkInt "lgg: both are instances, and lgg t t = t, 2000 pairs"
                 (0, failures 2000 (fn () =>
                       let
                         val a = genTerm ["x", "y"] 3 and b = genTerm ["x", "y"] 3
                         val g = R.lgg a b
                       in
                         R.isInstance a g andalso R.isInstance b g
                         andalso R.termEq (R.lgg a a) a
                       end))
      val () = checkInt "lgg is the least: an instance of any common pattern, 2000 cases"
                 (0, failures 2000 (fn () =>
                       let
                         val p = genTerm ["x", "y", "z"] 3
                         val a = R.apply (genSubst ["x", "y", "z"] 2) p
                         val b = R.apply (genSubst ["x", "y", "z"] 2) p
                       in R.isInstance (R.lgg a b) p end))
      val ua = valOf (R.unifyAll [(x, T "g(y)"), (y, T "a"), (T "f(z,z)", T "f(x,u)")])
      val () = checkString "unifyAll solves the pairs together"
                 ("h(g(a),a,g(a),g(a))", ts (R.apply ua (R.App ("h", [x, y, z, v "u"]))))
      val () = checkBool "unifyAll: clash in a later pair"
                 (false, isSome (R.unifyAll [(x, T "a"), (x, T "b")]))
      val () = checkBool "unifyAll of nothing is the empty substitution"
                 (true, case R.unifyAll [] of SOME [] => true | _ => false)
    in
      ()
    end

  (* ---- rows 8, 4, 10, 11: positions, reducts, strategies, index ---- *)
  fun testsRewriting () =
    let
      val () = section "positions"
      val t = T "f(g(x),h(a,y,g(b)))"
      val () = checkString "positions in pre-order"
                 ("[] [0] [0,0] [1] [1,0] [1,1] [1,2] [1,2,0]",
                  String.concatWith " " (List.map pos2s (R.positions t)))
      val () = checkString "positions of a variable" ("[]",
                 String.concatWith " " (List.map pos2s (R.positions x)))
      val () = checkString "subtermAt" ("g(b)", opt2s (R.subtermAt t [1, 2]))
      val () = checkString "subtermAt the root" (ts t, opt2s (R.subtermAt t []))
      val () = checkString "subtermAt past the end" ("NONE", opt2s (R.subtermAt t [1, 3]))
      val () = checkString "subtermAt below a variable" ("NONE", opt2s (R.subtermAt t [0, 0, 0]))
      val () = checkString "subtermAt a negative index" ("NONE", opt2s (R.subtermAt t [~1]))
      val () = checkString "replaceAt" ("f(g(x),h(a,k,g(b)))", opt2s (R.replaceAt t [1, 1] (c "k")))
      val () = checkString "replaceAt the root" ("k", opt2s (R.replaceAt t [] (c "k")))
      val () = checkString "replaceAt a missing position" ("NONE", opt2s (R.replaceAt t [2] (c "k")))
      val () = checkString "replaceAt a negative index" ("NONE", opt2s (R.replaceAt t [1, ~2] (c "k")))
      val () = checkInt "positions, subtermAt, subterms and replaceAt fit together, 1000 terms"
                 (0, failures 1000 (fn () =>
                       let
                         val a = genTerm ["x", "y"] 4
                         val ps = R.positions a
                         val subs = List.map (R.subtermAt a) ps
                       in
                         List.length ps = R.size a
                         andalso ListPair.allEq sameOpt (subs, List.map SOME (R.subterms a))
                         andalso List.all (fn p =>
                               sameOpt (R.replaceAt a p (valOf (R.subtermAt a p)), SOME a)) ps
                       end))

      val () = section "rewriteAt, redexes, reducts, normalizeTrace"
      val two = plus (s zero) (plus zero (s zero))       (* (1 + (0 + 1)) *)
      fun red2s rs = String.concatWith " " (List.map (fn (p, i) => pos2s p ^ "/" ^ Int.toString i) rs)
      val () = checkString "redexes: position and rule index" ("[]/1 [1]/0", red2s (R.redexes peano two))
      val () = checkString "redexes of a normal form" ("", red2s (R.redexes peano (nat 3)))
      val () = checkStringList "reducts follow redexes"
                 (["s(+(0,+(0,s(0))))", "+(s(0),s(0))"], List.map ts (R.reducts peano two))
      val () = checkString "rewriteAt inside" ("+(s(0),s(0))",
                 opt2s (R.rewriteAt (List.nth (peano, 0)) [1] two))
      val () = checkString "rewriteAt where the rule does not match" ("NONE",
                 opt2s (R.rewriteAt (List.nth (peano, 0)) [] two))
      val () = checkString "rewriteAt a missing position" ("NONE",
                 opt2s (R.rewriteAt (List.nth (peano, 0)) [5] two))
      val () = checkString "redexes: two rules at one position" ("[]/0 []/1",
                 red2s (R.redexes (RL "a -> b; a -> c") (c "a")))
      fun trace2s NONE = "NONE"
        | trace2s (SOME steps) =
            String.concatWith " " (List.map (fn (p, i, u) =>
              pos2s p ^ "/" ^ Int.toString i ^ ":" ^ ts u) steps)
      val () = checkString "normalizeTrace of 1 + (0 + 1)"
                 ("[]/1:s(+(0,+(0,s(0)))) [0]/0:s(+(0,s(0))) [0]/0:s(s(0))",
                  trace2s (R.normalizeTrace 10 peano two))
      val () = checkString "normalizeTrace of a normal form" ("", trace2s (R.normalizeTrace 0 peano (nat 2)))
      val () = checkString "normalizeTrace with the exact cap"
                 (trace2s (R.normalizeTrace 10 peano two), trace2s (R.normalizeTrace 3 peano two))
      val () = checkString "normalizeTrace over the cap" ("NONE", trace2s (R.normalizeTrace 2 peano two))
      val () = checkString "normalizeTrace with a negative cap" ("NONE", trace2s (R.normalizeTrace ~5 peano two))
      val G = valOf (R.complete groupPrec 2000 groupEqs)
      val () = checkInt "redexes, reducts, rewriteAt and rewrite1 agree, 1500 group terms"
                 (0, failures 1500 (fn () =>
                       let
                         val a = genGroup 4
                         val rx = R.redexes G a
                         val viaAt = List.map (fn (p, i) => R.rewriteAt (List.nth (G, i)) p a) rx
                       in
                         ListPair.allEq sameOpt (viaAt, List.map SOME (R.reducts G a))
                         andalso sameOpt (R.rewrite1 G a,
                                          case viaAt of [] => NONE | first :: _ => first)
                       end))
      val () = checkInt "normalizeTrace follows normalizeBounded step by step, 1500 cases"
                 (0, failures 1500 (fn () =>
                       let
                         val a = genGroup 4
                         val cap = rnd 12
                         fun replay (u, []) = true
                           | replay (u, (p, i, u') :: rest) =
                               sameOpt (R.rewrite1 G u, SOME u')
                               andalso sameOpt (R.rewriteAt (List.nth (G, i)) p u, SOME u')
                               andalso replay (u', rest)
                       in
                         case (R.normalizeTrace cap G a, R.normalizeBounded cap G a) of
                           (NONE, NONE) => true
                         | (SOME steps, SOME nf) =>
                             replay (a, steps)
                             andalso R.termEq nf (case List.rev steps of
                                                    [] => a | (_, _, u) :: _ => u)
                         | _ => false
                       end))

      val () = section "joinableWithin"
      val abc = RL "a -> b; a -> c"
      val () = checkBool "a and c: joinable says no" (false, R.joinable abc (c "a") (c "c"))
      val () = checkBool "a and c: joinableWithin 1 says yes" (true, R.joinableWithin 1 abc (c "a") (c "c"))
      val () = checkBool "b and c are not joinable" (false, R.joinableWithin 5 abc (c "b") (c "c"))
      val () = checkBool "depth 0 is term equality" (false, R.joinableWithin 0 abc (c "a") (c "c"))
      val () = checkBool "depth 0 on equal terms" (true, R.joinableWithin 0 abc (c "a") (c "a"))
      val () = checkBool "negative depth on equal terms" (true, R.joinableWithin ~3 abc (c "b") (c "b"))
      val lad = RL "a -> g(a); b -> g(g(g(a)))"
      val () = checkBool "needs three steps: depth 2 is not enough" (false, R.joinableWithin 2 lad (c "a") (c "b"))
      val () = checkBool "needs three steps: depth 3 finds it" (true, R.joinableWithin 3 lad (c "a") (c "b"))
      val () = checkBool "a loop does not stop the search" (true,
                 R.joinableWithin 4 (RL "a -> a; a -> b; c -> b") (c "a") (c "c"))
      val () = checkInt "joinableWithin finds every equal-normal-form pair, 300 group pairs"
                 (0, failures 300 (fn () =>
                       let val a = genGroup 2 and b = genGroup 2
                       in not (R.joinable G a b) orelse R.joinableWithin 12 G a b end))

      val () = section "strategies"
      val dbl = RL "d(x) -> f(x,x); a -> b; k(x) -> c"
      fun step st t = opt2s (R.rewrite1With st dbl (T t))
      val () = checkString "leftmost-outermost" ("f(f(a,a),d(a))", step R.LeftmostOutermost "f(d(a),d(a))")
      val () = checkString "leftmost-innermost" ("f(d(b),d(a))", step R.LeftmostInnermost "f(d(a),d(a))")
      val () = checkString "parallel-outermost" ("f(f(a,a),f(a,a))", step R.ParallelOutermost "f(d(a),d(a))")
      val () = checkString "parallel-innermost" ("f(d(b),d(b))", step R.ParallelInnermost "f(d(a),d(a))")
      val () = checkString "outermost drops an inner redex" ("c", step R.LeftmostOutermost "k(d(a))")
      val () = checkString "innermost works inside first" ("k(d(b))", step R.LeftmostInnermost "k(d(a))")
      val () = checkString "a normal form has no step" ("NONE", step R.ParallelInnermost "f(b,c)")
      val () = checkString "a parallel step may leave the term as it was"
                 ("f(a,a)", opt2s (R.rewrite1With R.ParallelOutermost (RL "a -> a") (T "f(a,a)")))
      val strategies = [R.LeftmostOutermost, R.LeftmostInnermost, R.ParallelOutermost, R.ParallelInnermost]
      val () = checkStringList "the four strategies count steps differently: caps that just suffice"
                 (["4", "3", "2", "2"],
                  List.map (fn st =>
                    let fun least n = if isSome (R.normalizeWith st n dbl (T "f(d(a),a)")) then n else least (n + 1)
                    in Int.toString (least 0) end) strategies)
      val () = checkStringList "normalizeWith: all reach f(f(b,b),b)"
                 (["f(f(b,b),b)", "f(f(b,b),b)", "f(f(b,b),b)", "f(f(b,b),b)"],
                  List.map (fn st => opt2s (R.normalizeWith st 10 dbl (T "f(d(a),a)"))) strategies)
      val () = checkStringList "normalizeWith over the cap"
                 (["NONE", "NONE", "NONE", "NONE"],
                  List.map (fn st => opt2s (R.normalizeWith st 1 dbl (T "f(d(a),a)"))) strategies)
      val () = checkStringList "normalizeWith: cap 0 on a normal form"
                 (["f(b,c)", "f(b,c)", "f(b,c)", "f(b,c)"],
                  List.map (fn st => opt2s (R.normalizeWith st 0 dbl (T "f(b,c)"))) strategies)
      val () = checkStringList "normalizeWith: a variable left side never ends"
                 (["NONE", "NONE", "NONE", "NONE"],
                  List.map (fn st => opt2s (R.normalizeWith st 20 [(x, c "a")] (T "f(b)"))) strategies)
      (* the definition of each normaliser: repeat its step *)
      fun byStep st cap rules t =
        let fun loop n u =
              case R.rewrite1With st rules u of
                NONE => SOME u
              | SOME u' => if n <= 0 then NONE else loop (n - 1) u'
        in loop cap t end
      val GI = R.compile G
      val () = checkInt "every normaliser equals its step repeated, caps 0-14, 1500 group terms"
                 (0, failures 1500 (fn () =>
                       let
                         val a = genGroup 4
                         val cap = rnd 15
                       in
                         List.all (fn st => sameOpt (R.normalizeWith st cap G a, byStep st cap G a))
                                  strategies
                         andalso sameOpt (R.normalizeIndexed cap GI a, R.normalizeBounded cap G a)
                         andalso sameOpt (R.normalizeInnermost cap GI a,
                                          byStep R.LeftmostInnermost cap G a)
                         andalso sameOpt (R.rewrite1With R.LeftmostOutermost G a, R.rewrite1 G a)
                       end))
      val () = checkInt "all strategies reach the normal form of a complete system, 1500 terms"
                 (0, failures 1500 (fn () =>
                       let
                         val a = genGroup 5
                         val nf = R.normalize G a
                       in
                         List.all (fn st => sameOpt (R.normalizeWith st 100000 G a, SOME nf)) strategies
                         andalso sameOpt (R.normalizeInnermost 100000 GI a, SOME nf)
                         andalso sameOpt (R.normalizeIndexed 100000 GI a, SOME nf)
                       end))
      (* rules in an order where the first match matters, some non-linear,
         some with a right-side variable that the left side lacks *)
      val odd = RL "f(x,x) -> g(x); f(x,y) -> x; g(g(x)) -> h(x,z,x); h(a,x,y) -> b; g(a) -> a"
      val OI = R.compile odd
      val () = checkInt "first-match order, repeated and extra variables: same equalities, 1500 terms"
                 (0, failures 1500 (fn () =>
                       let
                         val a = genTerm ["x", "y"] 4
                         val cap = rnd 12
                       in
                         List.all (fn st => sameOpt (R.normalizeWith st cap odd a, byStep st cap odd a))
                                  strategies
                         andalso sameOpt (R.normalizeIndexed cap OI a, R.normalizeBounded cap odd a)
                         andalso sameOpt (R.normalizeInnermost cap OI a,
                                          byStep R.LeftmostInnermost cap odd a)
                       end))
      val () = checkString "indexRules gives the rules back" (rs2s odd, rs2s (R.indexRules OI))
      val () = checkString "the index tells one symbol at two arities apart" ("f(b)",
                 opt2s (R.normalizeInnermost 5 (R.compile (RL "f(x,y) -> x; a -> b")) (T "f(a)")))
      val () = checkString "normalizeIndexed with a variable left side" ("NONE",
                 opt2s (R.normalizeIndexed 20 (R.compile ((x, c "a") :: peano)) (nat 1)))
      val () = checkString "normalizeInnermost: exact cap" ("s(s(s(0)))",
                 opt2s (R.normalizeInnermost 4 (R.compile peano) (plus (nat 3) zero)))
      val () = checkString "normalizeInnermost: one step short" ("NONE",
                 opt2s (R.normalizeInnermost 3 (R.compile peano) (plus (nat 3) zero)))
    in
      ()
    end

  (* ---- rows 9, 13: critical pairs, confluence, orders ---- *)

  (* Knuth-Bendix order written straight from Baader and Nipkow, definition
     5.4.18, as a reference for `kboGt` *)
  fun kboRef (k as {weight, varWeight, prec}) s t =
    let
      fun w (R.Var _) = varWeight
        | w (R.App (f, args)) = List.foldl (fn (a, n) => n + w a) (weight f) args
      fun occ z (R.Var q) = if z = q then 1 else 0
        | occ z (R.App (_, args)) = List.foldl (fn (a, n) => n + occ z a) 0 args
      val varsOk = List.all (fn z => occ z s >= occ z t) (R.vars t)
      fun power f z (R.Var q) = q = z
        | power f z (R.App (g, [u])) = g = f andalso power f z u
        | power _ _ _ = false
      fun lex (a :: as_) (b :: bs) = if R.termEq a b then lex as_ bs else kboRef k a b
        | lex _ _ = false
    in
      varsOk andalso
      (w s > w t orelse
       (w s = w t andalso
        (case (s, t) of
           (R.App (f, [u]), R.Var z) => power f z u
         | (R.App (f, ss), R.App (g, tt)) =>
             prec (f, g) orelse (f = g andalso List.length ss = List.length tt andalso lex ss tt)
         | _ => false)))
    end

  fun sortStrings xs =
    let fun ins (a, []) = [a]
          | ins (a, b :: bs) = if a <= b then a :: b :: bs else b :: ins (a, bs)
    in List.foldl ins [] xs end

  fun testsOrders () =
    let
      val () = section "criticalPairsAt and allCriticalPairs"
      val assoc = (T "+(+(x,y),z)", T "+(x,+(y,z))")
      fun cp2s {pos, peak, left, right} =
        pos2s pos ^ " " ^ ts peak ^ " : " ^ ts left ^ " = " ^ ts right
      val () = checkStringList "associativity with itself: one overlap, below the root"
                 (["[0] +(+(+(@2_x,@2_y),@2_z),@1_z) : "
                   ^ "+(+(@2_x,@2_y),+(@2_z,@1_z)) = +(+(@2_x,+(@2_y,@2_z)),@1_z)"],
                  List.map cp2s (R.criticalPairsAt assoc assoc))
      val () = checkStringList "a trivial overlap of two different rules is kept"
                 (["[] f(a) : c = c"],
                  List.map cp2s (R.criticalPairsAt (T "f(x)", T "c") (T "f(a)", T "c")))
      val () = checkInt "criticalPairs drops that one" (0,
                 List.length (R.criticalPairs (T "f(x)", T "c") (T "f(a)", T "c")))
      val () = checkInt "a rule and its variant: the root overlap is left out" (0,
                 List.length (R.criticalPairsAt (T "f(x)", T "g(x)") (T "f(y)", T "g(y)")))
      val G = valOf (R.complete groupPrec 2000 groupEqs)
      val () = checkBool "dropping equal sides gives criticalPairs, all 100 group rule pairs"
                 (true,
                  List.all (fn r1 => List.all (fn r2 =>
                      eqs2s (List.mapPartial (fn {left, right, ...} =>
                                if R.termEq left right then NONE else SOME (left, right))
                              (R.criticalPairsAt r1 r2))
                      = eqs2s (R.criticalPairs r1 r2)) G) G)
      val () = checkBool "peak rewrites to both sides, all group overlaps"
                 (true,
                  List.all (fn r1 => List.all (fn r2 =>
                      List.all (fn {pos, peak, left, right} =>
                          sameOpt (R.rewriteAt r1 [] peak, SOME left)
                          andalso sameOpt (R.rewriteAt r2 pos peak, SOME right))
                        (R.criticalPairsAt r1 r2)) G) G)
      val () = checkString "allCriticalPairs of the group axioms"
                 ("*(x,y) = *(e,*(x,y)); *(e,x) = *(i(y),*(y,x)); "
                  ^ "*(*(x,y),*(z,u)) = *(*(x,*(y,z)),u)",
                  eqs2s (R.allCriticalPairs groupEqs))
      val () = checkString "allCriticalPairs: a root overlap is listed once"
                 ("b = c", eqs2s (R.allCriticalPairs (RL "a -> b; a -> c")))
      val () = checkInt "allCriticalPairs of no rules" (0, List.length (R.allCriticalPairs []))
      val () = checkString "allCriticalPairs: the same pair from two overlaps is listed once"
                 ("b = c", eqs2s (R.allCriticalPairs (RL "a -> b; a -> c; a -> b")))
      (* every pair of the old function shows up, up to renaming and side *)
      fun known ps (a, b) =
        List.exists (fn (p, q) =>
            R.isVariant (f2 "" a b) (f2 "" p q) orelse R.isVariant (f2 "" a b) (f2 "" q p)) ps
      val () = checkBool "allCriticalPairs covers criticalPairs of every ordered pair of rules"
                 (true,
                  let val all = R.allCriticalPairs G
                  in List.all (fn r1 => List.all (fn r2 =>
                         List.all (known all) (R.criticalPairs r1 r2)) G) G
                  end)

      val () = section "confluence and termination checks"
      fun lc2s NONE = "NONE" | lc2s (SOME b) = Bool.toString b
      val () = checkString "the completed group system is locally confluent" ("true",
                 lc2s (R.isLocallyConfluent 1000 G))
      val () = checkString "the group axioms alone are not" ("false",
                 lc2s (R.isLocallyConfluent 1000 groupEqs))
      val () = checkString "their unjoinable pairs"
                 ("*(e,x) = *(i(y),*(y,x))",
                  case R.unjoinableCriticalPairs 1000 groupEqs of
                    NONE => "NONE" | SOME ps => eqs2s ps)
      val () = checkString "a -> b, a -> c" ("b = c",
                 case R.unjoinableCriticalPairs 10 (RL "a -> b; a -> c") of
                   NONE => "NONE" | SOME ps => eqs2s ps)
      val () = checkString "a cap that is too small gives NONE" ("NONE",
                 lc2s (R.isLocallyConfluent 0 (RL "f(f(x)) -> g(x); f(g(x)) -> g(f(x))")))
      val () = checkString "two steps are enough there" ("true",
                 lc2s (R.isLocallyConfluent 2 (RL "f(f(x)) -> g(x); f(g(x)) -> g(f(x))")))
      val () = checkString "a looping system gives NONE" ("NONE",
                 lc2s (R.isLocallyConfluent 50 (RL "f(a) -> b; a -> c; c -> c")))
      (* rules with a variable on the right only: any term may stand there *)
      fun cps str = eqs2s (R.allCriticalPairs (RL str))
      val () = checkStringList "a variable on the right only: the rule's root overlap with itself is a pair"
                 (["x = y", "h(x,y) = h(x,z)", "x = y", ""],
                  [cps "f(x) -> y", cps "f(x) -> h(x,y)", cps "f(x) -> y; f(x) -> y", cps "f(x) -> h(x,x)"])
      val () = checkStringList "  so such a system is not called confluent"
                 (["false", "false", "false"],
                  List.map (fn str => lc2s (R.isLocallyConfluent 100 (RL str)))
                           ["f(x) -> y", "f(x) -> h(x,y)", "f(x) -> y; f(x) -> y"])
      val () = checkString "  unless other rules join the pair" ("true",
                 lc2s (R.isLocallyConfluent 100 (RL "f(x) -> h(y); h(x) -> a")))
      val () = checkBool "  and it is not orthogonal" (false, R.isOrthogonal (RL "f(x) -> y"))
      val () = checkStringList "a variable left side overlaps the other rules, in either order"
                 (["a = c", "a = c"], [cps "x -> a; b -> c", cps "b -> c; x -> a"])
      val () = checkInt "a system listed twice has the same pairs, 1000 random systems of any shape"
                 (0, failures 1000 (fn () =>
                       let
                         val rs = List.tabulate (1 + rnd 2, fn _ => (genTerm ["x", "y"] 2, genTerm ["x", "y", "z"] 2))
                       in
                         sortStrings (List.map eq2s (R.allCriticalPairs rs))
                         = sortStrings (List.map eq2s (R.allCriticalPairs (rs @ rs)))
                       end))
      val () = checkBool "Peano is orthogonal" (true, R.isOrthogonal peano)
      val () = checkBool "orthogonal: a trivial overlap still counts" (false,
                 R.isOrthogonal (RL "f(x) -> c; f(a) -> c"))
      val () = checkBool "orthogonal: must be left-linear" (false, R.isOrthogonal (RL "f(x,x) -> a"))
      val () = checkBool "orthogonal: the group system overlaps" (false, R.isOrthogonal G)
      val () = checkBool "orthogonal: no rules" (true, R.isOrthogonal [])
      val () = checkBool "overlay: overlaps at the root only" (true,
                 R.isOverlay (RL "f(x) -> c; f(a) -> d"))
      val () = checkBool "overlay: an inner overlap" (false, R.isOverlay (RL "f(g(x)) -> x; g(a) -> b"))
      val () = checkBool "terminatesByLpo: the completed group system" (true, R.terminatesByLpo groupPrec G)
      val () = checkBool "terminatesByLpo: wrong precedence" (false,
                 R.terminatesByLpo (R.precedenceOf ["e", "*", "i"]) G)
      val () = checkBool "terminatesByLpo: commutativity" (false,
                 R.terminatesByLpo groupPrec (RL "*(x,y) -> *(y,x)"))

      val () = section "lexicographic path order: properties"
      val lp = R.lpoGt (R.precedenceOf ["h", "f", "g", "a", "b"])
      val () = checkInt "lpoGt: subterm property, 1000 terms"
                 (0, failures 1000 (fn () =>
                       let val t = genTerm ["x", "y"] 3
                       in List.all (fn u => R.termEq u t orelse lp t u) (R.subterms t) end))
      val hits = ref 0
      val () = checkInt "lpoGt: transitive on 4000 triples"
                 (0, failures 4000 (fn () =>
                       let val a = genTerm ["x"] 2 and b = genTerm ["x"] 2 and d = genTerm ["x"] 2
                       in
                         if lp a b andalso lp b d then (hits := !hits + 1; lp a d) else true
                       end))
      val () = checkBool "  (at least 100 of them were chains)" (true, !hits >= 100)
      val () = hits := 0
      val () = checkInt "lpoGt: stable under substitution, 3000 pairs"
                 (0, failures 3000 (fn () =>
                       let
                         val a = genTerm ["x", "y"] 3 and b = genTerm ["x", "y"] 2
                         val sub = genSubst ["x", "y"] 2
                       in
                         if lp a b then (hits := !hits + 1; lp (R.apply sub a) (R.apply sub b))
                         else true
                       end))
      val () = checkBool "  (at least 100 of them were ordered)" (true, !hits >= 100)

      val () = section "Knuth-Bendix order"
      val gk = {weight = fn "e" => 1 | _ => 0, varWeight = 1, prec = groupPrec}
      val () = checkBool "heavier wins" (true, R.kboGt gk (T "*(x,e)") x)
      val () = checkBool "not the other way" (false, R.kboGt gk x (T "*(x,e)"))
      val () = checkBool "variable condition: y is new on the right" (false, R.kboGt gk (T "*(x,*(x,x))") (T "*(x,y)"))
      val () = checkBool "variable condition: x twice on the right" (false, R.kboGt gk (T "*(e,*(e,x))") (T "*(x,x)"))
      val () = checkBool "equal weight, higher root" (true, R.kboGt gk (T "i(*(x,y))") (T "*(i(y),i(x))"))
      val () = checkBool "equal weight, lower root" (false, R.kboGt gk (T "*(i(y),i(x))") (T "i(*(x,y))"))
      val () = checkBool "equal weight, same root: first difference decides"
                 (true, R.kboGt gk (T "*(*(x,y),z)") (T "*(x,*(y,z))"))
      val () = checkBool "and not the other way" (false, R.kboGt gk (T "*(x,*(y,z))") (T "*(*(x,y),z)"))
      val () = checkBool "i(i(x)) > x: a weight-0 unary symbol over a variable" (true, R.kboGt gk (T "i(i(x))") x)
      val () = checkBool "i(x) > x" (true, R.kboGt gk (T "i(x)") x)
      val () = checkBool "x is not above i(x)" (false, R.kboGt gk x (T "i(x)"))
      val () = checkBool "irreflexive" (false, R.kboGt gk (T "*(x,i(y))") (T "*(x,i(y))"))
      val () = checkBool "irreflexive even when prec is not" (false,
                 R.kboGt {weight = fn _ => 1, varWeight = 1, prec = fn _ => true}
                         (T "*(x,i(y))") (T "*(x,i(y))"))
      val two0 = {weight = fn "a" => 1 | _ => 0, varWeight = 1, prec = groupPrec}
      val () = checkBool "over a variable the chain must be one symbol: g(g(x)) > x" (true,
                 R.kboGt two0 (T "g(g(x))") x)
      val () = checkBool "  but not g(i(x)) > x with two weight-0 symbols" (false,
                 R.kboGt two0 (T "g(i(x))") x)
      val () = checkBool "equal weight, one symbol at two arities: neither way" (false,
                 R.kboGt {weight = fn _ => 0, varWeight = 1, prec = groupPrec} (T "f(x,y)") (T "f(*(x,y))")
                 orelse R.kboGt {weight = fn _ => 0, varWeight = 1, prec = groupPrec} (T "f(*(x,y))") (T "f(x,y)"))
      val () = checkBool "every completed group rule decreases" (true,
                 List.all (fn (l, r) => R.kboGt gk l r andalso not (R.kboGt gk r l)) G)
      val maxW = ref (valOf Int.maxInt)
      val () = checkBool "weights near Int.maxInt are summed without overflow" (true,
                 (R.kboGt {weight = fn _ => !maxW, varWeight = !maxW, prec = groupPrec}
                          (T "f(x,f(y,z))") (T "f(x,y)")) handle Overflow => false)
      val wts = {weight = fn "f" => 1 | "g" => 0 | "h" => 2 | "a" => 1 | _ => 2,
                 varWeight = 1, prec = R.precedenceOf ["g", "h", "f", "b", "a"]}
      val () = hits := 0
      val () = checkInt "kboGt equals the textbook definition on 6000 random pairs"
                 (0, failures 6000 (fn () =>
                       let
                         val a = genTerm ["x", "y"] 3
                         val b = case rnd 3 of
                                   0 => genTerm ["x", "y"] 3
                                 | 1 => pick (R.subterms a)
                                 | _ => R.apply [("x", v "y"), ("y", v "x")] a
                         val r = R.kboGt wts a b
                       in
                         (if r then hits := !hits + 1 else ());
                         r = kboRef wts a b andalso R.kboGt wts b a = kboRef wts b a
                       end))
      val () = checkBool "  (at least 500 of them were ordered)" (true, !hits >= 500)
      val () = checkInt "kboGt: subterm property and stability, 2000 cases"
                 (0, failures 2000 (fn () =>
                       let
                         val a = genTerm ["x", "y"] 3 and b = genTerm ["x", "y"] 2
                         val sub = genSubst ["x", "y"] 2
                       in
                         List.all (fn u => R.termEq u a orelse R.kboGt wts a u) (R.subterms a)
                         andalso (not (R.kboGt wts a b)
                                  orelse R.kboGt wts (R.apply sub a) (R.apply sub b))
                       end))
      val gsig = [("*", 2), ("i", 1), ("e", 0)]
      val () = checkBool "admissible: the group weights" (true, R.kboAdmissible gk gsig)
      val () = checkBool "admissible: the random-test weights" (true,
                 R.kboAdmissible wts [("f", 2), ("g", 1), ("h", 3), ("a", 0), ("b", 0)])
      val () = checkBool "not admissible: variable weight 0" (false,
                 R.kboAdmissible {weight = #weight gk, varWeight = 0, prec = groupPrec} gsig)
      val () = checkBool "not admissible: a constant lighter than a variable" (false,
                 R.kboAdmissible {weight = fn _ => 0, varWeight = 1, prec = groupPrec} gsig)
      val () = checkBool "not admissible: a negative weight" (false,
                 R.kboAdmissible {weight = fn "*" => ~1 | _ => 1, varWeight = 1, prec = groupPrec} gsig)
      val () = checkBool "not admissible: the weight-0 unary symbol is not on top" (false,
                 R.kboAdmissible {weight = #weight gk, varWeight = 1,
                                  prec = R.precedenceOf ["*", "i", "e"]} gsig)
      val () = checkBool "not admissible: two weight-0 unary symbols" (false,
                 R.kboAdmissible {weight = #weight gk, varWeight = 1,
                                  prec = R.precedenceOf ["i", "j", "*", "e"]}
                                 (("j", 1) :: gsig))
      val () = checkBool "admissible: an empty signature" (true, R.kboAdmissible gk [])
      (* `prec` compares names, so it cannot put f/1 above f/2; with these
         weights f(x) > x holds but its instance f(f(a,a)) > f(a,a) does not *)
      val two = {weight = fn "f" => 0 | _ => 1, varWeight = 1, prec = R.precedenceOf ["f", "a"]}
      val () = checkBool "not admissible: the weight-0 unary symbol has a second arity" (false,
                 R.kboAdmissible two [("f", 1), ("f", 2), ("a", 0)])
      val () = checkBool "  in either order" (false,
                 R.kboAdmissible two [("f", 2), ("a", 0), ("f", 1)])
      val () = checkBool "  because the order is not stable there" (true,
                 R.kboGt two (T "f(x)") x andalso not (R.kboGt two (T "f(f(a,a))") (T "f(a,a)")))
      val () = checkBool "admissible: that symbol listed twice at one arity" (true,
                 R.kboAdmissible two [("f", 1), ("a", 0), ("f", 1)])
      val () = checkBool "admissible: two arities where the unary one has a weight" (true,
                 R.kboAdmissible {weight = fn _ => 1, varWeight = 1, prec = #prec two}
                                 [("f", 1), ("f", 2), ("a", 0)])
    in
      ()
    end

  (* ---- rows 5, 12, 15: completion ---- *)

  (* what must hold of a `Completed` system *)
  fun convergent order eqs rs =
    let
      fun others r = List.filter (fn r' => R.ruleToString r' <> R.ruleToString r) rs
    in
      R.isLocallyConfluent 10000 rs = SOME true
      andalso List.all (fn (l, r) => order l r) rs
      andalso List.all R.isRule rs
      (* interreduced: no rule rewrites another's left side or any right side *)
      andalso List.all (fn (l, r) => not (isSome (R.rewrite1 (others (l, r)) l))
                                      andalso not (isSome (R.rewrite1 rs r))) rs
      andalso List.all (fn (a, b) => R.joinable rs a b) eqs
    end

  fun testsCompletion () =
    let
      val () = section "completeWith: outcomes"
      fun lpo names = R.lpoGt (R.precedenceOf names)
      fun run order steps eqs = R.completeWith {order = order, maxSteps = steps, maxRewrite = 10000, maxSize = 10000} eqs
      val pEqs = EQS ["p(x,y) = p(y,x)", "p(x,y) = s(s(s(s(c))))"]
      val () = checkBool "complete gives up on the commutative equation"
                 (false, isSome (R.complete (R.precedenceOf ["p", "s", "c"]) 100 pEqs))
      val () = checkString "completeWith sets it aside and finishes"
                 ("Completed {p(x,y) -> s(s(s(s(c))))}", oc2s (run (lpo ["p", "s", "c"]) 100 pEqs))
      val () = checkStringList "the trace of that run"
                 (["postpone p(x,y) = p(y,x)",
                   "orient p(x,y) = s(s(s(s(c)))) as p(x,y) -> s(s(s(s(c))))",
                   "delete p(x,y) = p(y,x)"],
                  List.map inf2s (#2 (R.completeTrace {order = lpo ["p", "s", "c"], maxSteps = 100,
                                                       maxRewrite = 100, maxSize = 10000} pEqs)))
      val () = checkString "an equation that stays unorientable is reported with the rules"
                 ("Unorientable {g(a) -> b} {f(x,y) = f(y,x)}",
                  oc2s (run (lpo ["g", "a", "b"]) 100 (EQS ["f(x,y) = f(y,x)", "g(a) = b"])))
      val () = checkString "no equations" ("Completed {}", oc2s (run (lpo []) 0 []))
      val () = checkString "trivial equations only" ("Completed {}",
                 oc2s (run (lpo []) 5 (EQS ["f(x) = f(x)", "a = a"])))
      val () = checkString "trivial equations are not work: maxSteps 0 is enough" ("Completed {}",
                 oc2s (run (lpo []) 0 (EQS ["f(x) = f(x)", "a = a"])))
      val () = checkString "maxSteps 0 with work to do"
                 ("StepLimit {} {a = b}", oc2s (run (lpo ["a", "b"]) 0 (EQS ["a = b"])))
      val () = checkString "negative maxSteps"
                 ("StepLimit {} {a = b}", oc2s (run (lpo ["a", "b"]) ~4 (EQS ["a = b"])))
      val () = checkString "maxSteps 1 is enough for one equation"
                 ("Completed {a -> b}", oc2s (run (lpo ["a", "b"]) 1 (EQS ["a = b"])))
      val () = checkString "copies and renamings of an equation count once"
                 ("Completed {f(x,y) -> x}",
                  oc2s (run (lpo ["f"]) 1 (EQS ["f(x,y) = x", "f(u,v) = u", "z = f(z,w)"])))
      val () = checkString "groups after 5 steps: rules so far and what is queued"
                 ("StepLimit {*(e,x) -> x; *(i(x),x) -> e; *(*(x,y),z) -> *(x,*(y,z)); "
                  ^ "*(i(x),*(x,y)) -> y; *(i(e),x) -> x} "
                  ^ "{x = *(i(i(x)),e); x = *(i(i(e)),x); *(x,y) = *(i(i(x)),y); "
                  ^ "x = *(i(*(y,z)),*(y,*(z,x)))}",
                  oc2s (run (R.lpoGt groupPrec) 5 groupEqs))
      (* Peano with c = 40 * 40: the product needs 32081 rewrite steps *)
      val forty = peano @ [(c "c", times (nat 40) (nat 40))]
      val pp = lpo ["c", "*", "+", "s", "0"]
      val () = checkBool "maxRewrite too small: StepLimit, with the equation still there"
                 (true,
                  case R.completeWith {order = pp, maxSteps = 100, maxRewrite = 1000, maxSize = 10000} forty of
                    R.StepLimit (rs, es) =>
                      List.length rs = 4 andalso List.exists (fn (a, b) => ts a = "c" orelse ts b = "c") es
                  | _ => false)
      val () = checkBool "maxRewrite large enough: completed, c -> 1600"
                 (true,
                  case R.completeWith {order = pp, maxSteps = 100, maxRewrite = 40000, maxSize = 10000} forty of
                    R.Completed rs =>
                      List.exists (fn (l, r) => ts l = "c" andalso R.termEq r (nat 1600)) rs
                  | _ => false)
      val () = checkBool "an order that raises is the only way an exception gets out"
                 (true,
                  (ignore (R.completeWith {order = fn _ => fn _ => raise Fail "order",
                                           maxSteps = 10, maxRewrite = 10, maxSize = 10000} (EQS ["a = b"])); false)
                  handle Fail _ => true)
      val () = checkString "an order that always says yes runs into the limits, no exception"
                 ("StepLimit", String.substring (oc2s (R.completeWith
                    {order = fn _ => fn _ => true, maxSteps = 30, maxRewrite = 30, maxSize = 10000}
                    (EQS ["f(x) = g(f(x))", "a = f(a)"])), 0, 9))

      val () = section "completeWith: maxSize"
      fun sized steps size order eqs =
        R.completeWith {order = order, maxSteps = steps, maxRewrite = 500, maxSize = size} eqs
      fun largest (rs, es) =
        List.foldl (fn ((a, b), m) => Int.max (m, Int.max (R.size a, R.size b))) 0 (rs @ es)
      (* these three equations grow rules and equations exponentially *)
      val grow = EQS ["h(h(y,a),h(x,x)) = f(h(a,y))", "h(a,x) = y", "f(h(x,x)) = f(f(x))"]
      val growOrder = lpo ["a", "f", "h"]
      val () = checkBool "growing terms: SizeLimit, and nothing above the limit is kept" (true,
                 case sized 1000000 1000 growOrder grow of
                   R.SizeLimit (rs, es) => largest (rs, es) <= 1000 andalso not (List.null es)
                 | _ => false)
      val () = checkBool "  with room for them the step limit comes first" (true,
                 case sized 11 100000 growOrder grow of
                   R.StepLimit (rs, es) => largest (rs, es) > 400
                 | _ => false)
      val ffgEqs = EQS ["f(f(x)) = g(x)"]
      val ffgOrder = lpo ["f", "g"]
      val () = checkStringList "the limit is exact: every term of this run has at most 4 nodes"
                 (["Completed {f(f(x)) -> g(x); f(g(x)) -> g(f(x))}",
                   "SizeLimit {f(f(x)) -> g(x)} {f(g(x)) = g(f(x))}", "SizeLimit {} {f(f(x)) = g(x)}"],
                  [oc2s (sized 100 4 ffgOrder ffgEqs), oc2s (sized 100 3 ffgOrder ffgEqs),
                   oc2s (sized 100 2 ffgOrder ffgEqs)])
      val maxI = ref (valOf Int.maxInt)
      val minI = ref (valOf Int.minInt)
      val () = checkStringList "limits at 0 and at the ends of int"
                 (["SizeLimit {} {a = b}", "SizeLimit {} {a = b}", "Completed {a -> b}", "Completed {}",
                   "StepLimit {} {a = b}"],
                  List.map oc2s [sized 9 0 (lpo ["a", "b"]) (EQS ["a = b"]),
                                 sized 9 (!minI) (lpo ["a", "b"]) (EQS ["a = b"]),
                                 sized 9 (!maxI) (lpo ["a", "b"]) (EQS ["a = b"]),
                                 sized 9 (!minI) (lpo []) [],
                                 sized 0 0 (lpo ["a", "b"]) (EQS ["a = b"])])
      (* c = k(d(d(d(a)))) passes through k of a term with 15 nodes *)
      val detour = EQS ["k(x) = b", "d(x) = h(x,x)", "c = k(d(d(d(a))))"]
      val detourOrder = lpo ["c", "k", "d", "h", "a", "b"]
      val () = checkStringList "a term on the way to a small normal form counts"
                 (["Completed {k(x) -> b; d(x) -> h(x,x); c -> b}",
                   "SizeLimit {k(x) -> b; d(x) -> h(x,x)} {c = k(d(d(d(a))))}"],
                  [oc2s (sized 100 16 detourOrder detour), oc2s (sized 100 15 detourOrder detour)])
      fun twoSteps cap =
        oc2s (R.completeWith {order = lpo ["c", "h", "d", "e", "a"], maxSteps = 100, maxRewrite = cap,
                              maxSize = 100} (EQS ["d(x) = e(x)", "c = h(d(a),d(a))"]))
      val () = checkStringList "maxRewrite is exact too: two steps are needed here"
                 (["Completed {d(x) -> e(x); c -> h(e(a),e(a))}",
                   "StepLimit {d(x) -> e(x)} {c = h(d(a),d(a))}"],
                  [twoSteps 2, twoSteps 1])
      val () = checkString "a symbol at two arities does not overlap with itself"
                 ("Completed {g(f(x)) -> a; f(x,y) -> b}",
                  oc2s (sized 100 100 (lpo ["g", "f", "a", "b"]) (EQS ["g(f(x)) = a", "f(x,y) = b"])))
      (* unifying these two left sides makes x40 a term of 2^41 - 1 nodes *)
      fun xs from = List.tabulate (40, fn i => v ("x" ^ Int.toString (i + from)))
      val p1 = R.App ("p", xs 1 @ xs 1)
      val p2 = R.App ("p", List.map (fn t => f2 "h" t t) (xs 0) @ xs 1)
      val pOrder = lpo ["p", "k", "h", "a", "b"]
      val () = checkBool "a critical pair with an exponential side is noticed, not built" (true,
                 case sized 100 5000 pOrder [(p1, c "a"), (p2, f1 "k" (v "x40"))] of
                   R.SizeLimit (_, es) => not (List.null es)
                 | _ => false)
      val () = checkBool "  and does no harm when the pair itself is small" (true,
                 case sized 100 5000 pOrder [(p1, c "a"), (p2, c "b")] of
                   R.Completed rs => List.length rs = 3
                                     andalso List.exists (fn r => R.ruleToString r = "a -> b") rs
                 | _ => false)
      val () = checkBool "a stopped group run can be taken up again from what it returns" (true,
                 case sized 2000 8 (R.lpoGt groupPrec) groupEqs of
                   R.SizeLimit (rs, es) =>
                     (case (sized 2000 1000 (R.lpoGt groupPrec) (rs @ es),
                            sized 2000 1000 (R.lpoGt groupPrec) groupEqs) of
                        (R.Completed a, R.Completed b) =>
                          sortStrings (List.map R.ruleToString a) = sortStrings (List.map R.ruleToString b)
                      | _ => false)
                 | _ => false)

      val () = section "completion corpus"
      val cfg = {order = R.lpoGt groupPrec, maxSteps = 2000, maxRewrite = 10000, maxSize = 10000}
      val left = R.completeWith cfg groupEqs
      val G = valOf (R.complete groupPrec 2000 groupEqs)
      val () = checkString "groups from the left axioms: ten rules, in the order made"
                 ("Completed {*(e,x) -> x; *(i(x),x) -> e; *(*(x,y),z) -> *(x,*(y,z)); "
                  ^ "*(i(x),*(x,y)) -> y; i(e) -> e; i(i(x)) -> x; *(x,i(x)) -> e; "
                  ^ "*(x,e) -> x; *(x,*(i(x),y)) -> y; i(*(x,y)) -> *(i(y),i(x))}",
                  oc2s left)
      fun ruleSet (R.Completed rs) = sortStrings (List.map R.ruleToString rs)
        | ruleSet _ = ["not completed"]
      val () = checkStringList "the same ten rules as complete" (sortStrings (List.map R.ruleToString G), ruleSet left)
      val () = checkBool "that system is convergent and interreduced" (true,
                 case left of R.Completed rs => convergent (R.lpoGt groupPrec) groupEqs rs | _ => false)
      val rightEqs = EQS ["*(x,e) = x", "*(x,i(x)) = e", "*(*(x,y),z) = *(x,*(y,z))"]
      val right = R.completeWith cfg rightEqs
      val () = checkStringList "groups from the right axioms: the same ten rules" (ruleSet left, ruleSet right)
      val () = checkBool "  and convergent for its own axioms" (true,
                 case right of R.Completed rs => convergent (R.lpoGt groupPrec) rightEqs rs | _ => false)
      val gk = {weight = fn "e" => 1 | _ => 0, varWeight = 1, prec = groupPrec}
      val viaKbo = R.completeWith {order = R.kboGt gk, maxSteps = 2000, maxRewrite = 10000, maxSize = 10000} groupEqs
      val () = checkStringList "groups under the Knuth-Bendix order: the same ten rules" (ruleSet left, ruleSet viaKbo)
      val () = checkBool "  and convergent, every rule decreasing in that order" (true,
                 case viaKbo of R.Completed rs => convergent (R.kboGt gk) groupEqs rs | _ => false)
      val monoidEqs = EQS ["*(e,x) = x", "*(x,e) = x", "*(*(x,y),z) = *(x,*(y,z))"]
      val monoid = R.completeWith cfg monoidEqs
      val () = checkString "monoids: the axioms are already complete"
                 ("Completed {*(x,e) -> x; *(e,x) -> x; *(*(x,y),z) -> *(x,*(y,z))}", oc2s monoid)
      val () = checkBool "  and convergent" (true,
                 case monoid of R.Completed rs => convergent (R.lpoGt groupPrec) monoidEqs rs | _ => false)
      val fg = lpo ["f", "g"]
      val ffg = R.completeWith {order = fg, maxSteps = 100, maxRewrite = 1000, maxSize = 10000} (EQS ["f(f(x)) = g(x)"])
      val () = checkString "f(f(x)) = g(x): one rule is deduced"
                 ("Completed {f(f(x)) -> g(x); f(g(x)) -> g(f(x))}", oc2s ffg)
      val () = checkBool "  and convergent" (true,
                 case ffg of R.Completed rs => convergent fg (EQS ["f(f(x)) = g(x)"]) rs | _ => false)
      val () = checkStringList "  its trace"
                 (["orient f(f(x)) = g(x) as f(f(x)) -> g(x)",
                   "deduce f(g(x)) = g(f(x))",
                   "orient f(g(x)) = g(f(x)) as f(g(x)) -> g(f(x))"],
                  List.map inf2s (#2 (R.completeTrace {order = fg, maxSteps = 100, maxRewrite = 1000, maxSize = 10000}
                                                      (EQS ["f(f(x)) = g(x)"]))))
      val idem = R.completeWith {order = fg, maxSteps = 100, maxRewrite = 1000, maxSize = 10000}
                   (EQS ["f(g(f(x))) = x"])
      val () = checkBool "f(g(f(x))) = x: completes to a convergent system" (true,
                 case idem of R.Completed rs => convergent fg (EQS ["f(g(f(x))) = x"]) rs | _ => false)
      (* groups where every element is its own inverse are commutative, and
         plain completion cannot finish: it derives x*y = y*x, keeps it
         aside, and goes on making rules until the step limit *)
      val bool2 = R.completeWith {order = R.lpoGt groupPrec, maxSteps = 60, maxRewrite = 10000, maxSize = 10000}
                    (groupEqs @ EQS ["*(x,x) = e"])
      val () = checkBool "groups with x*x = e: the step limit, with commutativity among the equations left"
                 (true,
                  case bool2 of
                    R.StepLimit (rs, es) =>
                      List.exists (fn p => eq2s p = "*(x,y) = *(y,x)") es
                      andalso List.exists (fn r => R.ruleToString r = "i(x) -> x") rs
                      andalso List.all (fn (l, r) => R.lpoGt groupPrec l r) rs
                  | _ => false)
      val (_, trace) = R.completeTrace cfg groupEqs
      fun count p = List.length (List.filter p trace)
      val () = checkIntList "the group run: orient, collapse, simplify, deduce, delete, postpone counts"
                 ([21, 11, 0, 53, 31, 0],
                  [count (fn R.Orient _ => true | _ => false),
                   count (fn R.Collapse _ => true | _ => false),
                   count (fn R.Simplify _ => true | _ => false),
                   count (fn R.Deduce _ => true | _ => false),
                   count (fn R.Delete _ => true | _ => false),
                   count (fn R.Postpone _ => true | _ => false)])
      val () = checkBool "rules made less rules collapsed is the size of the result" (true,
                 count (fn R.Orient _ => true | _ => false)
                 - count (fn R.Collapse _ => true | _ => false) = 10)
      val simp = R.completeTrace {order = lpo ["f", "g", "a", "k", "b"], maxSteps = 50, maxRewrite = 100, maxSize = 10000}
                   (EQS ["f = g(a)", "a = k(b,b)"])
      val () = checkString "a later rule simplifies an earlier right side"
                 ("Completed {f -> g(k(b,b)); a -> k(b,b)}", oc2s (#1 simp))
      val () = checkStringList "  and the trace says so"
                 (["orient f = g(a) as f -> g(a)", "orient a = k(b,b) as a -> k(b,b)",
                   "simplify f -> g(a) to f -> g(k(b,b))"],
                  List.map inf2s (#2 simp))
    in
      ()
    end

  (* ---- row 7: reading and writing ---- *)
  fun testsSyntax () =
    let
      val () = section "parseTerm, parseRule, parseEquation, parseRules"
      fun p vs str = opt2s (R.parseTerm vs str)
      val () = checkBool "declared names are variables, others constants" (true,
                 R.parseTerm ["x"] "f(x,y)" = SOME (R.App ("f", [R.Var "x", R.App ("y", [])])))
      val () = checkString "spaces, tabs and line ends" ("f(a,g(b))", p [] " f ( a ,\n\tg(b) )\r\n")
      val () = checkString "symbolic and digit names" ("+(0,*(s(0),x'))", p ["x'"] "+(0, *(s(0), x'))")
      val () = checkString "parentheses group" ("f(a)", p [] "((f((a))))")
      val () = checkBool "c() is a constant even when c is a variable" (true,
                 R.parseTerm ["c"] "f(c(),c)" = SOME (R.App ("f", [R.App ("c", []), R.Var "c"])))
      val () = checkBool "a variable name followed by ( is an application" (true,
                 R.parseTerm ["x"] "x(a)" = SOME (R.App ("x", [R.App ("a", [])])))
      val () = checkBool "names from criticalPairs read back" (true,
                 R.parseTerm ["@1_x"] "f(@1_x)" = SOME (R.App ("f", [R.Var "@1_x"])))
      val () = checkStringList "what is not a term"
                 (["NONE", "NONE", "NONE", "NONE", "NONE", "NONE", "NONE", "NONE", "NONE", "NONE"],
                  List.map (p ["x"]) ["", "f(", "f(a,)", "f(a))", "a b", "(a", "f(a;b)", "a -> b",
                                      "f[a]", "a = b"])
      val () = checkBool "parseRule" (true,
                 R.parseRule ["x"] "f(x) -> g(x,a)" = SOME (T "f(x)", T "g(x,a)"))
      val () = checkBool "parseRule wants one arrow" (true,
                 R.parseRule [] "a" = NONE andalso R.parseRule [] "a -> b -> c" = NONE
                 andalso R.parseRule [] "a = b" = NONE)
      val () = checkBool "parseEquation" (true,
                 R.parseEquation ["x"] "+(x,0) = x" = SOME (T "+(x,0)", x))
      val () = checkBool "parseEquation wants =" (true,
                 R.parseEquation [] "a -> b" = NONE andalso R.parseEquation [] "a" = NONE)
      val () = checkBool "== is an ordinary name" (true,
                 R.parseTerm [] "==(a,b)" = SOME (R.App ("==", [c "a", c "b"])))
      val () = checkString "parseRules: lines and semicolons"
                 ("f(x) -> a; g(a,b) -> f(a); a -> b",
                  case R.parseRules ["x"] "\n f(x) -> a ;; g(a,\n b) -> f(a)\n\na -> b\n" of
                    SOME rs => rs2s rs | NONE => "NONE")
      val () = checkBool "parseRules of an empty text" (true, R.parseRules [] " \n ; \n" = SOME [])
      val () = checkBool "parseRules: a rule may not break outside parentheses" (true,
                 R.parseRules [] "a ->\n b" = NONE)
      val () = checkBool "parseRules: two rules need a separator" (true, R.parseRules [] "a -> b c -> d" = NONE)

      val () = section "parse errors carry the offset"
      fun err parse str =
        case parse str of
          R.Parsed _ => "parsed"
        | R.ParseError {offset, message} => Int.toString offset ^ ": " ^ message
      val plainSyn = {vars = ["x"], infixes = []}
      val () = checkString "end of input" ("2: expected a term", err (R.parseTermWith plainSyn) "f(")
      val () = checkString "empty input" ("0: expected a term", err (R.parseTermWith plainSyn) "")
      val () = checkString "a character outside the syntax" ("4: unexpected character",
                 err (R.parseTermWith plainSyn) "f(a,\"b\")")
      val () = checkString "a non-ASCII byte" ("2: unexpected character",
                 err (R.parseTermWith plainSyn) ("f(" ^ String.str (Char.chr 200) ^ ")"))
      val () = checkString "missing )" ("5: expected , or )", err (R.parseTermWith plainSyn) "f(a,b")
      val () = checkString "missing ) of a group" ("3: expected )", err (R.parseTermWith plainSyn) "(a b)")
      val () = checkString "trailing input" ("5: unexpected input after the end",
                 err (R.parseTermWith plainSyn) "f(a) b")
      val () = checkString "rule without arrow" ("5: expected ->", err (R.parseRuleWith plainSyn) "f(a) ")
      val () = checkString "equation without =" ("2: expected =", err (R.parseEquationWith plainSyn) "a -> b")
      val () = checkString "rules: the second entry is bad" ("11: expected ->",
                 err (R.parseRulesWith plainSyn) "a -> b\nc   ; d -> e")
      val () = checkString "rules: junk after a rule" ("7: expected ; or a line end",
                 err (R.parseRulesWith plainSyn) "a -> b c")

      val () = checkString "a bad character after an earlier error: the earlier one is reported"
                 ("2: unexpected input after the end", err (R.parseTermWith plainSyn) "a b {")
      val () = checkString "  also in a later rule" ("2: expected ->", err (R.parseRulesWith plainSyn) "a b -> c\n[")
      val () = checkStringList "  and a bad character that is the first error, wherever it stands"
                 (["0: unexpected character", "2: unexpected character", "2: unexpected character",
                   "4: unexpected character", "3: unexpected character"],
                  [err (R.parseTermWith plainSyn) "{", err (R.parseTermWith plainSyn) "a {",
                   err (R.parseTermWith plainSyn) "f({", err (R.parseTermWith plainSyn) "f(a {",
                   err (R.parseTermWith plainSyn) "(a { b"])
      val () = checkStringList "  in rules and equations too"
                 (["2: unexpected character", "5: unexpected character", "7: unexpected character",
                   "7: unexpected character", "4: unexpected character"],
                  [err (R.parseRulesWith plainSyn) "a [ b", err (R.parseRulesWith plainSyn) "a -> ]",
                   err (R.parseRulesWith plainSyn) "a -> b [", err (R.parseRulesWith plainSyn) "a -> b\n\"",
                   err (R.parseEquationWith plainSyn) "a = }"])

      val () = section "infix operators"
      val ops = [{sym = "+", prec = 6, assoc = R.LEFT}, {sym = "-", prec = 6, assoc = R.LEFT},
                 {sym = "*", prec = 7, assoc = R.LEFT}, {sym = "^", prec = 8, assoc = R.RIGHT},
                 {sym = "::", prec = 5, assoc = R.RIGHT}, {sym = "and", prec = 3, assoc = R.LEFT}]
      val syn = {vars = ["x", "y", "z"], infixes = ops}
      fun pi str = case R.parseTermWith syn str of
                     R.Parsed t => ts t
                   | R.ParseError {offset, message} => Int.toString offset ^ ": " ^ message
      val () = checkString "higher precedence binds tighter" ("+(x,*(y,z))", pi "x + y * z")
      val () = checkString "and on the other side" ("+(*(x,y),z)", pi "x * y + z")
      val () = checkString "left association" ("-(+(-(x,y),z),x)", pi "x - y + z - x")
      val () = checkString "right association" ("^(x,^(y,z))", pi "x ^ y ^ z")
      val () = checkString "parentheses override" ("*(+(x,y),z)", pi "(x + y) * z")
      val () = checkString "prefix form still reads" ("+(x,*(y,z))", pi "+(x, y * z)")
      val () = checkString "an operator name alone is a constant" ("f(+,*(+,x))", pi "f(+, + * x)")
      val () = checkString "a word operator" ("and(+(x,y),z)", pi "x + y and z")
      val () = checkString "operators inside arguments" ("f(+(x,y),::(x,::(y,z)))", pi "f(x + y, x :: y :: z)")
      val () = checkString "a missing right operand" ("4: expected a term", pi "x + ")
      val () = checkString "two operands in a row" ("2: unexpected input after the end", pi "x y")
      val () = checkBool "rules and equations with operators" (true,
                 R.parseRuleWith syn "x * (y + z) -> x * y + x * z"
                   = R.Parsed (T "*(x,+(y,z))", T "+(*(x,y),*(x,z))")
                 andalso R.parseEquationWith syn "x + y = y + x" = R.Parsed (T "+(x,y)", T "+(y,x)"))
      val () = checkBool "without a declaration an operator between terms is an error" (true,
                 R.parseTerm ["x", "y"] "x + y" = NONE)
      fun si str = R.toStringInfix ops (T str)
      val () = checkString "toStringInfix: no needless parentheses" ("x + y * z", si "+(x,*(y,z))")
      val () = checkString "toStringInfix: needed on the left" ("(x + y) * z", si "*(+(x,y),z)")
      val () = checkString "toStringInfix: left association" ("x - y - z", si "-(-(x,y),z)")
      val () = checkString "toStringInfix: against the association" ("x - (y - z)", si "-(x,-(y,z))")
      val () = checkString "toStringInfix: right association" ("x ^ y ^ z", si "^(x,^(y,z))")
      val () = checkString "toStringInfix: against it" ("(x ^ y) ^ z", si "^(^(x,y),z)")
      val () = checkString "toStringInfix: other arities stay prefix" ("+(x) + +(x,y,z)", si "+(+(x),+(x,y,z))")
      val () = checkString "toStringInfix: inside a prefix application" ("f(x + y,g(x * y))", si "f(+(x,y),g(*(x,y)))")
      val () = checkString "toStringInfix: the first declaration of a symbol counts" ("x + (y + z)",
                 R.toStringInfix [{sym = "+", prec = 1, assoc = R.LEFT}, {sym = "+", prec = 1, assoc = R.RIGHT}]
                                 (T "+(x,+(y,z))"))
      (* random terms over operators (at any arity) and ordinary symbols *)
      fun genOp depth =
        if depth <= 0 then (case rnd 5 of 0 => x | 1 => y | 2 => c "a" | 3 => c "+" | _ => c "^")
        else
          case rnd 9 of
            0 => f1 (pick ["g", "+", "and"]) (genOp (depth - 1))
          | 1 => R.App (pick ["h", "*"], [genOp (depth - 1), genOp (depth - 1), genOp (depth - 1)])
          | 2 => genOp 0
          | 3 => f2 "f" (genOp (depth - 1)) (genOp (depth - 1))
          | _ => f2 (pick ["+", "-", "*", "^", "::", "and"]) (genOp (depth - 1)) (genOp (depth - 1))
      val () = checkInt "parseTermWith reads toStringInfix back, 4000 terms"
                 (0, failures 4000 (fn () =>
                       let val t = genOp 5
                       in R.parseTermWith syn (R.toStringInfix ops t) = R.Parsed t end))
      val () = checkInt "and toString, with and without the declarations, 2000 terms"
                 (0, failures 2000 (fn () =>
                       let val t = genOp 5
                       in R.parseTermWith syn (ts t) = R.Parsed t
                          andalso R.parseTerm ["x", "y", "z"] (ts t) = SOME t
                       end))
      val mixed = [{sym = "<", prec = 4, assoc = R.LEFT}, {sym = ">", prec = 4, assoc = R.RIGHT},
                   {sym = "!", prec = ~2, assoc = R.RIGHT}, {sym = "?", prec = ~2, assoc = R.LEFT}]
      fun genMixed depth =
        if depth <= 0 then (if rnd 2 = 0 then x else c "a")
        else f2 (pick ["<", ">", "!", "?"]) (genMixed (depth - 1 - rnd 2)) (genMixed (depth - 1 - rnd 2))
      val () = checkInt "left and right operators of one precedence, negative precedences, 3000 terms"
                 (0, failures 3000 (fn () =>
                       let val t = genMixed 5
                       in R.parseTermWith {vars = ["x"], infixes = mixed} (R.toStringInfix mixed t)
                          = R.Parsed t
                       end))
      val () = checkStringList "one precedence, both associativities: parentheses where needed"
                 (["a > b < a", "(a > b) < a", "a < b > a", "a < (b > a)"],
                  List.map (fn s => R.toStringInfix mixed (T s))
                           [">(a,<(b,a))", "<(>(a,b),a)", ">(<(a,b),a)", "<(a,>(b,a))"])
      (* drop each pair of parentheses in turn: the text must then read as
         something else *)
      fun needless t str =
        let
          val n = String.size str
          fun close i d =
            case String.sub (str, i) of
              #"(" => close (i + 1) (d + 1)
            | #")" => if d = 1 then i else close (i + 1) (d - 1)
            | _ => close (i + 1) d
          fun without i j =
            String.concat [String.substring (str, 0, i), String.substring (str, i + 1, j - i - 1),
                           String.extract (str, j + 1, NONE)]
          fun go i =
            i < n andalso
            ((String.sub (str, i) = #"("
              andalso R.parseTermWith {vars = ["x"], infixes = mixed} (without i (close i 0)) = R.Parsed t)
             orelse go (i + 1))
        in
          go 0
        end
      val () = checkInt "no pair of parentheses can be dropped, 2000 terms"
                 (0, failures 2000 (fn () =>
                       let val t = genMixed 5
                       in not (needless t (R.toStringInfix mixed t))
                       end))
      val () = checkInt "no input makes the parsers raise: 4000 random strings"
                 (0, failures 4000 (fn () =>
                       let
                         val alphabet = "((),,;; \n->=+*xyfa@'_^"
                         val str = String.implode (List.tabulate (rnd 24, fn _ =>
                                     String.sub (alphabet, rnd (String.size alphabet))))
                       in
                         (ignore (R.parseTermWith syn str); ignore (R.parseRuleWith syn str);
                          ignore (R.parseEquationWith syn str); ignore (R.parseRulesWith syn str);
                          ignore (R.parseRules ["x"] str); true)
                         handle _ => false
                       end))
      val maxP = ref (valOf Int.maxInt)
      val edge = [{sym = "+", prec = !maxP, assoc = R.LEFT}, {sym = "*", prec = ~(!maxP), assoc = R.RIGHT}]
      val () = checkBool "precedences at the ends of int" (true,
                 R.parseTermWith {vars = ["x"], infixes = edge} "x * x + x * x + x"
                 = R.Parsed (T "*(x,*(+(x,x),+(x,x)))"))
    in
      ()
    end

  (* ---- large inputs: every new function on 100,000 nodes ---- *)
  fun testsLarge () =
    let
      val () = section "large inputs (100,000 nodes deep, and 100,000 arguments)"
      val deep = chain big                       (* s(s(...s(0))) *)
      val deepX = let fun go (0, t) = t | go (k, t) = go (k - 1, s t) in go (big, x) end
      val flat = wide big                        (* w(a,a,...,a) *)
      val () = checkBool "compare" (true,
                 R.compare (deep, deep) = EQUAL andalso R.compare (deep, deepX) = GREATER
                 andalso R.compare (flat, wide (big - 1)) = GREATER)
      val () = checkInt "subterms (deep)" (big + 1, List.length (R.subterms deep))
      val () = checkInt "subterms (wide)" (big + 1, List.length (R.subterms flat))
      val () = checkStringList "symbols" (["0", "s"], R.symbols deep)
      val () = checkBool "arities and wellFormed" (true,
                 R.arities [deep, flat] = [("0", 0), ("a", 0), ("s", 1), ("w", big)]
                 andalso R.wellFormed (R.arities [deep]) deep
                 andalso not (R.wellFormed (R.arities [deep]) flat))
      val () = checkBool "rule predicates" (true,
                 R.isRule (deepX, x) andalso R.isCollapsing (deepX, x) andalso not (R.isDuplicating (deepX, x))
                 andalso R.isGroundRule (flat, deep) andalso R.isLeftLinear [(deepX, x), (flat, deep)]
                 andalso not (R.isErasing (deepX, x)))
      val () = checkInt "ruleToString" (3 * big + 1 + 4 + 2 * big + 2, String.size (R.ruleToString (deep, flat)))
      val () = checkBool "isInstance, isVariant, ruleSubsumes" (true,
                 R.isInstance deep deepX andalso not (R.isInstance deepX deep)
                 andalso R.isVariant deepX (R.apply [("x", y)] deepX)
                 andalso R.ruleSubsumes (deepX, x) (deep, zero))
      val () = checkBool "renameApart" (true,
                 R.vars (R.renameApart ["x"] deepX) = ["x_1"])
      val () = checkBool "lgg" (true,
                 R.isVariant (R.lgg deep deepX) deepX andalso R.termEq (R.lgg flat flat) flat)
      (* 100,000 different variables *)
      val manyVars = R.App ("w", List.tabulate (big, fn i => v ("v" ^ Int.toString i)))
      val () = checkBool "100,000 variables: isVariant, isInstance, renameApart, rule predicates" (true,
                 R.isInstance flat manyVars andalso not (R.isVariant flat manyVars)
                 andalso R.isVariant manyVars (R.renameApart ["v7", "v99999"] manyVars)
                 andalso R.isRule (manyVars, manyVars) andalso R.isLeftLinear [(manyVars, x)]
                 andalso R.isErasing (manyVars, x) andalso not (R.isDuplicating (manyVars, manyVars)))
      val () = checkInt "positions (wide)" (big + 1, List.length (R.positions flat))
      val bottom = List.tabulate (big, fn _ => 0)
      val () = checkBool "subtermAt and replaceAt at depth 100,000" (true,
                 sameOpt (R.subtermAt deep bottom, SOME zero)
                 andalso sameOpt (R.replaceAt deep bottom x, SOME deepX)
                 andalso sameOpt (R.subtermAt flat [big - 1], SOME (c "a"))
                 andalso not (isSome (R.subtermAt flat [big])))
      val toB = [(c "a", c "b")]
      val () = checkBool "rewriteAt" (true,
                 sameOpt (R.rewriteAt (zero, x) bottom deep, SOME deepX)
                 andalso isSome (R.rewriteAt (List.hd toB) [big - 1] flat))
      val () = checkInt "redexes (wide: one per argument)" (big, List.length (R.redexes toB flat))
      val () = checkBool "redexes and reducts (deep: one at the bottom)" (true,
                 R.redexes [(zero, x)] deep = [(bottom, 0)]
                 andalso (case R.reducts [(zero, x)] deep of [t] => R.termEq t deepX | _ => false))
      val () = checkBool "normalizeTrace" (true,
                 case R.normalizeTrace 5 [(zero, x)] deep of
                   SOME [(p, 0, t)] => p = bottom andalso R.termEq t deepX
                 | _ => false)
      val () = checkBool "joinableWithin" (true, R.joinableWithin 2 [(zero, x)] deep deepX)
      val allB = R.App ("w", List.tabulate (big, fn _ => c "b"))
      val () = checkBool "the four strategies, one step" (true,
                 List.all (fn st => isSome (R.rewrite1With st toB flat) andalso
                                    sameOpt (R.rewrite1With st [(zero, x)] deep, SOME deepX))
                          [R.LeftmostOutermost, R.LeftmostInnermost, R.ParallelOutermost, R.ParallelInnermost]
                 andalso sameOpt (R.rewrite1With R.ParallelOutermost toB flat, SOME allB)
                 andalso sameOpt (R.rewrite1With R.ParallelInnermost toB flat, SOME allB))
      val () = checkBool "normalizeWith: a parallel step does all 100,000 at once" (true,
                 sameOpt (R.normalizeWith R.ParallelInnermost 1 toB flat, SOME allB)
                 andalso sameOpt (R.normalizeWith R.ParallelOutermost 1 toB flat, SOME allB))
      (* 50,000 + 50,000 by the two addition rules: 50,001 steps *)
      val half = chain (big div 2)
      val addRules = List.take (peano, 2)
      val ix = R.compile addRules
      val () = checkBool "normalizeInnermost: 50,001 steps on a term of 100,000 nodes" (true,
                 sameOpt (R.normalizeInnermost (big div 2 + 1) ix (plus half half), SOME deep)
                 andalso not (isSome (R.normalizeInnermost (big div 2) ix (plus half half))))
      val () = checkBool "normalizeWith LeftmostInnermost on the same" (true,
                 sameOpt (R.normalizeWith R.LeftmostInnermost big addRules (plus half half), SOME deep))
      val () = checkBool "normalizeIndexed (a few steps on the deep term)" (true,
                 sameOpt (R.normalizeIndexed 3 ix (plus (nat 2) deep), SOME (s (s deep))))
      val () = checkBool "compile: 100,000 rules" (true,
                 let
                   val rules = List.tabulate (big, fn i => (f1 ("k" ^ Int.toString i) x, x))
                   val ixBig = R.compile rules
                 in
                   List.length (R.indexRules ixBig) = big
                   andalso sameOpt (R.normalizeInnermost 10 ixBig (f1 "k99999" (f1 "k0" (c "a"))), SOME (c "a"))
                 end)
      val kw = {weight = fn _ => 1, varWeight = 1, prec = R.precedenceOf ["w", "s", "a", "0"]}
      val () = checkBool "kboGt" (true,
                 R.kboGt kw (s deep) deep andalso not (R.kboGt kw deep (s deep))
                 andalso not (R.kboGt kw deep deepX) andalso not (R.kboGt kw deepX deep)
                 andalso R.kboGt kw (R.App ("w", List.tabulate (big, fn i => if i = big - 1 then s zero else c "a")))
                                    flat
                 andalso not (R.kboGt kw flat flat))
      (* equal weights all the way down: decided at the bottom *)
      val kw0 = {weight = fn _ => 1, varWeight = 1, prec = R.precedenceOf ["b", "a"]}
      fun tower leaf = let fun go (0, t) = t | go (k, t) = go (k - 1, f2 "f" (c "a") t) in go (big div 2, leaf) end
      val () = checkBool "kboGt: two terms that differ only at depth 50,000" (true,
                 R.kboGt kw0 (tower (c "b")) (tower (c "a"))
                 andalso not (R.kboGt kw0 (tower (c "a")) (tower (c "b"))))
      val () = checkBool "kboAdmissible: 100,000 symbols" (true,
                 R.kboAdmissible kw (List.tabulate (big, fn i => ("k" ^ Int.toString i, i mod 3))))
      val () = checkBool "allCriticalPairs and the checks on 300 rules" (true,
                 let val rules = List.tabulate (300, fn i => (f1 ("k" ^ Int.toString i) x, x))
                 in List.null (R.allCriticalPairs rules) andalso R.isOrthogonal rules
                    andalso R.isOverlay rules
                    andalso R.isLocallyConfluent 10 rules = SOME true
                 end)
      val () = checkBool "domain and restrict: 100,000 bindings" (true,
                 let val sub = List.tabulate (big, fn i => ("v" ^ Int.toString i, zero))
                 in List.length (R.domain sub) = big
                    andalso List.length (R.restrict (List.map (fn (k, _) => k) sub) sub) = big
                 end)

      val deepText = R.toStringInfix [] deep
      val () = checkBool "parseTerm: 100,000 nested applications" (true,
                 sameOpt (R.parseTerm [] deepText, SOME deep))
      val () = checkBool "parseTerm: 100,000 arguments" (true,
                 sameOpt (R.parseTerm [] (R.toStringInfix [] flat), SOME flat))
      val () = checkBool "parseTerm: 100,000 nested parentheses" (true,
                 sameOpt (R.parseTerm [] (String.concat (List.tabulate (big, fn _ => "(")) ^ "a"
                                          ^ String.concat (List.tabulate (big, fn _ => ")"))),
                          SOME (c "a")))
      val () = checkBool "parseTerm: 100,000 unclosed parentheses is an error at the end" (true,
                 case R.parseTermWith {vars = [], infixes = []}
                        (String.concat (List.tabulate (big, fn _ => "f("))) of
                   R.ParseError {offset, ...} => offset = 2 * big
                 | _ => false)
      val plusOp = [{sym = "+", prec = 6, assoc = R.LEFT}]
      val sumL = let fun go (0, t) = t | go (k, t) = go (k - 1, plus t x) in go (big, x) end
      val sumR = let fun go (0, t) = t | go (k, t) = go (k - 1, plus x t) in go (big, x) end
      val textL = R.toStringInfix plusOp sumL
      val textR = R.toStringInfix plusOp sumR
      val () = checkInt "toStringInfix: a left-nested sum of 100,001 terms has no parentheses"
                 (4 * big + 1, String.size textL)
      val () = checkInt "toStringInfix: the right-nested one has 100,000 pairs"
                 (6 * big - 1, String.size textR)
      val () = checkBool "and both read back" (true,
                 R.parseTermWith {vars = ["x"], infixes = plusOp} textL = R.Parsed sumL
                 andalso R.parseTermWith {vars = ["x"], infixes = plusOp} textR = R.Parsed sumR)
      val manyRules = String.concat (List.tabulate (big div 4, fn i =>
                        "k" ^ Int.toString i ^ "(x) -> x\n"))
      val () = checkInt "parseRules: 25,000 lines" (big div 4,
                 case R.parseRules ["x"] manyRules of SOME rs => List.length rs | NONE => ~1)
    in
      ()
    end

  (* ---- row 16: unification and matching properties ---- *)
  fun testsProperties () =
    let
      val () = section "unification and matching: properties"
      (* turn some subterms of a ground term into fresh variables; returns
         the pattern and the substitution that gives the ground term back *)
      fun abstract prefix ground =
        let
          val n = ref 0
          val sub = ref []
          fun go t =
            if rnd 4 = 0 then
              let val name = prefix ^ Int.toString (!n)
              in n := !n + 1; sub := (name, t) :: !sub; v name end
            else
              case t of
                R.App (f, args) => R.App (f, List.map go args)
              | _ => t
          val pat = go ground
        in
          (pat, !sub)
        end
      val () = checkInt "two patterns of one ground term unify, and the unifier is most general, 2000 cases"
                 (0, failures 2000 (fn () =>
                       let
                         val ground = genTerm [] 4
                         val (a, sa) = abstract "p" ground
                         val (b, sb) = abstract "q" ground
                       in
                         case R.unify a b of
                           NONE => false
                         | SOME m =>
                             let val ma = R.apply m a
                             in
                               R.termEq ma (R.apply m b)
                               andalso R.termEq (R.apply m ma) ma
                               andalso R.termEq (R.apply (sa @ sb) ma) ground
                             end
                       end))
      val solved = ref 0
      val () = checkInt "unify on random pairs: a result unifies and is idempotent; unifyAll agrees, 3000 pairs"
                 (0, failures 3000 (fn () =>
                       let
                         val a = genTerm ["x", "y", "z"] 3 and b = genTerm ["x", "y", "z"] 3
                       in
                         case (R.unify a b, R.unifyAll [(a, b)]) of
                           (NONE, NONE) => true
                         | (SOME m, SOME m') =>
                             (solved := !solved + 1;
                              R.termEq (R.apply m a) (R.apply m b)
                              andalso R.termEq (R.apply m (R.apply m a)) (R.apply m a)
                              andalso R.termEq (R.apply m' a) (R.apply m' b))
                         | _ => false
                       end))
      val () = checkBool "  (at least 200 of them unified)" (true, !solved >= 200)
      val () = checkInt "match finds the instance, 3000 cases"
                 (0, failures 3000 (fn () =>
                       let
                         val p = genTerm ["x", "y", "z"] 3
                         val t = R.apply (genSubst ["x", "y", "z"] 2) p
                       in
                         case R.match p t of
                           NONE => false
                         | SOME m => R.termEq (R.apply m p) t
                       end))
    in
      ()
    end

  fun extra () =
    (testsOld (); testsTerms (); testsRewriting (); testsOrders (); testsCompletion ();
     testsSyntax (); testsProperties (); testsLarge ())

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
      val () = extra ()
    in
      Harness.run ()
    end

  val run = runAll
end
