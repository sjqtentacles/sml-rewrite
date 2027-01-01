(* demo.sml - unification, Peano normalisation, and Knuth-Bendix completion of
   the group axioms.  Deterministic: identical output on every run and on both
   compilers. *)

structure R = Rewrite

fun v s = R.Var s
fun c s = R.App (s, [])
fun f1 s a = R.App (s, [a])
fun f2 s a b = R.App (s, [a, b])
val x = v "x" and y = v "y" and z = v "z"

fun ruleStr (l, r) = R.toString l ^ " -> " ^ R.toString r

val () = print "Unification:\n"
val a = f2 "f" x (c "b")
val b = f2 "f" (c "a") y
val () = print ("  f(x,b) =?= f(a,y) : "
                ^ (case R.unify a b of
                     NONE => "no unifier"
                   | SOME s => "x=" ^ R.toString (R.apply s x)
                               ^ ", y=" ^ R.toString (R.apply s y)) ^ "\n")
val () = print ("  x =?= f(x)        : "
                ^ (case R.unify x (f1 "f" x) of
                     NONE => "no unifier (occurs check)" | SOME _ => "?!") ^ "\n")

(* Peano arithmetic *)
val zero = c "0"
fun s t = f1 "s" t
fun nat 0 = zero | nat n = s (nat (n - 1))
fun plus p q = f2 "+" p q
fun times p q = f2 "*" p q
val peano =
  [ (plus zero y, y)
  , (plus (s x) y, s (plus x y))
  , (times zero y, zero)
  , (times (s x) y, plus (times x y) y) ]
fun showNat t =
  let fun count (R.App ("0", [])) n = n
        | count (R.App ("s", [u])) n = count u (n + 1)
        | count _ n = n
  in Int.toString (count t 0) end

val () = print "\nPeano normalisation:\n"
val () = print ("  2 + 3 = " ^ showNat (R.normalize peano (plus (nat 2) (nat 3))) ^ "\n")
val () = print ("  2 * 3 = " ^ showNat (R.normalize peano (times (nat 2) (nat 3))) ^ "\n")

(* group axioms *)
val e = c "e"
fun inv t = f1 "i" t
fun mul p q = f2 "*" p q
val groupEqs =
  [ (mul e x, x)
  , (mul (inv x) x, e)
  , (mul (mul x y) z, mul x (mul y z)) ]
val prec = R.precedenceOf ["i", "*", "e"]

val () = print "\nKnuth-Bendix completion of the group axioms (i > * > e):\n"
val () =
  case R.complete prec 2000 groupEqs of
    NONE => print "  completion failed\n"
  | SOME rules =>
      (print ("  completed to " ^ Int.toString (List.length rules) ^ " rules:\n");
       List.app (fn r => print ("    " ^ ruleStr r ^ "\n")) rules;
       print "  derived identities (equal normal forms):\n";
       print ("    x*e = x        : " ^ Bool.toString (R.joinable rules (mul x e) x) ^ "\n");
       print ("    x*i(x) = e     : " ^ Bool.toString (R.joinable rules (mul x (inv x)) e) ^ "\n");
       print ("    i(i(x)) = x    : " ^ Bool.toString (R.joinable rules (inv (inv x)) x) ^ "\n");
       print ("    i(x*y)=i(y)*i(x): " ^ Bool.toString (R.joinable rules (inv (mul x y)) (mul (inv y) (inv x))) ^ "\n"))

(* ---- reading and writing terms ---- *)

val ops = [ {sym = "+", prec = 6, assoc = R.LEFT}, {sym = "*", prec = 7, assoc = R.LEFT} ]
val syn = {vars = ["x", "y", "z"], infixes = ops}
val show = R.toStringInfix ops

val () = print "\nParsing with infix operators (x, y, z are variables):\n"
val ring =
  case R.parseRulesWith syn "0 + x -> x\ns(x) + y -> s(x + y)\n0 * x -> 0\ns(x) * y -> x * y + y" of
    R.Parsed rs => rs
  | R.ParseError {offset, message} =>
      (print ("  error at " ^ Int.toString offset ^ ": " ^ message ^ "\n"); [])
val () = List.app (fn (l, r) => print ("  " ^ show l ^ " -> " ^ show r
                                       ^ "      (" ^ R.ruleToString (l, r) ^ ")\n")) ring
val () =
  case R.parseTermWith syn "s(0) * (x + " of
    R.Parsed _ => ()
  | R.ParseError {offset, message} =>
      print ("  \"s(0) * (x + \" : error at " ^ Int.toString offset ^ ": " ^ message ^ "\n")

(* ---- positions, traces, strategies ---- *)

fun posStr p = "[" ^ String.concatWith "," (List.map Int.toString p) ^ "]"
val start = case R.parseTermWith syn "s(0) * s(0) + 0" of R.Parsed t => t | _ => zero

val () = print ("\nRewriting " ^ show start ^ " step by step (position, rule number, result):\n")
val () =
  case R.normalizeTrace 100 ring start of
    NONE => print "  more than 100 steps\n"
  | SOME steps =>
      List.app (fn (p, i, t) =>
                   print ("  at " ^ posStr p ^ " by rule " ^ Int.toString i ^ ": " ^ show t ^ "\n")) steps
val () = print ("  redexes of the start term: "
                ^ String.concatWith " " (List.map (fn (p, i) => posStr p ^ "/" ^ Int.toString i)
                                                  (R.redexes ring start)) ^ "\n")

val () = print "\nOne step of f(d(a),d(a)) under d(x) -> f(x,x), a -> b:\n"
val dup = valOf (R.parseRules ["x"] "d(x) -> f(x,x); a -> b")
val fda = valOf (R.parseTerm [] "f(d(a),d(a))")
val () =
  List.app (fn (name, st) =>
               print ("  " ^ name ^ ": "
                      ^ (case R.rewrite1With st dup fda of SOME t => R.toString t | NONE => "-") ^ "\n"))
           [ ("leftmost-outermost", R.LeftmostOutermost), ("leftmost-innermost", R.LeftmostInnermost),
             ("parallel-outermost", R.ParallelOutermost), ("parallel-innermost", R.ParallelInnermost) ]

(* ---- joinability and critical pairs ---- *)

val abc = valOf (R.parseRules [] "a -> b; a -> c")
val () = print "\nThe system a -> b, a -> c:\n"
val () = print ("  joinable a c (equal normal forms)  : "
                ^ Bool.toString (R.joinable abc (c "a") (c "c")) ^ "\n")
val () = print ("  joinableWithin 1 a c (real search) : "
                ^ Bool.toString (R.joinableWithin 1 abc (c "a") (c "c")) ^ "\n")
val () = print ("  critical pairs                     : "
                ^ String.concatWith "; " (List.map (fn (p, q) => R.toString p ^ " = " ^ R.toString q)
                                                   (R.allCriticalPairs abc)) ^ "\n")
val () = print ("  locally confluent                  : "
                ^ (case R.isLocallyConfluent 100 abc of
                     SOME b => Bool.toString b | NONE => "unknown") ^ "\n")

(* ---- completion that reports ---- *)

fun eqStr (p, q) = R.toString p ^ " = " ^ R.toString q
fun report outcome =
  case outcome of
    R.Completed rs =>
      (print ("  completed, " ^ Int.toString (List.length rs) ^ " rules\n");
       List.app (fn r => print ("    " ^ R.ruleToString r ^ "\n")) rs)
  | R.Unorientable (rs, es) =>
      (print ("  stopped: " ^ Int.toString (List.length es) ^ " equation(s) cannot be oriented\n");
       List.app (fn r => print ("    rule     " ^ R.ruleToString r ^ "\n")) rs;
       List.app (fn q => print ("    equation " ^ eqStr q ^ "\n")) es)
  | R.StepLimit (rs, es) =>
      print ("  step limit: " ^ Int.toString (List.length rs) ^ " rules so far, "
             ^ Int.toString (List.length es) ^ " equations left\n")
  | R.SizeLimit (rs, es) =>
      print ("  size limit: " ^ Int.toString (List.length rs) ^ " rules so far, "
             ^ Int.toString (List.length es) ^ " equations left\n")

val () = print "\nGroup axioms under the Knuth-Bendix order (e weighs 1, i and * weigh 0):\n"
val kbo = {weight = fn "e" => 1 | _ => 0, varWeight = 1, prec = prec}
val () = print ("  weights admissible: "
                ^ Bool.toString (R.kboAdmissible kbo (R.arities (List.map (fn (l, _) => l) groupEqs))) ^ "\n")
val () = report (R.completeWith {order = R.kboGt kbo, maxSteps = 2000, maxRewrite = 10000, maxSize = 1000} groupEqs)

val () = print "\nAn equation that cannot be oriented at first (p > s > c):\n"
val pq = List.mapPartial (R.parseEquation ["x", "y"]) ["p(x,y) = p(y,x)", "p(x,y) = s(s(c))"]
val psc = R.precedenceOf ["p", "s", "c"]
val () = print ("  complete    : " ^ (case R.complete psc 100 pq of NONE => "NONE" | SOME _ => "SOME") ^ "\n")
val (outcome, steps) = R.completeTrace {order = R.lpoGt psc, maxSteps = 100, maxRewrite = 1000, maxSize = 1000} pq
val () =
  List.app (fn step =>
               print ("  " ^ (case step of
                                R.Postpone q => "postpone " ^ eqStr q
                              | R.Orient (q, r) => "orient   " ^ eqStr q ^ "  as  " ^ R.ruleToString r
                              | R.Delete q => "delete   " ^ eqStr q
                              | R.Deduce q => "deduce   " ^ eqStr q
                              | R.Collapse (r, _) => "collapse " ^ R.ruleToString r
                              | R.Simplify (_, r) => "simplify to " ^ R.ruleToString r) ^ "\n")) steps
val () = report outcome

val () = print "\nCommutativity alone, and groups cut off after 5 equations:\n"
val () = report (R.completeWith {order = R.lpoGt psc, maxSteps = 100, maxRewrite = 1000, maxSize = 1000}
                                (List.take (pq, 1)))
val () = report (R.completeWith {order = R.lpoGt prec, maxSteps = 5, maxRewrite = 1000, maxSize = 1000} groupEqs)

val () = print "\nThree equations whose consequences keep growing, no term above 1000 nodes:\n"
val grow = List.mapPartial (R.parseEquation ["x", "y"])
             ["h(h(y,a),h(x,x)) = f(h(a,y))", "h(a,x) = y", "f(h(x,x)) = f(f(x))"]
val () = report (R.completeWith {order = R.lpoGt (R.precedenceOf ["a", "f", "h"]), maxSteps = 1000,
                                 maxRewrite = 1000, maxSize = 1000} grow)
