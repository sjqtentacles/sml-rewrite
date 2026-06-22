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
