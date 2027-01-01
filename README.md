# sml-rewrite

[![CI](https://github.com/sjqtentacles/sml-rewrite/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-rewrite/actions/workflows/ci.yml)

First-order **term rewriting** in pure Standard ML: substitution, one-way
**matching**, **Robinson unification** (with occurs-check), leftmost-outermost
rewriting and normalisation, the **lexicographic path order** (LPO), critical
pairs, and **Knuth-Bendix completion**.

On top of that core: a text syntax with a **parser and printer** (infix
operators included), **positions** and step-by-step rewrite traces, bounded
**joinability** search, four rewriting **strategies** and an indexed innermost
normaliser, critical pairs with their positions, **confluence and termination
checks**, the **Knuth-Bendix order** (KBO), and a completion procedure that
takes any reduction order, sets unorientable equations aside instead of giving
up, and **reports why it stopped**.

A term is a variable or a function symbol applied to arguments:

```sml
datatype term = Var of string | App of string * term list
```

Constants are nullary applications (`App ("e", [])`). A substitution is an
association list; a rule is a `lhs -> rhs` pair.

No dependencies, no FFI, no threads, no clock, no randomness: the same inputs
always produce the same outputs under **MLton** and **Poly/ML**. Variable
renaming for critical pairs and the canonicalisation of completed rules use a
fixed deterministic scheme, so completed systems are reproducible.

## API

```sml
structure Rewrite : sig
  datatype term = Var of string | App of string * term list
  type subst = (string * term) list
  type rule  = term * term
  type rules = rule list

  val toString : term -> string
  val termEq   : term -> term -> bool
  val vars     : term -> string list
  val size     : term -> int
  val isVar    : term -> bool

  val apply    : subst -> term -> term
  val match    : term -> term -> subst option    (* one-way *)
  val unify    : term -> term -> subst option     (* Robinson + occurs-check *)

  val rewrite1 : rules -> term -> term option     (* one leftmost-outermost step *)
  exception Loop
  val normalize        : rules -> term -> term
  val normalizeBounded : int -> rules -> term -> term option
  val joinable         : rules -> term -> term -> bool

  val lpoGt        : (string * string -> bool) -> term -> term -> bool
  val precedenceOf : string list -> (string * string -> bool)   (* highest first *)
  val criticalPairs : rule -> rule -> (term * term) list
  val complete : (string * string -> bool) -> int
                 -> (term * term) list -> rules option

  (* terms and rules *)
  val compare    : term * term -> order           (* total; EQUAL iff termEq *)
  val subterms   : term -> term list              (* pre-order *)
  val symbols    : term -> string list
  val arities    : term list -> (string * int) list
  val wellFormed : (string * int) list -> term -> bool
  val ruleToString : rule -> string
  val isRule : rule -> bool      (* lhs not a variable, rhs variables in lhs *)
  val isLeftLinear : rules -> bool
  val isCollapsing : rule -> bool     val isDuplicating : rule -> bool
  val isErasing    : rule -> bool     val isGroundRule  : rule -> bool

  (* substitutions and generalisation *)
  val compose  : subst -> subst -> subst   (* apply (compose s2 s1) = apply s2 o apply s1 *)
  val domain   : subst -> string list
  val restrict : string list -> subst -> subst
  val isInstance   : term -> term -> bool  (* first is an instance of second *)
  val isVariant    : term -> term -> bool
  val ruleSubsumes : rule -> rule -> bool
  val renameApart  : string list -> term -> term
  val lgg      : term -> term -> term      (* anti-unification *)
  val unifyAll : (term * term) list -> subst option

  (* positions: argument indices from the root, counted from 0 *)
  type pos = int list
  val positions : term -> pos list
  val subtermAt : term -> pos -> term option
  val replaceAt : term -> pos -> term -> term option
  val rewriteAt : rule -> pos -> term -> term option
  val redexes   : rules -> term -> (pos * int) list   (* position, rule index *)
  val reducts   : rules -> term -> term list          (* every one-step reduct *)
  val normalizeTrace : int -> rules -> term -> (pos * int * term) list option
  val joinableWithin : int -> rules -> term -> term -> bool

  (* strategies *)
  datatype strategy = LeftmostOutermost | LeftmostInnermost
                    | ParallelOutermost | ParallelInnermost
  val rewrite1With  : strategy -> rules -> term -> term option
  val normalizeWith : strategy -> int -> rules -> term -> term option
  type index                                  (* rules grouped by root symbol *)
  val compile    : rules -> index
  val indexRules : index -> rules
  val normalizeIndexed   : int -> index -> term -> term option  (* outermost *)
  val normalizeInnermost : int -> index -> term -> term option

  (* critical pairs, confluence, termination *)
  val criticalPairsAt : rule -> rule
                        -> {pos : pos, peak : term, left : term, right : term} list
  val allCriticalPairs : rules -> (term * term) list
  val unjoinableCriticalPairs : int -> rules -> (term * term) list option
  val isLocallyConfluent : int -> rules -> bool option
  val isOrthogonal : rules -> bool
  val isOverlay    : rules -> bool
  val terminatesByLpo : (string * string -> bool) -> rules -> bool

  (* Knuth-Bendix order *)
  val kboGt : {weight : string -> int, varWeight : int,
               prec : string * string -> bool} -> term -> term -> bool
  val kboAdmissible : {weight : string -> int, varWeight : int,
                       prec : string * string -> bool} -> (string * int) list -> bool

  (* completion with any order, and an account of what happened *)
  datatype outcome = Completed of rules
                   | Unorientable of rules * (term * term) list
                   | StepLimit of rules * (term * term) list
                   | SizeLimit of rules * (term * term) list
  datatype inference = Delete of term * term | Orient of (term * term) * rule
                     | Postpone of term * term | Collapse of rule * rule
                     | Simplify of rule * rule | Deduce of term * term
  val completeWith  : {order : term -> term -> bool, maxSteps : int,
                       maxRewrite : int, maxSize : int}
                      -> (term * term) list -> outcome
  val completeTrace : {order : term -> term -> bool, maxSteps : int,
                       maxRewrite : int, maxSize : int}
                      -> (term * term) list -> outcome * inference list

  (* text *)
  datatype assoc = LEFT | RIGHT
  type infixOp = {sym : string, prec : int, assoc : assoc}
  type syntax  = {vars : string list, infixes : infixOp list}
  datatype 'a parsed = Parsed of 'a | ParseError of {offset : int, message : string}
  val parseTermWith     : syntax -> string -> term parsed
  val parseRuleWith     : syntax -> string -> rule parsed            (* l -> r *)
  val parseEquationWith : syntax -> string -> (term * term) parsed   (* l = r *)
  val parseRulesWith    : syntax -> string -> rules parsed   (* ; or line ends *)
  val parseTerm     : string list -> string -> term option   (* variables first *)
  val parseRule     : string list -> string -> rule option
  val parseEquation : string list -> string -> (term * term) option
  val parseRules    : string list -> string -> rules option
  val toStringInfix : infixOp list -> term -> string
end
```

The comments in [`rewrite.sig`](lib/github.com/sjqtentacles/sml-rewrite/rewrite.sig)
give the exact contract of each function. Some points worth knowing:

- `joinable` compares the two normal forms that `normalize` reaches. That is
  joinability for a confluent terminating system only; `joinableWithin n`
  searches all reducts breadth-first to depth `n`.
- `criticalPairs r1 r2` overlaps `r2` into `r1` only, and its results carry
  the variable prefixes `@1_` and `@2_`. `allCriticalPairs` takes a whole
  system, both directions, each overlap once, with variables renamed to
  `x, y, z, ...`.
- `isLocallyConfluent` and `unjoinableCriticalPairs` compare normal forms, so
  `SOME true` is always right and `SOME false` is right for a terminating
  system; both give `NONE` when a normalisation runs over the step cap.
  A rule such as `f(x) -> y`, with a variable only on the right, is read as
  rewriting to any term there, so it is not confluent by itself.
- `complete` is unchanged: LPO only, and `NONE` at the first equation it
  cannot orient. `completeWith` takes the order as a function (`lpoGt prec`,
  `kboGt k`, or your own), retries unorientable equations after every new
  rule, and says which of the four ways it ended. It may list the rules of
  a completed system in a different order from `complete`.
- Terms can grow exponentially during completion, so `completeWith` takes a
  limit on the size of a term (`maxSize`, in nodes) besides the two on steps,
  and answers `SizeLimit` rather than make a larger one. The signature file
  says what a run can cost within the limits. `complete` has no such limit.
- In the text syntax the caller says which names are variables; every other
  name is a constant or function symbol. `toString` output reads back with
  `parseTerm`.
- The test suite runs the newer functions on a chain 100,000 applications
  deep and on a node with 100,000 arguments. Two of them have output that is
  large by nature: `positions` (every position is a list from the root) and
  `reducts` (one whole term per redex). `joinableWithin` keeps every term it
  reaches. `vars`, `match`, `unify` and `apply` are the original
  association-list code, and the critical-pair functions are built on them.
  `unify` and `unifyAll` take at least quadratic time on two long chains
  (terms thousands of applications deep), so they are not among the
  functions tested at that depth.

## Example

```sml
val zero = Rewrite.App ("0", [])
fun s t = Rewrite.App ("s", [t])
fun plus a b = Rewrite.App ("+", [a, b])
val peano =
  [ (plus zero (Rewrite.Var "y"), Rewrite.Var "y")
  , (plus (s (Rewrite.Var "x")) (Rewrite.Var "y"), s (plus (Rewrite.Var "x") (Rewrite.Var "y"))) ]

(* 2 + 3 normalises to 5 *)
val five = Rewrite.normalize peano (plus (s (s zero)) (s (s (s zero))))
```

Rules and terms can also be read from text, with the variables named up
front and, if wanted, infix operators:

```sml
val ops = [ {sym = "+", prec = 6, assoc = Rewrite.LEFT}
          , {sym = "*", prec = 7, assoc = Rewrite.LEFT} ]
val syn = {vars = ["x", "y"], infixes = ops}
val Rewrite.Parsed rules =
  Rewrite.parseRulesWith syn "0 + x -> x\ns(x) + y -> s(x + y)"
val Rewrite.Parsed t = Rewrite.parseTermWith syn "s(0) + s(s(0))"
val SOME steps = Rewrite.normalizeTrace 100 rules t     (* position, rule, term *)
val text = Rewrite.toStringInfix ops (#3 (List.last steps))   (* "s(s(s(0)))" *)
```

`complete` runs Knuth-Bendix completion: it orients equations with the LPO
induced by a symbol precedence, computes and joins critical pairs, and
interreduces, returning a confluent terminating rewrite system that **decides
the word problem** for the input theory.

Running [`examples/demo.sml`](examples/demo.sml) with `make example` prints
(note the classic ten-rule complete system for free groups):

```
Unification:
  f(x,b) =?= f(a,y) : x=a, y=b
  x =?= f(x)        : no unifier (occurs check)

Peano normalisation:
  2 + 3 = 5
  2 * 3 = 6

Knuth-Bendix completion of the group axioms (i > * > e):
  completed to 10 rules:
    *(e,x) -> x
    *(i(x),x) -> e
    *(*(x,y),z) -> *(x,*(y,z))
    *(i(x),*(x,y)) -> y
    i(e) -> e
    i(i(x)) -> x
    *(x,e) -> x
    *(x,i(x)) -> e
    *(x,*(i(x),y)) -> y
    i(*(x,y)) -> *(i(y),i(x))
  derived identities (equal normal forms):
    x*e = x        : true
    x*i(x) = e     : true
    i(i(x)) = x    : true
    i(x*y)=i(y)*i(x): true

Parsing with infix operators (x, y, z are variables):
  0 + x -> x      (+(0,x) -> x)
  s(x) + y -> s(x + y)      (+(s(x),y) -> s(+(x,y)))
  0 * x -> 0      (*(0,x) -> 0)
  s(x) * y -> x * y + y      (*(s(x),y) -> +(*(x,y),y))
  "s(0) * (x + " : error at 12: expected a term

Rewriting s(0) * s(0) + 0 step by step (position, rule number, result):
  at [0] by rule 3: 0 * s(0) + s(0) + 0
  at [0,0] by rule 2: 0 + s(0) + 0
  at [0] by rule 0: s(0) + 0
  at [] by rule 1: s(0 + 0)
  at [0] by rule 0: s(0)
  redexes of the start term: [0]/3

One step of f(d(a),d(a)) under d(x) -> f(x,x), a -> b:
  leftmost-outermost: f(f(a,a),d(a))
  leftmost-innermost: f(d(b),d(a))
  parallel-outermost: f(f(a,a),f(a,a))
  parallel-innermost: f(d(b),d(b))

The system a -> b, a -> c:
  joinable a c (equal normal forms)  : false
  joinableWithin 1 a c (real search) : true
  critical pairs                     : b = c
  locally confluent                  : false

Group axioms under the Knuth-Bendix order (e weighs 1, i and * weigh 0):
  weights admissible: true
  completed, 10 rules
    *(e,x) -> x
    *(i(x),x) -> e
    *(*(x,y),z) -> *(x,*(y,z))
    *(i(x),*(x,y)) -> y
    i(e) -> e
    i(i(x)) -> x
    *(x,i(x)) -> e
    *(x,e) -> x
    *(x,*(i(x),y)) -> y
    i(*(x,y)) -> *(i(y),i(x))

An equation that cannot be oriented at first (p > s > c):
  complete    : NONE
  postpone p(x,y) = p(y,x)
  orient   p(x,y) = s(s(c))  as  p(x,y) -> s(s(c))
  delete   p(x,y) = p(y,x)
  completed, 1 rules
    p(x,y) -> s(s(c))

Commutativity alone, and groups cut off after 5 equations:
  stopped: 1 equation(s) cannot be oriented
    equation p(x,y) = p(y,x)
  step limit: 5 rules so far, 4 equations left

Three equations whose consequences keep growing, no term above 1000 nodes:
  size limit: 4 rules so far, 6 equations left
```

## Build & test

Requires [MLton](http://mlton.org/) and/or [Poly/ML](https://polyml.org/).

```sh
make test        # build + run the suite under MLton
make test-poly   # run the suite under Poly/ML
make all-tests   # both
make example     # build + run the demo
make clean
```

## Installing with smlpkg

```sh
smlpkg add github.com/sjqtentacles/sml-rewrite
smlpkg sync
```

Reference `lib/github.com/sjqtentacles/sml-rewrite/rewrite.mlb` from your own
`.mlb` (MLton / MLKit), or feed `sources.mlb` to `tools/polybuild` (Poly/ML).

## Layout

```
sml.pkg                                      smlpkg manifest
Makefile                                     MLton + Poly/ML targets
.github/workflows/ci.yml                     CI: MLton + Poly/ML
lib/github.com/sjqtentacles/sml-rewrite/
  rewrite.sig   REWRITE signature
  rewrite.sml   terms, unification, orders, strategies, completion, parser
  sources.mlb / rewrite.mlb
examples/
  demo.sml      unification, Peano, group completion, parsing, traces,
                strategies, joinability, KBO, completion reports
test/
  harness.sml / test.sml                     415 checks
  entry.sml / main.sml
tools/polybuild                              Poly/ML build wrapper
```

## Tests

415 deterministic checks. The first 53 cover term/`toString`/`vars`, one-way matching, Robinson
unification (including occurs-check and symbol-clash failures), Peano
addition/multiplication as a confluent terminating system, lexicographic path
order facts, critical-pair computation, and **Knuth-Bendix completion of the
group axioms** — verified through the word problem (the classic derived
identities `x*e = x`, `x*i(x) = e`, `i(i(x)) = x`, `i(x*y) = i(y)*i(x)` all
reduce to equal normal forms, while `x*y` and `y*x` do not), plus a check that
every critical pair of the completed system is joinable.

The rest cover the newer functions:

- exact results of the original functions that had none: the bindings from
  `match` and `unify`, the critical pair of associativity with itself, the ten
  group rules in order, `Loop`, `precedenceOf` on repeated and unlisted names;
- worked cases for every added function, including the error offsets of the
  parser and each way a completion run can end;
- properties over terms from a seeded linear congruential generator in the
  test file: `compare` is a total order that agrees with `termEq`; printing
  and parsing are inverse, with and without infix operators; every normaliser
  equals its one-step function repeated, cap included, and all four
  strategies reach the same normal form in the completed group system;
  `normalizeTrace`, `redexes`, `reducts`, `rewriteAt` and `rewrite1` agree
  step by step; a critical pair's peak rewrites to both of its sides; `unify`
  returns an idempotent most general unifier; LPO and KBO are irreflexive,
  transitive on sampled triples, have the subterm property and are stable
  under substitution; `kboGt` agrees with a direct transcription of the
  textbook definition on 6000 pairs;
- a completion corpus: groups from left axioms, from right axioms and under
  KBO (the same ten rules each time), monoids, `f(f(x)) = g(x)`, a theory
  whose commutative equation is set aside and later deleted, one where it
  stays and is reported, and groups with `x*x = e`, where completion derives
  commutativity and runs to the step limit. Every completed system is checked
  to be locally confluent, decreasing in its order, interreduced, and to join
  its input equations;
- the size limit of `completeWith`: equations whose consequences grow without
  end, a critical pair with a side of 2^41 - 1 nodes, limits at 0 and at the
  ends of `int`, and a stopped run taken up again;
- rules with a variable only on the right, and signatures with one name at two
  arities, in the confluence checks and in `kboAdmissible`;
- the term-level functions on a term 100,000 applications deep and on one
  with 100,000 arguments, 50,001 innermost steps in one normalisation, and
  the parser on 100,000 nested parentheses and on 25,000 rules.

Run `make all-tests` to verify identical output under both compilers.

## License

MIT. See [LICENSE](LICENSE).
