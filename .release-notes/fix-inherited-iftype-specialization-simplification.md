## Fix inherited `iftype` method specialization guard simplification

Previously, `ponyc` did not simplify inherited `iftype` method specialization guards after substituting a providing trait or interface's type arguments. This caused several bugs, including:

- When a substituted inherited guard evaluated to `true`, the inherited specialization remained guarded instead of replacing the inherited default, so a local unguarded override did not override it and runtime calls silently dispatched to the trait's body.
- When part of a substituted compound `and` or `or` guard evaluated to `true` or `false`, `ponyc` did not reduce the guard, so it did not match the inherited specialization against a local specialization with the reduced guard or detect shadowing between them.
- When a substituted `_final` specialization guard evaluated to `false`, `ponyc` kept the unreachable specialization and falsely rejected the class if the specialization's body created an actor or sent a message.

`ponyc` now simplifies inherited `iftype` method specialization guards in declaration order after type-argument substitution: it drops `false` and shadowed inherited specializations, drops `true` clauses in `and` guards and `false` clauses in `or` guards, and promotes a reachable `true` specialization to replace the inherited unguarded default when earlier surviving specializations remain compatible with that specialization. During structural subtyping, `ponyc` simplifies both sides' specialization guards under the same rules.

For example, `C1.f()` now returns `2` instead of `1`, and `ponyc` compiles `C2` without a false `_final` error:

```pony
trait T1[A: Any val]
  fun f(): U8 => 0
  fun f(): U8 iftype A <: U8 => 1

class C1 is T1[U8]
  fun f(): U8 => 2

actor Sink
  be ping() => None

trait T2[A: Any val]
  fun _final() => None
  fun _final() iftype A <: U8 => Sink.ping()

class C2 is T2[U16]
```
