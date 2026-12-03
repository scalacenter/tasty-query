package javadefined;

/** Mimics the shape of classes compiled by Kotlin (see #480).
 *
 *  `SymbolSuite` patches the generic signature of `getOrNull_impl` into
 *  `(Ljava/lang/Object;)TT;`, which refers to the class type parameter `T`
 *  although the method is static. Kotlin emits such signatures for the static
 *  `-impl` methods of value classes.
 *
 *  `SymbolSuite` also loads this class without the class file of
 *  `StrippedInner`, as happens when shading strips inner classes.
 */
public final class KotlinLikeValueClass<T> {
  public static <T> T getOrNull_impl(Object value) {
    return null;
  }

  public static final class StrippedInner {}
}
