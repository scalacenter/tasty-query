package tastyquery

import scala.concurrent.ExecutionContext.Implicits.global

import tastyquery.Classpaths.*
import tastyquery.Contexts.*
import tastyquery.Exceptions.*
import tastyquery.Modifiers.*
import tastyquery.Names.*
import tastyquery.Signatures.*
import tastyquery.Symbols.*
import tastyquery.Trees.*
import tastyquery.Types.*

import TestUtils.*

class SymbolSuite extends RestrictedUnpicklingSuite {

  /** Needed for correct resolving of ctor signatures */
  val fundamentalClasses: Seq[String] =
    Seq("java.lang.Object", "scala.Unit", "scala.AnyVal", "scala.annotation.targetName", "scala.runtime.BoxedUnit")

  def testWithContext(name: String, rootSymbolPath: String, extraRootSymbolPaths: String*)(using munit.Location)(
    body: Context ?=> Unit
  ): Unit =
    testWithContext(new munit.TestOptions(name), rootSymbolPath, extraRootSymbolPaths*)(body)

  def testWithContext(options: munit.TestOptions, rootSymbolPath: String, extraRootSymbolPaths: String*)(
    using munit.Location
  )(body: Context ?=> Unit): Unit =
    test(options) {
      for ctx <- getUnpicklingContext(rootSymbolPath, extraRootSymbolPaths*) yield body(using ctx)
    }

  def assertContainsExactly(
    owner: DeclaringSymbol,
    expectedDeclNames: Set[UnsignedName]
  )(using Context, munit.Location): Unit = {
    val decls = owner.declarations
    val actualDeclNames = decls.map(_.name).toSet

    val unexpectedDeclNames = actualDeclNames -- expectedDeclNames
    assert(
      unexpectedDeclNames.isEmpty,
      unexpectedDeclNames.map(_.toDebugString).mkString("Unexpected declarations:\n", "\n", "")
    )

    val missingDeclNames = expectedDeclNames -- actualDeclNames
    assert(
      missingDeclNames.isEmpty,
      missingDeclNames.map(_.toDebugString).mkString("Missing declarations:\n", "\n", "")
    )
  }

  testWithContext("top-level-package-object[class]-empty-package", "toplevelEmptyPackage$package$") {
    val toplevelEmptyPackage_packageClass = ctx.findTopLevelModuleClass("toplevelEmptyPackage$package")

    val tree = toplevelEmptyPackage_packageClass.tree.get

    assert(tree.name == termName("toplevelEmptyPackage$package").withObjectSuffix.toTypeName)
    assert(tree.symbol == toplevelEmptyPackage_packageClass)
  }

  testWithContext("top-level-package-object[value]-empty-package", "toplevelEmptyPackage$package$") {
    val toplevelEmptyPackage_packageValue = ctx.findStaticTerm("toplevelEmptyPackage$package")

    val (tree: ValDef) = toplevelEmptyPackage_packageValue.tree.get: @unchecked

    assert(tree.name == termName("toplevelEmptyPackage$package"))
    assert(tree.symbol == toplevelEmptyPackage_packageValue)
  }

  testWithContext("top-level-package-object[companion class]-empty-package", "toplevelEmptyPackage$package$") {
    try
      ctx.findStaticType("toplevelEmptyPackage$package")
      fail(s"Expected not to resolve class toplevelEmptyPackage$$package")
    catch
      case ex: MemberNotFoundException =>
        assert(ex.name == typeName("toplevelEmptyPackage$package"))
        assert(ex.prefix == defn.EmptyPackage)
  }

  testWithContext("getPackageDecl", "simple_trees.ScalaObject$") {
    val pkg = ctx.findPackage("simple_trees")

    // Non-existent symbol
    assert(pkg.getPackageDecl(termName("nonexistentsubpackage")) == None)

    // Symbol exists but is not a package (whitebox knowledge: it is not loaded yet)
    assert(pkg.getPackageDecl(termName("ScalaObject")) == None)

    // ScalaObject actually exists as a term (but not as a package)
    assert(pkg.getDecl(name"ScalaObject").isDefined)

    // After loading ScalaObject, getPackageDecl still returns None for it
    assert(pkg.getPackageDecl(termName("ScalaObject")) == None)
  }

  testWithContext("basic-symbol-structure", "empty_class.EmptyClass") {
    ctx.findTopLevelClass("empty_class.EmptyClass")
    // EmptyClass is the only declaration in the empty_class package
    assertContainsExactly(ctx.findPackage("empty_class"), Set(tname"EmptyClass"))
  }

  testWithContext("package-full-names", "simple_trees.nested.InNestedPackage") {
    assert(clue(defn.RootPackage.fullName) == PackageFullName.rootPackageName)
    assert(clue(defn.EmptyPackage.fullName) == PackageFullName.rootPackageName)
    assert(clue(defn.scalaPackage.fullName) == PackageFullName.scalaPackageName)

    val simpleTreesPackage = ctx.findPackage("simple_trees")
    assert(clue(simpleTreesPackage.fullName) == PackageFullName(List(termName("simple_trees"))))

    val nestedPackage = ctx.findPackage("simple_trees.nested")
    assert(clue(nestedPackage.fullName) == PackageFullName(List(termName("simple_trees"), termName("nested"))))
  }

  testWithContext("basic-symbol-structure-nested", "simple_trees.nested.InNestedPackage") {
    ctx.findTopLevelClass("simple_trees.nested.InNestedPackage")
    // InNestedPackage is the only declaration in the simple_trees.nested package
    assertContainsExactly(ctx.findPackage("simple_trees.nested"), Set(tname"InNestedPackage"))
  }

  testWithContext("inner-class", "simple_trees.InnerClass") {
    val InnerClass = ctx.findTopLevelClass("simple_trees.InnerClass")
    // Inner is a declaration in InnerClass
    assert(InnerClass.getDecl(typeName("Inner")).isDefined)
  }

  testWithContext("empty-package-contains-no-packages", "simple_trees.SharedPackageReference$$package") {
    // simple_trees is not a subpackage of empty package
    assert(!defn.EmptyPackage.declarations.exists(_.isPackage))
  }

  testWithContext("class-parameter-is-a-decl", "simple_trees.ConstructorWithParameters") {
    assertContainsExactly(
      ctx.findTopLevelClass("simple_trees.ConstructorWithParameters"),
      Set(
        name"<init>",
        name"local",
        name"theVal",
        name"privateVal",
        // var and the setter for it
        name"theVar",
        name"theVar_="
      )
    )
  }

  testWithContext("class-type-parameter-is-not-a-decl", "simple_trees.GenericClass") {
    assertContainsExactly(
      ctx.findTopLevelClass("simple_trees.GenericClass"),
      Set(name"<init>", name"value", name"field", name"method", name"getter")
    )
  }

  testWithContext("nested-package-lookup", "simple_trees.nested.InNestedPackage") {
    import tastyquery.Types.*

    val InNestedPackageClass = ctx.findTopLevelClass("simple_trees.nested.InNestedPackage")

    assert(InNestedPackageClass.displayFullName == "simple_trees.nested.InNestedPackage")

    val simpleTreesPkg = ctx.findPackage("simple_trees")

    assert(simpleTreesPkg.displayFullName == "simple_trees")

    val (simpleTreesNestedPkg: PackageSymbol) = simpleTreesPkg.getDecl(name"nested").get: @unchecked

    assert(simpleTreesNestedPkg.displayFullName == "simple_trees.nested")

    assert(simpleTreesPkg.getDecl(name"nested") == Some(simpleTreesNestedPkg))
  }

  testWithContext("basic-inheritance-same-root", "inheritance.SameTasty$", fundamentalClasses*) {
    val ParentClass = ctx.findStaticClass("inheritance.SameTasty.Parent")
    val ChildClass = ctx.findStaticClass("inheritance.SameTasty.Child")
    val SubClass = ctx.findStaticClass("inheritance.SameTasty.Sub")

    val fooMethod = SubClass.findMember(name"foo")
    assert(clue(fooMethod.owner) == ChildClass)

    val getFooName = SignedName(termName("getFoo"), Signature(Nil, defn.ObjectClass.signatureName))
    val getFooMethod = SubClass.findMember(getFooName)
    assert(clue(getFooMethod.owner) == ParentClass)

    val FooTypeSym = SubClass.findMember(tname"FooType")
    assert(FooTypeSym.isInstanceOf[TypeMemberSymbol])
    assert(clue(FooTypeSym.owner) == ChildClass)
  }

  testWithContext("complex-inheritance-same-root", "inheritance.SameTasty$", fundamentalClasses*) {
    //    Any     Mixin { type BarType; def bar: BarType; def getBar(): BarType = bar }
    //     │               │
    //  AnyRef         SubMixin { type BarType = Int; def bar: BarType = 29 }
    //     │               │
    //     └───────┬───────┘
    //             │
    //          WithMixin
    //             │
    //         SubWithMixin

    val SubWithMixinClass = ctx.findStaticClass("inheritance.SameTasty.SubWithMixin")
    val MixinClass = ctx.findStaticClass("inheritance.SameTasty.Mixin")
    val SubMixinClass = ctx.findStaticClass("inheritance.SameTasty.SubMixin")

    val barMethod = SubWithMixinClass.findMember(name"bar")
    assert(clue(barMethod.owner) == SubMixinClass)

    val getBarName = SignedName(termName("getBar"), Signature(Nil, defn.ObjectClass.signatureName))
    val getBarMethod = SubWithMixinClass.findMember(getBarName)
    assert(clue(getBarMethod.owner) == MixinClass)

    val BarTypeSym = SubWithMixinClass.findMember(tname"BarType")
    assert(BarTypeSym.isInstanceOf[TypeMemberSymbol])
    assert(clue(BarTypeSym.owner) == SubMixinClass)
  }

  testWithContext(
    "basic-inheritance-different-root",
    "inheritance.crosstasty.Parent",
    (Seq("inheritance.crosstasty.Child", "inheritance.crosstasty.Sub") ++ fundamentalClasses)*
  ) {
    val ParentClass = ctx.findStaticClass("inheritance.crosstasty.Parent")
    val ChildClass = ctx.findStaticClass("inheritance.crosstasty.Child")
    val SubClass = ctx.findStaticClass("inheritance.crosstasty.Sub")

    val fooMethod = SubClass.findMember(name"foo")
    assert(clue(fooMethod.owner) == ChildClass)

    val getFooName = SignedName(termName("getFoo"), Signature(Nil, defn.ObjectClass.signatureName))
    val getFooMethod = SubClass.findMember(getFooName)
    assert(clue(getFooMethod.owner) == ParentClass)

    val FooTypeSym = SubClass.findMember(tname"FooType")
    assert(FooTypeSym.isInstanceOf[TypeMemberSymbol])
    assert(clue(FooTypeSym.owner) == ChildClass)
  }

  testWithContext("MapView.withFilter", "scala.collection.MapView") {
    val MapView = ctx.findTopLevelClass("scala.collection.MapView")
    assert(MapView.getDecl(tpnme.RefinedClassMagic).isEmpty)
  }

  testWithContext("consistent-exception-in-parents-issue-168", "inheritance.crosstasty.Child") {
    val ChildClass = ctx.findStaticClass("inheritance.crosstasty.Child")
    intercept[MemberNotFoundException](ChildClass.parentClasses)
    intercept[MemberNotFoundException](ChildClass.parentClasses) // it's the same exception the second time
  }

  testWithContext(
    "class-and-package-object-with-same-name-issue-263",
    "simple_trees.ClassAndPackageObjectSameName",
    "simple_trees.ClassAndPackageObjectSameName$",
    "simple_trees.ClassAndPackageObjectSameName$package",
    "simple_trees.ClassAndPackageObjectSameName$package$"
  ) {
    ctx.findTopLevelClass("simple_trees.ClassAndPackageObjectSameName")
    ctx.findTopLevelModuleClass("simple_trees.ClassAndPackageObjectSameName$package")

    intercept[MemberNotFoundException](ctx.findTopLevelModuleClass("simple_trees.ClassAndPackageObjectSameName"))
  }

  testWithContext("visibility", "simple_trees.AccessModifiers", "simple_trees.AccessModifiers$") {
    val simpleTreesPkg = ctx.findPackage("simple_trees")
    val AccessModifiersClass = ctx.findTopLevelClass("simple_trees.AccessModifiers")

    def testVisibility(name: String, expected: Visibility)(using munit.Location): Unit =
      val sym = AccessModifiersClass.findDecl(termName(name))
      assert(clue(clue(sym).visibility) == clue(expected))

    testVisibility("localParam", Visibility.PrivateThis)

    testVisibility("privateThisParam", Visibility.PrivateThis)
    testVisibility("privateParam", Visibility.Private) // not inferred private[this] !
    testVisibility("accessedPrivateParam", Visibility.Private)
    testVisibility("scopedPrivateParam", Visibility.ScopedPrivate(simpleTreesPkg))
    testVisibility("protectedThisParam", Visibility.ProtectedThis)
    testVisibility("protectedParam", Visibility.Protected)
    testVisibility("accessedProtectedParam", Visibility.Protected)
    testVisibility("scopedProtectedParam", Visibility.ScopedProtected(simpleTreesPkg))
    testVisibility("publicParam", Visibility.Public)

    testVisibility("privateThisField", Visibility.PrivateThis)
    testVisibility("privateField", Visibility.PrivateThis) // inferred private[this] !
    testVisibility("accessedPrivateField", Visibility.Private)
    testVisibility("scopedPrivateField", Visibility.ScopedPrivate(simpleTreesPkg))
    testVisibility("protectedThisField", Visibility.ProtectedThis)
    testVisibility("protectedField", Visibility.Protected)
    testVisibility("accessedProtectedField", Visibility.Protected)
    testVisibility("scopedProtectedField", Visibility.ScopedProtected(simpleTreesPkg))
    testVisibility("publicField", Visibility.Public)
  }

  testWithContext("scala-2-getters", "scala.StringContext", "scala.collection.mutable.ArrayBuffer") {
    val StringContextClass = ctx.findTopLevelClass("scala.StringContext")

    val partsSym = StringContextClass.findDecl(termName("parts"))
    assert(clue(partsSym.kind) == TermSymbolKind.Val)
    assert(clue(partsSym.visibility) == Visibility.Public)

    assert(clue(StringContextClass.getDecl(termName("parts "))).isEmpty)
    assert(!clue(StringContextClass.declarations).exists(_.name == termName("parts ")))

    val ArrayBufferClass = ctx.findTopLevelClass("scala.collection.mutable.ArrayBuffer")

    val size0Sym = ArrayBufferClass.findDecl(termName("size0"))
    assert(clue(size0Sym.kind) == TermSymbolKind.Var)
    assert(clue(size0Sym.visibility) == Visibility.Protected)

    assert(clue(ArrayBufferClass.getDecl(termName("size0 "))).isEmpty)
    assert(!clue(ArrayBufferClass.declarations).exists(_.name == termName("size0 ")))
  }

  testWithContext("java-inner-class-without-class-file", "javadefined.KotlinLikeValueClass") {
    // The class file of KotlinLikeValueClass$StrippedInner is not part of the restricted classpath
    val KotlinLikeValueClass = ctx.findTopLevelClass("javadefined.KotlinLikeValueClass")
    val KotlinLikeValueModuleClass = ctx.findTopLevelModuleClass("javadefined.KotlinLikeValueClass")

    assert(clue(KotlinLikeValueModuleClass.getDecl(typeName("StrippedInner"))).isEmpty)
    assert(KotlinLikeValueModuleClass.getAllOverloadedDecls(termName("getOrNull_impl")).sizeIs == 1)
    assert(clue(KotlinLikeValueClass.typeParams).sizeIs == 1)
  }

  test("java-static-method-with-unresolvable-signature-falls-back-to-descriptor") {
    // Make the generic signature of getOrNull_impl refer to the class type parameter `T`, like Kotlin does
    val patchedClasspath = testClasspath.map { classpath =>
      classpath.map { entry =>
        PatchedClasspathEntry(entry, "javadefined", "KotlinLikeValueClass") { bytes =>
          replaceUtf8Constant(bytes, "<T:Ljava/lang/Object;>(Ljava/lang/Object;)TT;", "(Ljava/lang/Object;)TT;")
        }
      }
    }

    for classpath <- patchedClasspath yield
      given Context = Context.initialize(classpath)

      val KotlinLikeValueModuleClass = ctx.findTopLevelModuleClass("javadefined.KotlinLikeValueClass")
      val getOrNullImpl = KotlinLikeValueModuleClass.findNonOverloadedDecl(termName("getOrNull_impl"))

      getOrNullImpl.declaredType match
        case mt: MethodType =>
          assert(clue(mt.paramTypes).sizeIs == 1)
          assert(clue(mt.paramTypes.head).isFromJavaObject)
          assert(clue(mt.resultType.requireType).isFromJavaObject)
        case tpe =>
          fail("expected a MethodType", clues(tpe))
  }

  /** Replaces a CONSTANT_Utf8 entry of a class file's constant pool. */
  private def replaceUtf8Constant(bytes: IArray[Byte], oldValue: String, newValue: String): IArray[Byte] =
    def encode(value: String): Array[Byte] =
      val utf8 = value.getBytes("UTF-8").nn
      Array((utf8.length >> 8).toByte, utf8.length.toByte) ++ utf8

    val arr = IArray.genericWrapArray(bytes).toArray
    val oldEncoded = encode(oldValue)
    val index = arr.indexOfSlice(oldEncoded)
    assert(index >= 0, s"could not find the constant $oldValue")
    IArray.unsafeFromArray(arr.take(index) ++ encode(newValue) ++ arr.drop(index + oldEncoded.length))
  end replaceUtf8Constant

  private class PatchedClasspathEntry(base: ClasspathEntry, packageName: String, binaryName: String)(
    patch: IArray[Byte] => IArray[Byte]
  ) extends ClasspathEntry:
    override def toString(): String = base.toString()

    def listAllPackages(): List[PackageData] =
      base.listAllPackages().map { pkg =>
        if pkg.dotSeparatedName != packageName then pkg
        else
          new PackageData {
            val dotSeparatedName: String = pkg.dotSeparatedName
            override def toString(): String = pkg.toString()
            def listAllClassDatas(): List[ClassData] = pkg.listAllClassDatas().map(patchClassData)
            def getClassDataByBinaryName(name: String): Option[ClassData] =
              pkg.getClassDataByBinaryName(name).map(patchClassData)
          }
      }

    private def patchClassData(data: ClassData): ClassData =
      if data.binaryName != binaryName then data
      else
        new ClassData {
          val binaryName: String = data.binaryName
          override def toString(): String = data.toString()
          def hasTastyFile: Boolean = data.hasTastyFile
          def readTastyFileBytes(): IArray[Byte] = data.readTastyFileBytes()
          def hasClassFile: Boolean = data.hasClassFile
          def readClassFileBytes(): IArray[Byte] = patch(data.readClassFileBytes())
        }
  end PatchedClasspathEntry
}
