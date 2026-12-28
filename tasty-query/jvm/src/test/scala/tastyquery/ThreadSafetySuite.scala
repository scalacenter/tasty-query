package tastyquery

import java.util.concurrent.{Callable, CyclicBarrier, Executors}

import scala.concurrent.ExecutionContext.Implicits.global

import tastyquery.Classpaths.*
import tastyquery.Contexts.*
import tastyquery.Names.*
import tastyquery.Symbols.*

/** Tests that several threads can share a `Context`.
  *
  * The races are timing-dependent, so every test repeats its scenario with fresh `Context`s.
  */
class ThreadSafetySuite extends BaseUnpicklingSuite:
  /** Repeatedly runs `body` from `threadCount` threads at once, and returns the results of every round. */
  private def concurrently[S, A](rounds: Int, threadCount: Int)(setup: () => S)(body: (S, Int) => A): List[List[A]] =
    val executor = Executors.newFixedThreadPool(threadCount).nn
    try
      val barrier = new CyclicBarrier(threadCount)
      List.fill(rounds) {
        val state = setup()
        val futures = List.tabulate(threadCount) { i =>
          val task: Callable[A] = () =>
            barrier.await()
            body(state, i)
          executor.submit(task).nn
        }
        futures.map(_.get().asInstanceOf[A])
      }
    finally executor.shutdownNow()
  end concurrently

  test("get-same-top-level-class") {
    for classpath <- testClasspath yield
      // A single class, so that a `Context` is cheap enough to create thousands of them
      val packages =
        for
          entry <- classpath
          pkg <- entry.listAllPackages()
          if pkg.dotSeparatedName == "empty_class"
        yield pkg
      val smallClasspath = List(new ClasspathEntry { def listAllPackages(): List[PackageData] = packages })

      val results =
        concurrently(rounds = 20000, threadCount = 2)(() => Context.initialize(smallClasspath)) { (ctx, _) =>
          ctx.findPackage("empty_class").getDecl(typeName("EmptyClass"))(using ctx).isDefined
        }

      assertEquals(results.count(_.contains(false)), 0, "rounds in which a thread did not find the class")
  }

  test("same-source-file-from-several-packages") {
    for classpath <- testClasspath yield
      val packageNames = classpath
        .flatMap(_.listAllPackages())
        .filter(pkg => pkg.dotSeparatedName.nonEmpty && pkg.listAllClassDatas().exists(_.hasTastyFile))
        .map(_.dotSeparatedName)
        .distinct

      val threadCount = 4
      val results = concurrently(rounds = 40, threadCount)(() => Context.initialize(classpath)) { (ctx, threadIndex) =>
        for
          (packageName, i) <- packageNames.zipWithIndex
          if i % threadCount == threadIndex
          sym <- ctx.findPackage(packageName).declarations(using ctx)
          tree <- sym.tree
        yield tree.pos.sourceFile
      }

      val badRounds = results.count { sourceFilesByThread =>
        val sourceFiles = sourceFilesByThread.flatten.distinct
        sourceFiles.map(_.path).distinct.sizeIs != sourceFiles.size
      }
      assertEquals(badRounds, 0, "rounds with several SourceFiles for the same path")
  }
end ThreadSafetySuite
