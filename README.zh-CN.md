# 用 Lean 4 研究分子集合论

[中文](README.zh-CN.md) | [English](README.md)

知道有多少个分子，能否推断哪些分子参与了反应？

设最初有两个同类个体。第一个事件由其中一个参与，第二个事件可能由它再次参与，也可能轮到另一个。即使每一刻都记录了**所有具名个体的集合**，两段历史也可以完全无法区分。然而一张事件图中有一条从首个事件指向第二个事件的边，另一张没有。任何允许的重命名都保留这一区别。

仓库分别验证了[离散时间](extended/MSTMath/HistoryExample.lean)和[每个实数时刻](extended/MSTMath/ContinuousHistory.lean)的情形。这也解释了为什么状态、历史和观察者能恢复的信息需要分别讨论。

## 问题来源

Anthony F. Bartholomay 在 *Bulletin of Mathematical Biophysics* 的系列论文中提出分子集合论，从 [1960 年反应机制的数学表示](https://doi.org/10.1007/BF02478351)，发展到 [1965 年的集合理论](https://doi.org/10.1007/BF02477280)和 [1971 年的广义动力学](https://doi.org/10.1007/BF02476779)。

关系生物学家 Ion C. Baianu 在 [1980 年的论文](https://doi.org/10.1007/BF02460794)中研究有机体结构的自然变换。本项目更直接的来源是 [*Natural Transformation Models in Molecular Biology*](https://web-archive.southampton.ac.uk/cogprints.org/3675/1/Naturaltransfmolbionu6.pdf)（1983 年报告的 2004 年修订版），以及 [*Molecular Set Theory*](https://planetmath.org/molecularsettheory) 和 [*Category of Molecular Sets*](https://planetmath.org/categoryofmolecularsets) 两个词条。

历史文献留下了一些需要明确的选择。例如，有限集的子集本身并不直接给出自态射。我们引入缺席标记，刻画恰好哪些自态射能编码子集。当变化的读数无法自然地映入常值空间时，我们把目标改为**所有未来实验的结果**。这套有限数学重构在 AI 协助下完成，具体定义和证明由本项目负责，原文也容许其他重构。

## 可以核对哪些问题

| 问题 | 证明入口 |
|---|---|
| 四条基本隶属规律何时强制得到整个幂集？ | [个体总体](MST/Population.lean)、[一阶理论与位向量模型](extended/MSTMath/PopulationTheory.lean) |
| 两个表达式何时描述同一物理历史？ | [原始等式](MST/DiagramSyntax.lean)、[T2 的两个方向](extended/MSTMath/GraphCompleteness.lean)、[泛性质](extended/MSTMath/GraphUniversal.lean) |
| 足够详细的记录能恢复历史吗？ | [读取名称序列](MST/Transcript.lean)、[往返还原](extended/MSTMath/Journal.lean)、[快照](extended/MSTMath/Snapshots.lean) |
| 改变时钟后还剩哪些信息？ | [遗忘与非忠实性](MST/ForgetTime.lean)、[实时间提升及其限制](extended/MSTMath/Retiming.lean) |
| 最粗的精确观察商是什么？ | [未来行为](MST/Future.lean)、[有限分离](extended/MSTMath/Separators.lean)、[物理图上的局部表](extended/MSTMath/TableNetworks.lean) |
| 再生回路能使所有函数可逆吗？ | [有限集上的收核与截面](MST/Loop.lean)、[函数空间障碍](extended/MSTMath/FunctionSpaces.lean) |
| 如何处理近似与分级关系？ | [极小极大误差](extended/MSTMath/RealObservation.lean)、[持续同调](extended/MSTMath/Persistence.lean)、[环消失的三角形](extended/MSTMath/Triangle.lean) |
| 表示所有未来读数的期望需要几个仿射坐标？ | [最小性](extended/MSTMath/AffineMinimum.lean)、[精确有理数证书](extended/MSTMath/PlanCertificate.lean)、[算例](extended/MSTMath/ControlExamples.lean) |
| 哪些有限语义支持完备性与紧致性？ | [带类型推导](MST/Deduction.lean)、[有限图示证明](MST/DiagramProofs.lean)、[共享总体参数](extended/MSTMath/Thresholds.lean) |

[证明索引](source/R03-endpoint-index.tsv)按章节列出结果。[范围说明](notes/STATUS.md)列出有限性假设和可执行部分。未来期望相同无法推出概率律相等。项目没有进行实证验证。

## 复核方法

安装 [lean-toolchain](lean-toolchain) 指定的版本。核心库仅依赖 Lean 自带库，扩展包通过[清单](extended/lake-manifest.json)固定 mathlib 及其依赖。脚本需要 POSIX shell 和 Python 3。

```sh
# From the repository root, with a working Lean and Lake installation:
sh audit/verify.sh
cd extended
# Optional: fetch mathlib's precompiled dependencies to save build time.
lake exe cache get
sh verify.sh
```

两个工程都使用 Lean 4.37.1，扩展库锁定 Mathlib v4.37.1。两个脚本都需要 Python 3。它们用 `leanchecker` 逐模块回放，再通过 Lean 导出格式把所有项目定理（含私有定理）及其依赖交给独立实现 Lean4Lean 检查。

第一个脚本在临时目录构建核心，第二个使用本地核心构建扩展。要完全从头构建，请使用新检出的仓库。[核心](audit/Axioms.lean)和[扩展](extended/Axioms.lean)分别列出结果依赖。[独立扫描](audit/All.lean)覆盖导入模块中的每个项目声明，包括自动生成的声明，只允许 `propext`、`Classical.choice` 和 `Quot.sound`。脚本还对汇总导入运行 `leanchecker --fresh`。读者可据此核对定义的推论，并独立判断定义是否忠实于原问题。
