# 带稀疏冲突约束的有界系数解离集

[English](README.md) · [定理与条件](docs/results.md) · [复现说明](verification/README.md) · [机器可读索引](data/results.json) · [来源与归属](SOURCES.md)

从一组数中选出 $d$ 个点。图中的边表示不能同时选取的点对。除此以外，任意一组不全为零、绝对值不超过 $B$ 的整数系数，都必须满足

$$
\left|\sum_{i=1}^d c_i x_i\right|\ge k.
$$

我们研究两个问题。候选池多大才能保证选出这样的点？在什么条件下，只检查两点之间的算术冲突就能判定整体是否有解？

## 二、三、四进制的精确阈值

给定进制 $b$，令 $B=b-1$，取间距标准 $k=1$。候选点来自区间 $[X,2X]$，其中 $X\ge2$，不同点之间距离至少为 1。冲突图最大度不超过 $\Delta$。要保证每个实例都能选出满足条件的 $d$ 个点，候选池至少需要多大？

[统一定理 `GN53.Full.exact234`](lean/core/Exact234.lean) 给出一对共用常数 $K\ge1,d_0$。**取 $d\ge d_0$，并要求下表对应的 $T$ 满足 $Kb^d\le T$**。此时，“所有规模至少为 $m$ 的实例都有解”当且仅当 $m\ge T$。

| 进制 | 最大度上限 | 精确阈值 $T$ | Lean 证明 |
| --- | --- | --- | --- |
| 二 | 任意 | $(d-1)(\Delta+1)+1$ | [binary_exact](lean/core/BinarySharp.lean) |
| 三 | 任意 | $(d-1)(\Delta+1)+1$ | [ternary_exact](lean/core/Sharp.lean) |
| 四 | 偶数 | $(d-1)(\Delta+2)+1$ | [four_even_exact](lean/core/Four.lean) |
| 四 | 奇数 | $(d-1)(\Delta+1)+2$ | [four_odd_exact](lean/core/OddBound.lean) |

**如何理解下界？** 在 $T-1$ 个点时，至少可以构造一个无解实例。其他同样大小的实例仍可能有解。常数 $K,d_0$ 只证明存在，$T<Kb^d$ 时的精确阈值未由本定理确定。

**四进制为什么分奇偶？** 系数允许取 3 后，满足 $|3x-2y|<1$ 的两个点不能同时入选。对足够大的候选池，这类点对构成匹配。若剩余点都有配对，则点数必为偶数。若存在未配对的点，可以先选它。这个区别让奇数度上限的临界估计更紧。参见[匹配与选择](lean/core/OddPick.lean)和[下界构造](lean/core/OddBound.lean)。

## 从哪里开始

- 阅读证明可从[统一入口](lean/core/Exact234.lean)、[阈值定义](lean/core/Sharp.lean)和[实例定义](lean/core/Reduction.lean)开始。
- 复核证明可下载[只导入 Mathlib 的合并源码](verification/audits/All.lean)，核对[163 项公理输出](verification/audits/Exact234.txt)和[四轮审计记录](verification/README.md)。
- 程序和 AI 可以按[检索指南](llms.txt)查询[定理索引](data/results.json)与[完整模块索引](verification/modules.json)。

## 一个只有六个点的反例

在 $5,6,7,8,9,10$ 中禁用三对 $(5,8),(6,9),(7,10)$。令 $B=2$、$k=1$。共有 8 个无图冲突的三元组，其中 6 个通过全部二元算术检查。这 6 个三元组恰好全是等差数列，都会被 $x-2y+z=0$ 排除。这个小例子说明了规模条件的作用。

在仓库根目录执行以下命令，可以看到每一组的具体冲突。只需 Python 3.10 或更新版本。

```sh
python tools/check.py
python tools/audit.py
```

## 当前版本的证明边界

| 结果 | 核验范围 |
| --- | --- |
| [线性冲突条件与统一模数](lean/core/Linear.lean) | 对充分大的 $d$，在下述指数规模条件及 $m\ge(d-1+1/d^2)\Delta$ 下，直接保证存在一组选点，同时适用于所有实模数 $r\ge2BdX+1$。 |
| [同余整数池的选点定理](lean/baseline/AverageDegree.lean) | 已有 Lean 证明。需要指数规模条件和 $32B\Delta d^3$ 的冲突项，另有[统一模数的环距结论](lean/baseline/BridgeWords.lean)。 |
| [GCD 和估计](lean/core/PeelD.lean) | 已有 Lean 证明。分母为 $\max(a,b)$。对固定整数 $b>1$，证明了 $\log D(b^t)=o(\sqrt t)$。 |
| [短弧协方差](lean/core/Arc.lean) | 已有 Lean 证明，适用于本项目定义的目标圆弧。 |
| [平方根分母的 GCD 和](lean/core/FreqSharp.lean) | 对固定 $\eta>0$ 和充分大的 $M$，双重求和上界为集合大小乘以 $\exp(\eta\sqrt{\log M})$，详见[定理说明](docs/results.md#gcd-sums)。 |
| [初筛与候选池供给](lean/core/SieveFinal.lean) | 对所有整数 $B\ge1$，已证明 ScalarSieve 和 Supply。[FullChain](lean/core/FullChain.lean) 进一步推出 Expansion。 |
| [高阶算术障碍向二元图归约](lean/core/FullChain.lean) | 在规定范围内，存在通过全部二元检查的独立集，当且仅当存在满足全部高阶条件的同规模独立集。两个集合可以不同。 |

**归约定理适用范围**　固定 $B\ge1$ 和实数 $C$，取充分大的 $d$。候选池为 $[X,2X]$ 内间距至少为 1 的 $m$ 个实数，要求 $X\ge2$。若最大度上界为 $\Delta$，还要求 $m\ge K(B+1)^d$ 且 $d^2(d-1)\Delta\le d^2m+C\Delta$。常数 $K$ 与维数门槛可以依赖 $B,C$。详见[完整条件](docs/results.md#reduction)。

本版收录 130 个 Lean 模块和 226 项公理查询记录。精确分类的联合复编覆盖其中 97 个模块、163 项查询，合并源码不重复计数。查询次数不代表新定理数量。两个源码目录包含同名模块，复现脚本会隔离构建。详见[复现说明](verification/README.md)。

这是独立的组合数学研究快照。原始 GN53 命题要求真双素数，本仓库没有证明该命题。项目使用 OpenAI Codex 辅助研究与整理，尚未通过外部同行评议。引用时请注明具体提交、定理名及其假设。
