# 带稀疏冲突约束的有界系数解离集

[English](README.md) · [定理与条件](docs/results.md) · [复现说明](verification/README.md) · [机器可读索引](data/results.json) · [来源与归属](SOURCES.md)

从一组数中选出 $d$ 个点。图中的边表示不能同时选取的点对。除此以外，任意一组不全为零、绝对值不超过 $B$ 的整数系数，都必须满足

$$
\left|\sum_{i=1}^d c_i x_i\right|\ge k.
$$

我们研究两个问题。候选池多大才能保证选出这样的点？在什么条件下，只检查两点之间的算术冲突就能判定整体是否有解？

## 从一个反例开始

在 $5,6,7,8,9,10$ 中禁用三对 $(5,8),(6,9),(7,10)$。令 $B=2$、$k=1$。共有 8 个无图冲突的三元组，其中 6 个通过全部二元算术检查。这 6 个三元组恰好全是等差数列，都会被 $x-2y+z=0$ 排除。

在仓库根目录执行以下命令，可以看到每一组的具体冲突。只需 Python 3.10 或更新版本。

```sh
python tools/check.py
```

## 当前版本的证明边界

| 结果 | 核验范围 |
| --- | --- |
| [同余整数池的选点定理](lean/baseline/AverageDegree.lean) | 已有 Lean 证明。需要指数规模条件和 $32B\Delta d^3$ 的冲突项，另有[统一模数的环距结论](lean/baseline/BridgeWords.lean)。 |
| [GCD 和估计](lean/core/PeelD.lean) | 已有 Lean 证明。分母为 $\max(a,b)$。对固定整数 $b>1$，证明了 $\log D(b^t)=o(\sqrt t)$。 |
| [短弧协方差](lean/core/Arc.lean) | 已有 Lean 证明，适用于本项目定义的目标圆弧。 |
| [高阶算术障碍向二元图归约](lean/core/Combine.lean) | **条件定理**。本快照的 `Ledger.main` 仍要求 `ScalarSieve B`。即使存在二元独立集，也不能据此断定该集合本身通过所有高阶检查。 |

本版收录 86 份 Lean 源码和 139 项既有公理查询记录。查询次数不代表新定理数量。两个源码目录包含同名模块，复现脚本会隔离构建。详见[复现说明](verification/README.md)。

这是独立的组合数学研究快照。原始 GN53 命题要求真双素数，本仓库没有证明该命题。项目使用 OpenAI Codex 辅助研究与整理，尚未通过外部同行评议。引用时请注明具体提交、定理名及其假设。
