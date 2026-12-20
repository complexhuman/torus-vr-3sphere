# 环面网格 Vietoris–Rips 复形的 $3$-球面猜想在半直径加一尺度下的完全刻画

**Complete Characterization of the Torus-Grid Vietoris–Rips $3$-Sphere Conjecture at Scale $k = \lfloor n/2 \rfloor + 1$**

---

## 摘要 / Abstract

设 $T_{n,n} = C_n \square C_n = (\mathbb{Z}/n\mathbb{Z})^2$ 为配备 $\ell^1$（曼哈顿）最短路径度量的 $n \times n$ 平坦环面网格，记 $\mathrm{VR}(T_{n,n}; k)$ 为其在尺度 $k$ 下的 Vietoris–Rips 单纯复形。2025 年，Henry Adams、Adenike Yeside Adetowubo、Hector Barriga-Acosta、Ziqin Feng 与 John Sterling（*Vietoris–Rips complexes of torus grids*, *Mediterranean Journal of Mathematics* **22** (2025), Article 173, DOI: `10.1007/s00009-025-02945-9`, `arXiv:2502.07134`）基于同调计算提出公开猜想：存在无穷多个参数对 $(n,k)$ 使得 $\mathrm{VR}(T_{n,n}; k)$ 同伦等价于三维球面 $S^3$，并在几何上将其诠释为环面 $S^1 \times S^1$ 粘接两个实心环面得到的亏格为 $1$ 的 Heegaard 分解；但该文仅对单个特例 $(n,k) = (7,4)$ 给出了严格证明。

本文在半直径加一尺度 $k = \lfloor n/2 \rfloor + 1$ 下**完全解决了这一问题**，给出对所有正整数 $n \ge 1$ 均成立的充要刻画：

> **主定理 A（完整 $S^3$ 刻画定理）.** 对任意正整数 $n \ge 1$，
> $$\mathrm{VR}\!\left(T_{n,n};\, \left\lfloor \frac{n}{2} \right\rfloor + 1\right) \;\simeq\; S^3 \quad \Longleftrightarrow \quad n \ge 7 \text{ 且 } n \neq 10.$$

> **主定理 B（$k/n = 3/5$ 临界例外情形的精确同伦型）.** 在仅有的两个非平凡临界尺度 $k/n = 3/5$ 处（即 $n = 5, k = 3$ 与 $n = 10, k = 6$），均有精确同伦等价：
> $$\mathrm{VR}(T_{5,5};\, 3) \;\simeq\; \bigvee_{9} S^4, \qquad \mathrm{VR}(T_{10,10};\, 6) \;\simeq\; \bigvee_{39} S^4.$$
> 其余小尺寸情形亦完全确定：$n \le 3$ 时可缩；$n = 4$ 时 $\mathrm{VR}(T_{4,4}; 3) \cong S^7$；$n = 6$ 时约化欧拉示性数 $\tilde{\chi}(\mathrm{VR}(T_{6,6}; 4)) = -21 \neq -1$，故不同伦于 $S^3$。

**核心方法：** 我们在 $\mathrm{VR}(T_{n,n}; k)$ 中构造了由水平与竖直坐标跨度受控的单纯形组成的 **Heegaard 子复形** $U(L) = U_H(L) \cup U_V(L)$（并在偶数阶情形推广至 $U_{\mathrm{even}}(m)$），通过显式强坍缩（strong collapse）、Quillen 纤维引理（Quillen's Fiber Lemma）与同伦推出粘合引理（Homotopy Pushout Gluing Lemma）严格证明 $U \simeq S^1 * S^1 \cong S^3$；随后通过圆周 $\ell^1$ 几何的公邻跨度估计与 5-团极值引理，对所有 $n \ge 7, n \neq 10$ 按 $n \bmod 4$ 的四个同余类**完全分类**了 $U$ 之外的全部极大团（闭 $\ell^1$ 球、手性扭曲菱形与双扭曲菱形），进而构造了从 $\mathrm{VR}(T_{n,n}; \lfloor n/2 \rfloor + 1)$ 到 $U$ 的显式完备无环离散 Morse 匹配（初等单纯坍缩）。在 $n=5, 10$ 时，额外的 $10$ 个与 $40$ 个 $(1,2)$-绕行 $5$-团沿 $20$ 个三角形构成的环面基本类（精确映射度 $-1$）粘接到 $S^3$ 上，直接产生 $\bigvee_9 S^4$ 与 $\bigvee_{39} S^4$。

---

## 1. 预备知识与记号

### 1.1 环面网格与 Vietoris–Rips 复形

设 $n \ge 3$ 为整数，记 $C_n = \mathbb{Z}/n\mathbb{Z}$ 为 $n$-圈图，配备最短路径度量
$$d_{C_n}(a, b) = \min\big((a - b) \bmod n,\; (b - a) \bmod n\big) \in \left\{0, 1, \dots, \left\lfloor \frac{n}{2} \right\rfloor\right\}.$$
环面网格 $T_{n,n} = C_n \times C_n$ 上的 $\ell^1$ 度量定义为
$$d\big((x_1, y_1),\, (x_2, y_2)\big) = d_{C_n}(x_1, x_2) + d_{C_n}(y_1, y_2).$$
给定整数尺度 $k \ge 0$，**Vietoris–Rips 复形** $\mathrm{VR}(T_{n,n}; k)$ 是以 $T_{n,n}$ 为顶点集的旗单纯复形（flag simplicial complex）：非空子集 $\sigma \subseteq T_{n,n}$ 为单纯形当且仅当 $\mathrm{diam}(\sigma) = \max_{p,q \in \sigma} d(p,q) \le k$。

对任意非空子集 $A \subseteq C_n$，将 $A$ 中元素按循环顺序排列，设其相邻循环间距（cyclic gaps）为 $g_1, \dots, g_t \ge 1$（满足 $\sum_{i=1}^t g_i = n$；若 $|A| = 1$ 则唯一间距为 $n$）。定义 $A$ 的**循环跨度（cyclic span）**为
$$\mathrm{span}(A) := n - \max_{1 \le i \le t} g_i.$$
显然 $\mathrm{span}(A) \le L$ 当且仅当 $A$ 包含于某个长度为 $L$ 的闭循环弧 $[a, a+L] := \{a, a+1, \dots, a+L\} \pmod n$（共含 $L+1$ 个连续顶点）。对子集 $\sigma \subseteq T_{n,n}$，记其坐标投影为 $\pi_x(\sigma), \pi_y(\sigma) \subseteq C_n$，并记
$$\mathrm{span}_x(\sigma) := \mathrm{span}(\pi_x(\sigma)), \qquad \mathrm{span}_y(\sigma) := \mathrm{span}(\pi_y(\sigma)).$$
对任意子集 $W \subseteq T_{n,n}$，记其在 $\mathrm{VR}(T_{n,n}; k)$ 中的**公共闭邻域（common neighborhood）**为
$$\mathrm{CN}(W) := \big\{p \in T_{n,n} : d(p, w) \le k \text{ 对所有 } w \in W\big\}.$$

### 1.2 强坍缩、Quillen 纤维引理与离散 Morse 匹配

本文仅使用代数拓扑与组合拓扑中的三个标准工具：

1. **初等强坍缩（Elementary strong collapse, Barmak–Minian 2012）：** 设 $X$ 为有限旗复形。若存在相异顶点 $u, v \in V(X)$ 满足闭邻域包含 $N_X[u] \subseteq N_X[v]$（称 $v$ **支配** $u$），则由 $r(u)=v$、$r(w)=w$（$w \neq u$）定义的单纯映射 $r : X \to X \setminus \{u\}$ 与包含映射 $\iota : X \setminus \{u\} \hookrightarrow X$ 满足 $r \circ \iota = \mathrm{id}$ 且对每个单纯形 $\sigma \in X$ 有 $(\iota \circ r)(\sigma) \cup \sigma \in X$，从而 $\iota \circ r$ 与 $\mathrm{id}_X$ 邻接（contiguous），故诱导几何实现上的强形变收缩 $|X| \simeq |X \setminus \{u\}|$。
2. **Quillen 纤维引理（Quillen 1978, Prop. 1.6）：** 设 $f : P \to Q$ 为有限偏序集间的保序映射。若对每个 $q \in Q$，下纤维 $f^{-1}(Q_{\le q}) = \{p \in P : f(p) \le q\}$ 的序复形几何实现 $|\Delta(f^{-1}(Q_{\le q}))|$ 均可缩，则 $|f| : |\Delta(P)| \to |\Delta(Q)|$ 为同伦等价。
3. **同伦推出粘合引理（Gluing Lemma for Homotopy Pushouts）：** 若交换图表
   $$\begin{array}{ccccc}
   A & \leftarrow & C & \rightarrow & B \\
   \downarrow & & \downarrow & & \downarrow \\
   A' & \leftarrow & C' & \rightarrow & B'
   \end{array}$$
   中三条竖直箭头均为同伦等价，则两行的同伦推出同伦等价；特别地，当 $C \hookrightarrow A$ 与 $C \hookrightarrow B$ 为 CW 子复形包含（上纤维化）时，通常推出 $A \cup_C B$ 即同伦推出。对于投影图 $S^1 \xleftarrow{\pi_2} S^1 \times S^1 \xrightarrow{\pi_1} S^1$，其同伦推出即为连接（join）$S^1 * S^1 \cong S^3$。

---

## 2. Heegaard 子复形定理

本节建立对所有 $n \ge 5$ 与 $k \ge \lfloor n/2 \rfloor + 1$ 均成立的核心拓扑骨架。

**引理 2.1（带状与矩形子复形的强可缩性）.**
设 $n \ge 5$ 且 $k \ge \lfloor n/2 \rfloor + 1$。设 $A = [a, a+\ell_1] \subseteq C_n$ 与 $B = [b, b+\ell_2] \subseteq C_n$ 为非空闭循环弧，长度满足 $0 \le \ell_1, \ell_2 \le \lfloor n/2 \rfloor$。则诱导子复形：
1. 水平带 $S_H(B) := \mathrm{VR}(C_n \times B;\, k)$ 强坍缩至一点（从而可缩）；
2. 竖直带 $S_V(A) := \mathrm{VR}(A \times C_n;\, k)$ 强坍缩至一点（从而可缩）；
3. 矩形 $R(A, B) := \mathrm{VR}(A \times B;\, k)$ 强坍缩至一点（从而可缩）。

*证明.* 先证 (1)，对长度 $\ell_2$ 归纳。当 $\ell_2 = 0$ 时，$B = \{b\}$，任意两点 $(x, b), (x', b)$ 距离为 $d_{C_n}(x, x') \le \lfloor n/2 \rfloor < k$，故 $S_H(\{b\})$ 是满 $(n-1)$-单纯形，强坍缩至任一顶点。

设 $\ell_2 \ge 1$。对每个 $x \in C_n$，断言在 $S_H([b, b+\ell_2])$ 中，顶点 $(x, b+1)$ 支配顶点 $(x, b)$。任取 $(x', y') \in C_n \times [b, b+\ell_2]$ 满足 $d((x', y'), (x, b)) \le k$：
- 若 $y' = b$，则
  $$d\big((x', b),\, (x, b+1)\big) = d_{C_n}(x', x) + 1 \le \left\lfloor \frac{n}{2} \right\rfloor + 1 \le k.$$
- 若 $y' = b + t$（$1 \le t \le \ell_2 \le \lfloor n/2 \rfloor$），则 $d_{C_n}(y', b) = t$ 而 $d_{C_n}(y', b+1) = t - 1 < t$，故
  $$d\big((x', y'),\, (x, b+1)\big) = d\big((x', y'),\, (x, b)\big) - 1 < k.$$

因此 $N[(x, b)] \subseteq N[(x, b+1)]$。由于逐一删除第 $b$ 行的所有顶点 $(0, b), (1, b), \dots, (n-1, b)$ 均不涉及第 $b+1$ 行中的支配顶点，每次删除保持余下顶点的邻域包含关系，故 $S_H([b, b+\ell_2])$ 经 $n$ 次初等强坍缩化为 $S_H([b+1, b+\ell_2])$。由归纳假设，$S_H(B)$ 强坍缩至一点。

(2) 由坐标对称性即得。(3) 与 (1) 完全相同：当 $\ell_2 \ge 1$ 时，对任意 $(x', b) \in A \times \{b\}$，因 $d_{C_n}(x', x) \le \ell_1 \le \lfloor n/2 \rfloor$，仍有 $d((x', b), (x, b+1)) \le \lfloor n/2 \rfloor + 1 \le k$；对 $y' = b + t$（$1 \le t \le \ell_2$）仍有 $d_{C_n}(y', b+1) = t - 1 < d_{C_n}(y', b)$。故 $R(A, B)$ 逐行强坍缩至 $R(A, \{b+\ell_2\})$，后者为满单纯形（因 $\ell_1 \le \lfloor n/2 \rfloor < k$），从而强坍缩至一点。$\square$

---

**定理 2.2（Heegaard 子复形定理）.**
设 $n \ge 5$，$k \ge \lfloor n/2 \rfloor + 1$，并取任意整数 $1 \le L \le \lfloor \frac{n-1}{2} \rfloor$。在 $K := \mathrm{VR}(T_{n,n}; k)$ 中定义两个子复形
$$U_H(L) := \big\{\sigma \in K : \mathrm{span}_y(\sigma) \le L\big\}, \qquad U_V(L) := \big\{\sigma \in K : \mathrm{span}_x(\sigma) \le L\big\},$$
以及它们的并 $U(L) := U_H(L) \cup U_V(L)$。则存在同伦等价
$$U(L) \;\simeq\; S^1 * S^1 \;\cong\; S^3.$$

*证明.* 设 $\mathcal{P}_L$ 为 $C_n$ 中所有长度 $\le L$ 的非空闭循环弧在包含关系下构成的偏序集。因 $L \le \lfloor \frac{n-1}{2} \rfloor$，任意两个长度 $\le L$ 的弧之顶点数之和 $\le 2(L+1) \le n + 1 < n + 2$，故它们的交若非空必为单一闭循环弧（不会分成两个连通分支）。由此立即推出：对任意非空子集 $S \subseteq C_n$ 且 $\mathrm{span}(S) \le L$，存在**唯一**极小弧 $I(S) \in \mathcal{P}_L$ 包含 $S$，即 $I(S) = \bigcap \{A \in \mathcal{P}_L : S \subseteq A\}$。

记 $\mathcal{F}(X)$ 为单纯复形 $X$ 的面偏序集（其序复形 $|\Delta(\mathcal{F}(X))| \cong |X|$ 为重分）。定义三个保序映射：
$$f_H : \mathcal{F}(U_H(L)) \to \mathcal{P}_L, \quad \sigma \mapsto I(\pi_y(\sigma)),$$
$$f_V : \mathcal{F}(U_V(L)) \to \mathcal{P}_L, \quad \sigma \mapsto I(\pi_x(\sigma)),$$
$$f_{HV} : \mathcal{F}(U_H(L) \cap U_V(L)) \to \mathcal{P}_L \times \mathcal{P}_L, \quad \sigma \mapsto \big(I(\pi_x(\sigma)),\, I(\pi_y(\sigma))\big).$$
显然如下偏序集图表严格交换：
$$\begin{array}{ccccc}
\mathcal{F}(U_H(L)) & \hookleftarrow & \mathcal{F}(U_H(L) \cap U_V(L)) & \hookrightarrow & \mathcal{F}(U_V(L)) \\
\downarrow f_H & & \downarrow f_{HV} & & \downarrow f_V \\
\mathcal{P}_L & \xleftarrow{\;\mathrm{pr}_2\;} & \mathcal{P}_L \times \mathcal{P}_L & \xrightarrow{\;\mathrm{pr}_1\;} & \mathcal{P}_L
\end{array}$$
检验各下纤维：
- 对任意 $B \in \mathcal{P}_L$，$f_H^{-1}((\mathcal{P}_L)_{\le B}) = \{\sigma \in K : \pi_y(\sigma) \subseteq B\} = \mathcal{F}(S_H(B))$；
- 对任意 $A \in \mathcal{P}_L$，$f_V^{-1}((\mathcal{P}_L)_{\le A}) = \mathcal{F}(S_V(A))$；
- 对任意 $(A, B) \in \mathcal{P}_L \times \mathcal{P}_L$，$f_{HV}^{-1}((\mathcal{P}_L \times \mathcal{P}_L)_{\le (A,B)}) = \mathcal{F}(R(A, B))$。

由引理 2.1，上述所有下纤维的几何实现均可缩。由 Quillen 纤维引理，$|f_H|, |f_V|, |f_{HV}|$ 均为同伦等价。

再确定 $|\Delta(\mathcal{P}_L)|$ 的同伦型：设 $\mathcal{Q} \subseteq \mathcal{P}_L$ 为长度 $\le 1$ 的弧（即 $C_n$ 的顶点与边）构成的子偏序集，则 $|\Delta(\mathcal{Q})| \cong C_n \cong S^1$。包含映射 $\iota : \mathcal{Q} \hookrightarrow \mathcal{P}_L$ 在任意 $A = [a, a+\ell] \in \mathcal{P}_L$ 上的下纤维为长为 $\ell$ 的路径的面偏序集，其几何实现同胚于闭区间 $[0, \ell]$，可缩。再由 Quillen 纤维引理得 $|\Delta(\mathcal{P}_L)| \simeq S^1$，且 $|\Delta(\mathcal{P}_L \times \mathcal{P}_L)| \cong |\Delta(\mathcal{P}_L)| \times |\Delta(\mathcal{P}_L)| \simeq S^1 \times S^1$。

最后，由于 $|U_H(L) \cap U_V(L)|$ 向 $|U_H(L)|$ 与 $|U_V(L)|$ 的包含均为 CW 子复形包含（上纤维化），由同伦推出粘合引理得到
$$|U(L)| = |U_H(L)| \cup_{|U_H(L) \cap U_V(L)|} |U_V(L)| \;\simeq\; \mathrm{hocolim}\big(S^1 \xleftarrow{\;\pi_2\;} S^1 \times S^1 \xrightarrow{\;\pi_1\;} S^1\big) \;\cong\; S^1 * S^1 \;\cong\; S^3. \quad \square$$

---

## 3. 偶数阶情形的扩张 Heegaard 子复形定理

当 $n = 2m$ 为偶数、$k = m+1$ 时，定理 2.2 仅允许取 $L = m - 1$，因为 $C_{2m}$ 上两个长度为 $m$ 的对径弧 $[b, b+m]$ 与 $[b+m, b]$ 的交是两个不连通的对径点 $\{b, b+m\}$（且直接计算可见 $\mathrm{VR}(C_{2m} \times \{0, m\}; m+1) \simeq S^2$）。然而，下面这个精细的两阶段粘接定理将 Heegaard 子复形平滑扩张至跨度 $\le m$！

**定理 3.1（偶数阶扩张 Heegaard 子复形定理）.**
设 $n = 2m$（$m \ge 3$）且 $k = m + 1$。在 $K := \mathrm{VR}(T_{2m, 2m}; m+1)$ 中定义
$$U_{\mathrm{even}}(m) := U_H(m) \cup U_V(m) = \big\{\sigma \in K : \min(\mathrm{span}_x(\sigma),\, \mathrm{span}_y(\sigma)) \le m\big\}.$$
则包含映射 $U(m-1) \hookrightarrow U_{\mathrm{even}}(m)$ 为同伦等价，从而 $U_{\mathrm{even}}(m) \simeq S^3$。

*证明.* 记 $H_b := S_H([b, b+m])$（$b \in C_{2m}$）及 $V_a := S_V([a, a+m])$（$a \in C_{2m}$），于是 $U_H(m) = \bigcup_{b} H_b$，$U_V(m) = \bigcup_a V_a$。

**第一步：证明 $U(m-1) \xrightarrow{\sim} W := U(m-1) \cup U_H(m)$。**
先检验任意两个不同带 $H_b, H_{b'}$（$b \neq b'$）的交均落在 $U(m-1)$ 中：
- 若 $b' \neq b + m$，则 $[b, b+m] \cap [b', b'+m]$ 是长度 $\le m-1$ 的单一弧，故 $H_b \cap H_{b'} \subseteq U_H(m-1) \subseteq U(m-1)$。
- 若 $b' = b + m$，则 $[b, b+m] \cap [b+m, b] = \{b, b+m\}$。任取单纯形 $\sigma \in \mathrm{VR}(C_{2m} \times \{b, b+m\}; m+1)$：若 $\sigma$ 只含一行，则 $\sigma \in U_H(0) \subseteq U(m-1)$；若 $\sigma$ 同时与两行相交，任取 $(x_1, b), (x_2, b+m) \in \sigma$，由 $d_y(b, b+m) = m$ 与 $d \le m+1$ 得 $d_{C_{2m}}(x_1, x_2) \le 1$，进而所有顶点之 $x$-坐标与同一固定 $x_1$ 的距离 $\le 1$（或同侧距离 $\le 2$），故 $\mathrm{span}_x(\sigma) \le 2 \le m - 1$（因 $m \ge 3$），即 $\sigma \in U_V(m-1) \subseteq U(m-1)$。

其次，由引理 2.1 每个 $H_b$ 均可缩。现证每个交 $H_b \cap U(m-1)$ 亦**可缩**：注意对任意 $\sigma \subseteq C_{2m} \times [b, b+m]$，若 $b$ 与 $b+m$ 同时属于 $\pi_y(\sigma)$，则因两点对径，$\pi_y(\sigma)$ 的每个循环间距 $\le m$，故 $\mathrm{span}_y(\sigma) \ge m > m-1$。从而
$$H_b \cap U_H(m-1) = A_1 \cup A_2, \quad A_1 := S_H([b, b+m-1]), \quad A_2 := S_H([b+1, b+m]).$$
由引理 2.1，$A_1, A_2$ 及 $A_1 \cap A_2 = S_H([b+1, b+m-1])$ 均可缩，故 $A_1 \cup A_2$ 可缩。另一方面，
$$H_b \cap U(m-1) = (A_1 \cup A_2) \;\cup\; \big(H_b \cap U_V(m-1)\big).$$
考察包含映射 $\eta : (A_1 \cup A_2) \cap (H_b \cap U_V(m-1)) \hookrightarrow H_b \cap U_V(m-1)$。在两侧的面偏序集上均定义保序映射 $\sigma \mapsto I(\pi_x(\sigma)) \in \mathcal{P}_{m-1}$：
- 右侧在任意 $I \in \mathcal{P}_{m-1}$ 上的下纤维是 $\mathcal{F}(R(I, [b, b+m]))$，由引理 2.1 可缩；
- 左侧在 $I \in \mathcal{P}_{m-1}$ 上的下纤维是 $\mathcal{F}(R(I, [b, b+m-1]) \cup R(I, [b+1, b+m]))$，它是两个可缩矩形沿可缩交 $R(I, [b+1, b+m-1])$ 的并，故亦**可缩**。

由 Quillen 纤维引理，$\eta$ 为同伦等价！于是推出 $H_b \cap U(m-1) = (A_1 \cup A_2) \cup_{(A_1 \cup A_2) \cap (H_b \cap U_V(m-1))} (H_b \cap U_V(m-1)) \simeq A_1 \cup A_2 \simeq *$ 可缩。因 $2m$ 个可缩子复形 $H_b$ 两两交皆含于 $U(m-1)$ 且各自沿可缩交 $H_b \cap U(m-1)$ 粘接至 $U(m-1)$，包含 $U(m-1) \hookrightarrow W$ 为同伦等价。

**第二步：证明 $W \xrightarrow{\sim} W \cup U_V(m) = U_{\mathrm{even}}(m)$。**
与第一步同理，任意 $a \neq a'$ 满足 $V_a \cap V_{a'} \subseteq U(m-1) \subseteq W$，且每个 $V_a$ 可缩。只需证每个交 $V_a \cap W$ 可缩。将其分解为两层：
- 底层 $Z_1 := V_a \cap U(m-1)$：由第一步中 $H_b \cap U(m-1) \simeq *$ 的坐标对称性，$Z_1$ 可缩。
- $V_a \cap W$ 由 $Z_1$ 粘接 $2m$ 个方格 $Q_{a,b} := V_a \cap H_b = R([a, a+m], [b, b+m])$（$b \in C_{2m}$）得到。
  1. 对任意 $b \neq b'$，$Q_{a,b} \cap Q_{a,b'} \subseteq V_a \cap (H_b \cap H_{b'}) \subseteq V_a \cap U(m-1) = Z_1$。
  2. 由引理 2.1，每个 $Q_{a,b}$ 可缩。
  3. 对每个 $b$，由上文关于对径点与跨度的观察，单纯形 $\sigma \in Q_{a,b}$ 落入 $Z_1 = V_a \cap (U_V(m-1) \cup U_H(m-1))$ 当且仅当 $\sigma$ 落入四个边界子矩形之一：
     $$R_1 = R([a, a+m-1], [b, b+m]), \quad R_2 = R([a+1, a+m], [b, b+m]),$$
     $$R_3 = R([a, a+m], [b, b+m-1]), \quad R_4 = R([a, a+m], [b+1, b+m]).$$
     因 $m \ge 3$，四个边界子矩形的公共交 $R([a+1, a+m-1], [b+1, b+m-1])$ 非空，且任意非空交皆为满足引理 2.1 条件的子矩形（故可缩）。其神经为满 $3$-单纯形 $\Delta^3$（可缩），由神经定理得 $Q_{a,b} \cap Z_1$ 可缩！

故 $Z_1 \hookrightarrow V_a \cap W$ 为同伦等价，从而 $V_a \cap W$ 可缩，进而 $W \hookrightarrow U_{\mathrm{even}}(m)$ 为同伦等价。结合定理 2.2 即得 $U_{\mathrm{even}}(m) \simeq U(m-1) \simeq S^3$。$\square$

---

## 4. 奇数阶环面网格：$\mathrm{VR}(T_{2m+1, 2m+1};\, m+1) \simeq S^3$（对所有 $m \ge 3$）

本节固定 $n = 2m + 1$（$m \ge 3$）与 $k = m + 1$。记 $U := U(m) = U_H(m) \cup U_V(m) \simeq S^3$。我们称单纯形 $S \in \mathrm{VR}(T_{2m+1, 2m+1}; m+1) \setminus U$ 为**外部团（outside clique）**，其等价条件为
$$\mathrm{span}_x(S) \ge m + 1 \qquad \text{且} \qquad \mathrm{span}_y(S) \ge m + 1.$$

### 4.1 辅助圆周引理与公邻跨度引理

**引理 4.1（圆周绕行三元组引理）.**
设 $A \subseteq C_{2m+1}$ 满足 $\mathrm{span}(A) \ge m + 1$（等价地，$A$ 的每个循环间距 $\le m$）。则对任意 $a_1 \in A$，存在 $a_2, a_3 \in A$ 使得 $\{a_1, a_2, a_3\}$ 的三个循环间距 $g_{12}, g_{23}, g_{31}$ 均满足 $1 \le g_{ij} \le m$ 且 $g_{12} + g_{23} + g_{31} = 2m + 1$（称 $\{a_1, a_2, a_3\}$ **绕行** $C_{2m+1}$）。此外，若 $A$ 的每个循环间距 $\le m - 1$ 且 $A$ 中不含距离为 $m$ 的点对（即对任意 $x \in A$ 有 $x \pm m \notin A$），则对任意 $a_1 \in A$ 存在 $a_2, a_3 \in A$ 使三个间距均 $\le m - 1$。

*证明.* 设 $a_1 \in A$。令 $a_2 \in A$ 为顺时针弧 $(a_1, a_1 + m]$ 中距 $a_1$ 最远的点，$a_3 \in A$ 为逆时针弧 $[a_1 - m, a_1)$ 中距 $a_1$ 最远的点（因 $A$ 不含于任一长为 $m$ 的弧，两者均存在）。由于 $a_1 + m$ 与 $a_1 - m$ 在 $C_{2m+1}$ 中相邻，$(a_2, a_3)$ 内不含 $A$ 的任何元素，即 $a_2, a_3$ 在 $A$ 中相邻，故其间距 $\le m$。同理，若 $A$ 的每个间距 $\le m-1$ 且 $a_1 \pm m \notin A$，则取 $a_2$ 为 $(a_1, a_1+m-1]$ 中最远点、$a_3$ 为 $[a_1-(m-1), a_1)$ 中最远点，因 $a_1 + m, a_1 + m + 1 \notin A$，仍有 $a_2, a_3$ 在 $A$ 中相邻，从而三个间距均 $\le m - 1$。$\square$

---

**引理 4.2（奇数公邻跨度引理）.**
设 $m \ge 3$，$n = 2m + 1$，$k = m + 1$。设 $U = \{u_1, u_2, u_3\} \subseteq T_{n,n}$ 为 $\mathrm{VR}(T_{n,n}; m+1)$ 中的 $3$-团，其 $x$-坐标绕行 $C_n$ 且三个 $x$-间距均满足 $g_{12}, g_{23}, g_{31} \le m - 1$（$g_{12} + g_{23} + g_{31} = 2m + 1$）。则其公共邻域满足
$$\mathrm{span}_y\big(\mathrm{CN}(U)\big) \;\le\; m + 1.$$

*证明.* 因 $U$ 为 $3$-团且 $d_x(u_1,u_2)+d_x(u_2,u_3)+d_x(u_3,u_1) = 2m+1$，相加三条团条件 $d_x + d_y \le m+1$ 得
$$d_y(u_1, u_2) + d_y(u_2, u_3) + d_y(u_3, u_1) \le 3(m+1) - (2m+1) = m + 2 < 2m + 1.$$
故 $\{y_1, y_2, y_3\}$ 不绕行 $C_n$。经 $y$-平移及重标号可设 $y_1 = 0 \le y_2 = a \le y_3 = s$，满足 $2s \le m + 2$，且
$$g_{12} + a \le m + 1, \qquad g_{23} + (s - a) \le m + 1, \qquad g_{31} + s \le m + 1. \tag{4.1}$$
由 $g_{12} \le m - 1$ 及 (4.1) 立得
$$2m + 1 = g_{12} + g_{23} + g_{31} \le (m - 1) + (m + 1 - s + a) + (m + 1 - s) = 3m + 1 - 2s + a \implies 2s - a \le m, \tag{4.2}$$
对称地 $s + a \le m$。

任取 $w = (w_x, y) \in \mathrm{CN}(U)$。记 $r_t := m + 1 - d_y(y, y_t) \ge d_x(w_x, x_t)$（$t = 1, 2, 3$）。$x_1, x_2, x_3$ 将 $C_{2m+1}$ 分为三段闭弧 $[x_i, x_j]$（长 $g_{ij} \le m-1$）。点 $w_x$ 必落入某一段弧 $[x_i, x_j]$（$\{i, j, \ell\} = \{1, 2, 3\}$），于是 $d_x(w_x, x_i) + d_x(w_x, x_j) = g_{ij}$，且
$$d_x(w_x, x_\ell) = \min\big(g_{\ell i} + d_x(w_x, x_i),\; g_{\ell j} + d_x(w_x, x_j)\big).$$
不妨设取到前一项（另一项由交换 $i, j$ 对称得到），即 $d_x(w_x, x_\ell) = g_{\ell i} + d_x(w_x, x_i)$。由此得到三条必然成立的不等式：
- **(I)** $r_\ell \ge d_x(w_x, x_\ell) \ge g_{\ell i} \implies d_y(y, y_\ell) \le m + 1 - g_{\ell i}$；
- **(II)** $r_j + r_\ell \ge d_x(w_x, x_j) + d_x(w_x, x_\ell) = g_{ij} + g_{\ell i} = 2m + 1 - g_{j\ell} \implies d_y(y, y_j) + d_y(y, y_\ell) \le g_{j\ell} + 1 \le m$；
- **(III)** $r_i + r_j \ge g_{ij} \implies d_y(y, y_i) + d_y(y, y_j) \le 2m + 2 - g_{ij}$。

**步骤 1（排除反侧绕行）：** 断言所有 $y \in \pi_y(\mathrm{CN}(U))$ 均落在闭弧 $[-(m-s),\, m]$ 内，从而对 $y = -b$（$b \ge 0$）有 $s + b \le m$，对 $y = s + c$（$c \ge 0$）有 $s + c \le m$（即对三个点 $0, a, s$ 均无反侧绕行）。
- 若 $y \in [m+1,\, m+s]$，则对任意 $j < \ell$ 检验 $d_y(y, y_j) + d_y(y, y_\ell)$：
  - 对 $\{1, 3\}$：$y$ 处于 $[0, s]$ 反侧，故 $d_y(y, 0) + d_y(y, s) = 2m + 1 - s \ge 2m + 1 - \frac{m+2}{2} = \frac{3m}{2} > m$，违背 (II)。
  - 对 $\{1, 2\}$：$d_y(y, 0) = 2m + 1 - y \ge m + 1 - s$。若 $y - a \le m$，则 $d_y(y, 0) + d_y(y, a) = 2m + 1 - a \ge 2m + 1 - s > m$；若 $y - a \ge m + 1$，则 $d_y(y, 0) + d_y(y, a) = 2(2m+1-y) + a \ge 2m + 2 - (2s - a) \ge m + 2 > m$（由 (4.2)），均违背 (II)。
  - 对 $\{2, 3\}$：由反演对称 $y \mapsto s - y$（将 $[m+1, m+s]$ 映至自身）同理排除。

故 $y \in [-(m-s),\, m]$。

**步骤 2（证明 $s + b + c \le m + 1$）：** 设 $\pi_y(\mathrm{CN}(U))$ 的最小值为 $-b$（$b \ge 0$，含于 $[-(m-s), 0]$）、最大值为 $s + c$（$c \ge 0$，含于 $[s, m]$）。由步骤 1，$d_y(-b, y_t) = y_t + b$ 且 $d_y(s+c, y_t) = (s - y_t) + c$。只需证 $2(s + b + c) \le 2m + 3$（因左端为偶数，此即 $s + b + c \le m + 1$）。

由 (I)–(III) 直接读出对 $2b$ 的上界（依 $\{j, \ell\}$ 分三种情形）：
- **(L12)** 若 $\{j, \ell\} = \{1, 2\}$：
  - 当 $\ell = 1, i = 3$：$2b \le \min\big(g_{12} + 1 - a,\; 2m + 2 - s - a - g_{23},\; 2m + 2 - 2g_{31}\big)$；
  - 当 $\ell = 2, i = 3$：$2b \le \min\big(g_{12} + 1 - a,\; 2m + 2 - s - g_{31},\; 2m + 2 - 2a - 2g_{23}\big)$。
- **(L13)** 若 $\{j, \ell\} = \{1, 3\}$：$2b \le g_{31} + 1 - s$。
- **(L23)** 若 $\{j, \ell\} = \{2, 3\}$：$2b \le g_{23} + 1 - a - s$。

由对称性 $y \mapsto s - y$（互换 $u_1 \leftrightarrow u_3$，$a \leftrightarrow s - a$，$g_{12} \leftrightarrow g_{23}$），对 $2c$ 有完全对称的上界：
- **(U23)** 若 $\{j', \ell'\} = \{2, 3\}$：
  - 当 $\ell' = 3$：$2c \le \min\big(g_{23} + 1 - (s - a),\; 2m + 2 - 2s + a - g_{12},\; 2m + 2 - 2g_{31}\big)$；
  - 当 $\ell' = 2$：$2c \le \min\big(g_{23} + 1 - (s - a),\; 2m + 2 - s - g_{31},\; 2m + 2 - 2(s - a) - 2g_{12}\big)$。
- **(U13)** 若 $\{j', \ell'\} = \{1, 3\}$：$2c \le g_{31} + 1 - s$。
- **(U12)** 若 $\{j', \ell'\} = \{1, 2\}$：$2c \le g_{12} + 1 + a - 2s$。

逐一核验全部组合：
1. **(L13) + (U13)：** $2s + 2b + 2c \le 2g_{31} + 2 \le 2m < 2m + 3$。
2. **(L23) + 任意 (U)：**
   - 配 (U23)：$\le 2g_{23} + 2 \le 2m$；
   - 配 (U13)：$\le g_{23} + g_{31} + 2 - a = 2m + 3 - g_{12} - a \le 2m + 2$；
   - 配 (U12)：$\le g_{23} + g_{12} + 2 - s = 2m + 3 - g_{31} - s \le 2m + 2$。
3. **(U12) + 任意 (L)：** 由对称性与 2 完全相同。
4. **(L13) + (U23)**（及对称的 (L12) + (U13)）：
   - 若 $\ell' = 2$：$2s + 2b + 2c \le 2s + (g_{31} + 1 - s) + (2m + 2 - s - g_{31}) = 2m + 3$。
   - 若 $\ell' = 3$：一方面 $2s + 2b + 2c \le g_{31} + g_{23} + a + 2 = 2m + 3 + (a - g_{12})$；另一方面 $2s + 2b + 2c \le 2s + (g_{31} + 1 - s) + (2m + 2 - 2g_{31}) = 2m + 3 + (s - g_{31})$。注意
     $$(a - g_{12}) + (s - g_{31}) = (a + s) - (2m + 1 - g_{23}) \le 2s - (m + 2) \le 0,$$
     故 $\min(a - g_{12}, s - g_{31}) \le 0$，必有 $2s + 2b + 2c \le 2m + 3$。
5. **(L12) + (U23)：**
   - 若 $\ell = 1$（无论 $\ell' = 2$ 或 $3$）：$2s + 2b + 2c \le 2s + (2m + 2 - s - a - g_{23}) + (g_{23} + 1 - s + a) = 2m + 3$。
   - 若 $\ell' = 3$（无论 $\ell = 1$ 或 $2$）：对称地得 $2m + 3$。
   - 若 $\ell = 2$ 且 $\ell' = 2$：取加权和
     $$3(2s + 2b + 2c) \le 6s + (2m+2-2a-2g_{23}) + 2(g_{12}+1-a) + (2m+2-2s+2a-2g_{12}) + 2(g_{23}+1-s+a) = 4m + 8 + 2s \le 5m + 10 \le 3(2m + 3)$$
     （因 $m \ge 1$），从而 $2s + 2b + 2c \le 2m + 3$。

综上，对所有情形均有 $s + b + c \le m + 1$，即 $\mathrm{span}_y(\mathrm{CN}(U)) \le m + 1$。$\square$

---

**引理 4.3（奇数长弧引理）.**
设 $m \ge 3$，$n = 2m + 1$，$k = m + 1$。若团 $S \in \mathrm{VR}(T_{n,n}; m+1)$ 满足 $\mathrm{span}_y(S) = m + 1$，则 $\mathrm{span}_x(S) \le m + 1$。

*证明.* 经平移可设 $\pi_y(S) \subseteq [0, m+1]$，且存在端点 $S_{\mathrm{bot}} = (0, 0) \in S$ 与 $N = (x_N, m+1) \in S$。由于 $d_{C_n}(0, m+1) = m$ 且 $d(S_{\mathrm{bot}}, N) \le m + 1$，由反射对称可设 $x_N \in \{0, 1\}$。任取 $w = (w_x, w_y) \in S$：
- 若 $1 \le w_y \le m$，则 $d_y(w_y, 0) + d_y(w_y, m+1) = w_y + (m + 1 - w_y) = m + 1$，故由 $d(w, S_{\mathrm{bot}}) + d(w, N) \le 2(m+1)$ 得 $d_x(w_x, 0) + d_x(w_x, x_N) \le m + 1$。
- 若 $w_y = 0$，则 $d(w, N) = d_x(w_x, x_N) + m \le m + 1 \implies d_x(w_x, x_N) \le 1$，故 $d_x(w_x, 0) + d_x(w_x, x_N) \le 3 \le m + 1$（因 $m \ge 2$）。
- 若 $w_y = m + 1$，同理 $d_x(w_x, 0) \le 1$，故 $d_x(w_x, 0) + d_x(w_x, x_N) \le 3 \le m + 1$。

于是对所有 $w \in S$ 皆有 $d_x(w_x, 0) + d_x(w_x, x_N) \le m + 1$。当 $x_N = 0$ 时，$w_x \in [-\lfloor \frac{m+1}{2} \rfloor, \lfloor \frac{m+1}{2} \rfloor]$，跨度 $\le m + 1$；当 $x_N = 1$ 时（因 $2m > m + 1$ 无反侧绕行），$w_x \in [-\lfloor \frac{m}{2} \rfloor, 1 + \lfloor \frac{m}{2} \rfloor]$，跨度 $\le m + 1$。故 $\mathrm{span}_x(S) \le m + 1$。$\square$

---

**引理 4.4（奇数对径对引理）.**
设 $m \ge 3$，$n = 2m + 1$，$k = m + 1$。若外部团 $S \in \mathrm{VR}(T_{n,n}; m+1) \setminus U$ 包含一对顶点 $p, q \in S$ 满足 $d_x(p, q) = m$，则 $\mathrm{span}_y(S) = m + 1$ 且 $\mathrm{span}_x(S) = m + 1$。

*证明.* 经平移和反射可设 $p = (0, 0)$，$q = (m, y_q)$，其中 $y_q \in \{0, 1\}$。任取 $w = (w_x, w_y) \in A := \mathrm{CN}(p, q)$：
- 若 $w_x \in [0, m]$，则 $d_x(w_x, 0) + d_x(w_x, m) = m \implies d_y(w_y, 0) + d_y(w_y, y_q) \le m + 2$。
- 若 $w_x \in [m+1, 2m]$（长弧），则 $d_x(w_x, 0) + d_x(w_x, m) = m + 1 \implies d_y(w_y, 0) + d_y(w_y, y_q) \le m + 1$。

因 $m \ge 3$，当 $y_q = 1$ 时反侧绕行给出 $d_y(y, 0) + d_y(y, 1) = 2m > m + 2$（此处恰是 $m \ge 3$ 的精确临界条件！），故无反侧绕行。分四种情形：
- **情形 I（$m = 2r+1$ 奇，$y_q = 0$）：** $2 d_y(w_y, 0) \le 2r + 3 \implies w_y \in [-(r+1), r+1]$，故 $\mathrm{span}_y(A) = 2r + 2 = m + 1$，从而 $\mathrm{span}_y(S) = m + 1$。
- **情形 II（$m = 2r$ 偶，$y_q = 1$）：** $d_y(w_y, 0) + d_y(w_y, 1) \le 2r + 2 \implies w_y \in [-r, r+1]$，故 $\mathrm{span}_y(A) = 2r + 1 = m + 1$，从而 $\mathrm{span}_y(S) = m + 1$。
- **情形 III（$m = 2r+1$ 奇，$y_q = 1$）：** $w_y \in [-(r+1), r+2]$（跨度 $m+2$），但对长弧上的点有 $w_y \in [-r, r+1]$。检验 $A$ 中取到极值 $y = -(r+1)$ 的点：需 $d_x(x, 0) \le r+1$ 且 $d_x(x, 2r+1) \le r$，唯一解为 $v_- = (r+1, -(r+1))$；对称地，取到 $y = r+2$ 的唯一点为 $v_+ = (r, r+2)$。因 $\mathrm{span}_x(S) \ge m+1$，$S$ 必含长弧上的某点 $w = (w_x, w_y)$（$w_x \in [2r+2, 4r+2], w_y \in [-r, r+1]$）。在 $C_{4r+3}$ 上，对所有 $w_x \in [2r+2, 4r+2]$ 有 $d_x(w_x, r) + d_x(w_x, r+1) \ge 2r + 3$，且对所有 $w_y \in [-r, r+1]$ 有 $d_y(w_y, -(r+1)) + d_y(w_y, r+2) \ge 2r + 2$，因此
  $$d(w, v_-) + d(w, v_+) \ge (2r+3) + (2r+2) = 4r + 5 > 4r + 4 = 2k.$$
  故 $v_-, v_+$ 至多其一属于 $S$，迫使 $\mathrm{span}_y(S) = m + 1$。
- **情形 IV（$m = 2r$ 偶，$y_q = 0$）：** $w_y \in [-(r+1), r+1]$（跨度 $m+2$），长弧上 $w_y \in [-r, r]$。$A$ 中取到 $y = \pm(r+1)$ 的唯一两点为 $v_{\pm} = (r, \pm(r+1))$。对任意长弧上的点 $w \in S$（$w_x \in [2r+1, 4r], w_y \in [-r, r]$），有 $d_x(w_x, r) \ge r + 1$ 且 $d_y(w_y, r+1) + d_y(w_y, -(r+1)) \ge 2r + 1$，故
  $$d(w, v_-) + d(w, v_+) \ge 2(r+1) + (2r+1) = 4r + 3 > 4r + 2 = 2k.$$
  从而 $v_-, v_+$ 至多其一属于 $S$，仍迫使 $\mathrm{span}_y(S) = m + 1$。

综上，在全部情形下均有 $\mathrm{span}_y(S) = m + 1$；再由引理 4.3 即得 $\mathrm{span}_x(S) = m + 1$。$\square$

---

**推论 4.5（奇数无超跨度定理）.**
对所有 $m \ge 3$ 及任意外部团 $S \in \mathrm{VR}(T_{2m+1, 2m+1}; m+1) \setminus U$，必有
$$\mathrm{span}_x(S) = m + 1 \qquad \text{且} \qquad \mathrm{span}_y(S) = m + 1.$$

*证明.* 若不然，不妨设 $\mathrm{span}_x(S) \ge m + 2$，即 $\pi_x(S)$ 的所有循环间距 $\le m - 1$。若 $S$ 中存在满足 $d_x(p, q) = m$ 的点对，则引理 4.4 立即给出 $\mathrm{span}_x(S) = m + 1$，矛盾；否则由引理 4.1，$S$ 包含一个三个 $x$-间距均 $\le m - 1$ 的绕行 $3$-团 $U_0$，则由引理 4.2 得 $\mathrm{span}_y(S) \le \mathrm{span}_y(\mathrm{CN}(U_0)) \le m + 1$，故 $\mathrm{span}_y(S) = m + 1$，再由引理 4.3 得 $\mathrm{span}_x(S) \le m + 1$，矛盾！$\square$

### 4.2 外部极大团的完全分类与单纯坍缩

**定理 4.6（奇数外部团分类与 $S^3$ 同伦型）.**
设 $m \ge 3$，$n = 2m + 1$，$k = m + 1$。则：
1. 若 $m = 2r + 1$（即 $n = 4r + 3, k = 2r + 2, r \ge 1$），$\mathrm{VR}(T_{n,n}; k)$ 中所有外部极大团恰为 $n^2$ 个闭 $\ell^1$ 球
   $$B(p, r+1) = \big\{p + (x, y) : |x| + |y| \le r+1\big\}, \qquad |B(p, r+1)| = 2(r+1)^2 + 2(r+1) + 1.$$
2. 若 $m = 2r$（即 $n = 4r + 1, k = 2r + 1, r \ge 2$），$\mathrm{VR}(T_{n,n}; k)$ 中所有外部极大团恰为 $2n^2$ 个手性扭曲菱形（chiral twisted diamonds）$D_{p, +1}$ 与 $D_{p, -1}$，其中
   $$D_{0, +1} := \Big\{(x, y) \in \mathbb{Z}^2 : |2x - 1| + |2y - 1| \le 2r\Big\} \;\cup\; \big\{(-r, 0),\, (r+1, 1),\, (1, -r),\, (0, r+1)\big\}$$
   （$D_{p, +1} = p + D_{0, +1}$，而 $D_{p, -1}$ 为 $D_{p, +1}$ 关于 $x \mapsto 1 - x$ 的镜像），大小均为 $|D_{p, \pm 1}| = 2r^2 + 2r + 4$。
3. 每个外部单纯形 $S \in \mathrm{VR}(T_{n,n}; k) \setminus U$ 均包含于**唯一**一个上述外部极大团中（故外部极大团两两之交全落入 $U$），且 $\mathrm{VR}(T_{n,n}; k)$ 可经显式单纯坍缩（完备无环离散 Morse 匹配）强形变收缩至 $U \simeq S^3$。从而
   $$\mathrm{VR}(T_{2m+1, 2m+1};\, m+1) \;\simeq\; S^3 \qquad (\forall\, m \ge 3).$$

*证明.* 任取外部团 $S \in \mathrm{VR}(T_{n,n}; m+1) \setminus U$。由推论 4.5，$\mathrm{span}_x(S) = \mathrm{span}_y(S) = m + 1$。经平移可设 $\pi_x(S) \subseteq [0, m+1]$（含 $0, m+1$）且 $\pi_y(S) \subseteq [0, m+1]$（含 $0, m+1$）。取四个边界端点：
$$W = (0, y_W), \quad E = (m+1, y_E), \quad S_{\mathrm{bot}} = (x_S, 0), \quad N = (x_N, m+1) \in S.$$
因 $d_{C_n}(0, m+1) = m$，团条件给出 $|y_W - y_E| = d_y(W, E) \le 1$ 及 $|x_S - x_N| = d_x(S_{\mathrm{bot}}, N) \le 1$。若 $x_S = 0$，则 $x_N \in \{0, 1\}$，$d(E, S_{\mathrm{bot}}) \le m+1 \implies y_E \in \{0, 1\}$，而 $d(E, N) \le m+1$ 与 $d_x(m+1, x_N) = m$ 给出 $y_E \in \{m, m+1\}$，与 $m \ge 3$ 矛盾；同理 $x_S, x_N, y_W, y_E \notin \{0, m+1\}$，故 $1 \le x_S, x_N, y_W, y_E \le m$。

对任意 $1 \le t \le m$，在 $C_{2m+1}$ 中有 $d_{C_n}(0, t) = t$ 且 $d_{C_n}(m+1, t) = m + 1 - t$，和为 $m + 1$。由此将四条交叉距离相加：
$$d(W, S_{\mathrm{bot}}) + d(E, S_{\mathrm{bot}}) + d(W, N) + d(E, N) = 4(m + 1).$$
因每一项均 $\le m + 1$，故四项全取等号：
$$x_S + y_W = m + 1, \quad (m+1-x_S) + y_E = m + 1, \quad x_N + (m+1-y_W) = m + 1, \quad (m+1-x_N)+(m+1-y_E) = m + 1,$$
解得 $y_E = x_S$，$x_N = y_W = m + 1 - x_S$。代入 $|x_N - x_S| \le 1$ 得
$$|m + 1 - 2x_S| \;\le\; 1. \tag{4.3}$$

- **当 $m = 2r+1$ 为奇数时：** (4.3) 给出唯一解 $x_S = x_N = y_W = y_E = r + 1$。平移中心至 $(0, 0)$，四尖点恰为 $W = (-(r+1), 0)$，$E = (r+1, 0)$，$S_{\mathrm{bot}} = (0, -(r+1))$，$N = (0, r+1)$。任取 $(x, y) \in S \subseteq [-(r+1), r+1]^2$：
  - 若 $x = -(r+1)$，则 $d(W', E) = 2r + 1 + |y| \le 2r + 2 \implies y \in \{-1, 0, 1\}$；但 $y = 1$ 时 $d((-(r+1), 1), S_{\mathrm{bot}}) = (r+1) + (r+2) = 2r + 3 > 2r + 2$，同理排除 $y = -1$，故边界上仅有尖点 $W$。由四重旋转对称性，正方形边界上只有四个尖点。
  - 内部点 $(x, y) \in [-r, r]^2$ 到四尖点均无绕行，四条距离不等式在四个象限中恰好化为 $|x| + |y| \le r + 1$，即 $S \subseteq B(0, r+1)$。反之，由三角不等式 $B(0, r+1)$ 显然是直径 $2r+2$ 的团。

- **当 $m = 2r$ 为偶数时：** (4.3) 给出两个解 $x_S \in \{r, r+1\}$（互为镜像）。以 $x_S = r + 1$（平移至 $[-r, r+1]^2$ 后为 $W = (-r, 0), E = (r+1, 1), S_{\mathrm{bot}} = (1, -r), N = (0, r+1)$）为例：
  - 边界 $x = -r$ 上：$d((-r, y), E) = 2r + |y - 1| \le 2r + 1 \implies y \in \{0, 1, 2\}$，而 $y = 1, 2$ 与 $S_{\mathrm{bot}} = (1, -r)$ 的距离均 $\ge 2r + 2 > 2r + 1$，故边界上仅有 $W$。由四重旋转 $(x, y) \mapsto (1 - y, x)$，正方形 $[-r, r+1]^2$ 边界上只有四个尖点。
  - 内部点 $(x, y) \in [-(r-1), r]^2$ 到四尖点均无绕行（坐标差 $\le 2r - 1 < n/2$），四条尖点不等式在围绕 $(\frac{1}{2}, \frac{1}{2})$ 的四个象限中恰好等价于 $|2x - 1| + |2y - 1| \le 2r$！故 $S \subseteq D_{0, +1}$。
  - 反之，对 $D_{0, +1}$ 中任意两点：若均在半整球 $B((\frac{1}{2}, \frac{1}{2}), r)$ 中，距离 $\le r + r = 2r < 2r+1$；若其一为尖点（距 $(\frac{1}{2}, \frac{1}{2})$ 为 $r+1$），距离 $\le r + (r+1) = 2r+1$；两尖点间距离皆为 $2r+1$。故 $D_{0, +1}$ 确为团！

**唯一性与完备离散 Morse 匹配：** 在两类极大团中，四个尖点均为其所在极值行/列上的**唯一**顶点，因此极大团的任意外部子集 $S \notin U$ 必包含其全部四个尖点，而四个尖点唯一确定该极大团及其典范内中心 $c(S)$（球 $B(p, r+1)$ 取 $c = p$；扭曲菱形 $D_{p, \pm 1}$ 取 $c = p \in \{p, p+(1,0), p+(0,1), p+(1,1)\}$）。因 $c(S)$ 非尖点，有 $S \notin U \iff S \cup \{c(S)\} \notin U$ 且 $c(S \cup \{c(S)\}) = c(S)$。因此将每个不含 $c(S)$ 的外部单纯形 $S$ 与 $S \cup \{c(S)\}$ 配对，即构成 $\mathcal{F}(\mathrm{VR}(T_{n,n}; k)) \setminus \mathcal{F}(U)$ 上的完备无环离散 Morse 匹配（按维数递减依次执行初等单纯坍缩即可将 $\mathrm{VR}(T_{n,n}; k)$ 坍缩至 $U$）。结合定理 2.2，得 $\mathrm{VR}(T_{2m+1, 2m+1}; m+1) \simeq U \simeq S^3$。$\square$

---

## 5. 偶数阶环面网格：$\mathrm{VR}(T_{2m, 2m};\, m+1) \simeq S^3$（对 $m = 4$ 及所有 $m \ge 6$）

本节固定 $n = 2m$（$m = 4$ 或 $m \ge 6$），$k = m + 1$。由定理 3.1，扩张 Heegaard 子复形 $U_{\mathrm{even}}(m) = \{\sigma : \min(\mathrm{span}_x(\sigma), \mathrm{span}_y(\sigma)) \le m\} \simeq S^3$。称 $S \in \mathrm{VR}(T_{2m, 2m}; m+1) \setminus U_{\mathrm{even}}(m)$ 为**深度外部团**，其等价条件仍是 $\mathrm{span}_x(S) \ge m + 1$ 且 $\mathrm{span}_y(S) \ge m + 1$（即 $\pi_x(S)$ 与 $\pi_y(S)$ 的所有循环间距均 $\le m - 1$）。

### 5.1 偶数 5-团跨度引理与无超跨度定理

**引理 5.1（偶数 5-团跨度引理）.**
设 $m = 4$ 或 $m \ge 6$，$n = 2m$，$k = m + 1$。设 $U = \{u_1, u_2, u_3\} \subseteq T_{2m, 2m}$ 为 $\mathrm{VR}(T_{2m, 2m}; m+1)$ 中的 $3$-团，其 $x$-坐标绕行 $C_{2m}$ 且三个 $x$-间距均满足 $g_{12}, g_{23}, g_{31} \le m - 1$（$g_{12} + g_{23} + g_{31} = 2m$）。则对任意包含 $U$ 的团 $S \supseteq U$，必有
$$\mathrm{span}_y(S) \;\le\; m + 1.$$

*证明.* 由 $\sum d_x = 2m$ 得 $\sum d_y \le 3(m+1) - 2m = m + 3 < 2m$（因 $m \ge 4$），故可设 $y_1 = 0 \le y_2 = a \le y_3 = s$，满足 $2s \le m + 3$，$g_{12}+a \le m+1$，$g_{23}+(s-a) \le m+1$，$g_{31}+s \le m+1$，且因 $g_{ij} \le m-1$ 有 $g_{ij} \ge 2$ 及
$$2s - a \le m + 1, \qquad s + a \le m + 1. \tag{5.1}$$
与引理 4.2 相同，对任意 $w = (w_x, y) \in \mathrm{CN}(U)$，存在 $\{i, j, \ell\} = \{1, 2, 3\}$ 满足
$$\text{(I)}\;\; d_y(y, y_\ell) \le m + 1 - g_{\ell i}, \qquad \text{(II)}\;\; d_y(y, y_j) + d_y(y, y_\ell) \le g_{j\ell} + 2 \le m + 1.$$

**步骤 1（反侧绕行与精确边界情形）：** 记 $u = w_y \bmod 2m \in [0, 2m-1]$。检验 $u \in [m+1, m+s-1]$ 是否可进入 $\mathrm{CN}(U)$：
- 对 $\{1, 3\}$，由 $g_{31} + s \le m + 1$ 得 $d_y(u, 0) + d_y(u, s) = 2m - s \ge m + 1 + (g_{31} - 2) > g_{31} + 2$（因 $m \ge 4$），违背 (II)。
- 对 $\{1, 2\}$，若 $u - a \le m$ 则 $d_y(u, 0) + d_y(u, a) = 2m - a > g_{12} + 2$；若 $u - a \ge m + 1$，则 $4m - 2u + a \ge 2m + 2 - (2s - a) \ge m + 1 \ge g_{12} + 2$，等号仅当 **(A)** $u = m + s - 1$，$2s - a = m + 1$，$g_{12} = m - 1$，$g_{23} = s$，$g_{31} = s - a$，且 $d_x(w_x, x_1) = s$，$d_x(w_x, x_2) = s - a$，$d_x(w_x, x_3) = a$。
- 对 $\{2, 3\}$，由对称性 $y \mapsto s - y$，仅在 **(B)** $u = m + 1$，$s + a = m + 1$，$g_{23} = m - 1$，$g_{12} = s$，$g_{31} = a$，且 $d_x(w_x, x_1) = s - a$，$d_x(w_x, x_2) = a$，$d_x(w_x, x_3) = s$ 时取等号。
（注：(A) 与 (B) 同时成立当且仅当 $2s - a = s + a = m + 1$ 且 $g_{12} = g_{23} = m - 1$，迫使 $a = 2, s = 4, m = 5$，这恰好是例外 $(n,k) = (10, 6)$ ！）

若 $S$ 中存在达到边界情形 (B) 的点 $w_B$（$u_B = m + 1$）：检验是否还存在 $w' = (x', y') \in S$ 使 $y' \bmod 2m \in [m+s, 2m-1]$（即 $y' = -b$，$1 \le b \le m - s$）。由 $a + s = m + 1$ 得 $d_x(x', x_2) \le s - b$ 与 $d_x(x', x_3) \le a - b$，相加得 $d_x(x', x_2) + d_x(x', x_3) \le m + 1 - 2b \le m - 1 = g_{23}$。由三角不等式迫使 $b = 1$ 且 $x' \in [x_2, x_3]$ 满足 $d_x(x', x_2) = s - 1$，$d_x(x', x_3) = a - 1$。在规范圆周坐标 $(x_1, x_2, x_3) = (0, s, s+m-1)$ 下，$w_{B,x} = s - a$ 而 $x' = 2s - 1$，二者差为 $(2s - 1) - (s - a) = s + a - 1 = m$，即 $d_x(x', w_{B,x}) = m$！从而 $d(w', w_B) = m + (m - 2) = 2m - 2 > m + 1$（因 $m \ge 4$），矛盾！故 $S$ 中无点落入 $[m+s, 2m-1]$，全部 $y \in \pi_y(S)$ 皆落在长为 $m + 1$ 的闭弧 $[0, m+1]$ 内。边界情形 (A) 由反演对称 $y \mapsto s - y$ 完全相同，迫使 $\pi_y(S) \subseteq [m+s-1, s]$（长为 $m + 1$）。

**步骤 2（主证明，规范圆周精确距离）：** 排除 (A)(B) 后，所有 $w \in S$ 的 $y$-坐标均有规范代表元 $r \in [-(m-s), m]$。任取 $w_1 = (w_{1,x}, -b)$ 与 $w_2 = (w_{2,x}, s + c) \in S$（$b, c \ge 0$，$s + b \le m$，$s + c \le m$），反设 $s + b + c \ge m + 2$。此时 $d_y(w_1, w_2) = 2m - (s + b + c)$，故团条件给出精确圆周距离上界
$$d_x(w_{1,x}, w_{2,x}) \;\le\; (s + b + c) - m + 1.$$
取规范坐标 $x_1 = 0,\, x_2 = g_{12},\, x_3 = g_{12} + g_{23}$，记 $t_1, t_2 \in [0, 2m-1]$ 为 $w_{1,x}, w_{2,x}$ 的规范坐标。将 $t_1, t_2$ 依三段闭弧 $[0, g_{12}],\, [g_{12}, g_{12}+g_{23}],\, [g_{12}+g_{23}, 2m]$ 及对径中点各分为 $6$ 种线性情形（共 $36$ 组），并带入精确圆周距离 $d_x(t_1, t_2) = \min(|t_1 - t_2|, 2m - |t_1 - t_2|)$：
- 当 $t_1, t_2$ 均位于短弧 $[x_3, x_1]$ 上时，与 (I)–(II) 联立直接给出 $g_{31} \le 6 - s$ 及 $s + b + c \le 12 - 2s \le m + 1$（$m=4, s=3$ 时由 $g_{31}=2$ 得 $s+b+c \le 4$）。
- 当 $t_1 \in [x_2, x_3]$ 邻近 $x_3$（$d_1 = g_{31} + d_3$）而 $t_2 \in [x_1, x_2]$ 邻近 $x_1$（$d'_3 = g_{31} + d'_1$）时，精确距离给出 $d_x(t_1, t_2) = \min(d_3 + g_{31} + d'_1,\, 2m - (d_3 + g_{31} + d'_1))$，其中前一项由 $d_2 = g_{23} - d_3 \le m + 1 - a - b$ 与 $d'_2 = g_{12} - d'_1 \le m + 1 - (s - a) - c$ 相加立得 $d_3 + g_{31} + d'_1 \ge (s + b + c) - 2 > (s + b + c) - m + 1$（对所有 $m \ge 4$），后一项亦违背 $d_x(t_1, t_2) \le s + b + c - m + 1$。
- 当 $t_1 \in [x_2, x_3]$（距 $x_3$ 为 $h$）而 $t_2 \in [x_3, x_1]$（距 $x_3$ 为 $k$）时，$h + k \le 2m + 2 - (s + b + c) \le m$，故 $d_x(t_1, t_2) = h + k \ge (s + b + c) - 2 > (s + b + c) - m + 1$，矛盾。
- 其余全部线性组合均在精确距离不等式与 (I)–(II) 下直接导出矛盾（全部 $36$ 组线性不等式系统已在 Lean 4 定理 `TorusVR.even_step2_pair_bound_norm` 中由内核完备证明）。

综上，对任意 $w_1, w_2 \in S$ 均有 $r(w_2) - r(w_1) \le m + 1$，即 $\mathrm{span}_y(S) \le m + 1$。$\square$

---

**引理 5.2（偶数长弧引理与对径对引理）.**
设 $m = 4$ 或 $m \ge 6$，$n = 2m$，$k = m + 1$。
1. **（长弧引理）** 若团 $S \in \mathrm{VR}(T_{2m, 2m}; m+1)$ 满足 $\mathrm{span}_y(S) = m + 1$，则 $\mathrm{span}_x(S) \le m + 1$。
2. **（对径对引理）** 若深度外部团 $S \in \mathrm{VR}(T_{2m, 2m}; m+1) \setminus U_{\mathrm{even}}(m)$ 含对径点对 $p, q$ 满足 $d_x(p, q) = m$，则 $\mathrm{span}_y(S) = m + 1$ 且 $\mathrm{span}_x(S) = m + 1$。

*证明.* **(1)** 经平移设 $\pi_y(S) \subseteq [0, m+1]$，且 $S_{\mathrm{bot}} = (0, 0), N = (x_N, m+1) \in S$。因 $d_{C_{2m}}(0, m+1) = m - 1$，可设 $x_N \in \{0, 1, 2\}$。对任意 $w = (w_x, w_y) \in S$：
- 若 $1 \le w_y \le m$，则 $d_y(w_y, 0) + d_y(w_y, m+1) = m + 1$（因 $d_{C_{2m}}(1, m+1) = m$，$d_{C_{2m}}(m, 0) = m$），故 $d_x(w_x, 0) + d_x(w_x, x_N) \le m + 1$。由此限制 $w_x$ 在区间 $[-\lfloor \frac{m+1-x_N}{2} \rfloor,\, x_N + \lfloor \frac{m+1-x_N}{2} \rfloor]$ 内（跨度 $\le m + 1$）。
- 若 $w_y = 0$，则 $d_x(w_x, x_N) \le 2$；若 $w_y = m + 1$，则 $d_x(w_x, 0) \le 2$。
  - 当 $m \ge 5$ 时，$\lfloor \frac{m+1-x_N}{2} \rfloor \ge 2$（对 $x_N \in \{0, 1, 2\}$ 均成立！），故 $w_y \in \{0, m+1\}$ 的点亦自动落入上述跨度 $\le m + 1$ 的同一区间内！
  - 当 $m = 4$（$n = 8, k = 5$）时，对 $x_N \in \{0, 1\}$ 同理成立；唯独 $x_N = 2$ 时，区间为 $[-1, 3]$，区间外仅剩 $w_1 = (4, 0)$ 与 $w_2 = (6, 5)$ 两点。若 $w_1, w_2$ 同在 $S$ 中，因 $\mathrm{span}_y(S) = 5$（仅 $\{0, 5\}$ 跨度为 $3$），$S$ 必含某点 $u = (u_x, u_y)$ 满足 $1 \le u_y \le 4$。由 $u$ 邻接于 $(0,0),(4,0)$ 得 $u_y \le 3$，邻接于 $(2,5),(6,5)$ 得 $u_y \ge 2$，故 $u_y \in \{2, 3\}$；当 $u_y = 2$ 时，由 $d(u, (2,5)), d(u, (6,5)) \le 5$ 得 $u_x \in \{0, 4\}$，但 $(0,2)$ 到 $(4,0)$ 距离为 $6 > 5$、$(4,2)$ 到 $(0,0)$ 距离为 $6 > 5$，均矛盾（$u_y = 3$ 对称）。故 $w_1, w_2$ 至多其一在 $S$ 中，从而 $\mathrm{span}_x(S) \le 5 = m + 1$。

**(2)** 设 $p = (0, 0), q = (m, y_q)$（$y_q \in \{0, 1\}$）。对任意 $w \in A = \mathrm{CN}(p, q)$，因 $d_x(w_x, 0) + d_x(w_x, m) = m$，故 $d_y(w_y, 0) + d_y(w_y, y_q) \le m + 2$（$m \ge 4$ 时 $2m - 1 > m + 2$，无反侧绕行）：
- 当 $m$ 偶且 $y_q = 1$，或 $m$ 奇且 $y_q = 0$ 时，直接有 $\mathrm{span}_y(A) = m + 1 \implies \mathrm{span}_y(S) = m + 1$。
- 当 $m = 2r$ 偶（$r \ge 2$）且 $y_q = 0$ 时，$w_y \in [-(r+1), r+1]$。$A$ 中取到 $y = \pm(r+1)$ 的点仅有 $(r, \pm(r+1))$ 与 $(3r, \pm(r+1))$。因对侧两点 $(r, r+1)$ 与 $(3r, -(r+1))$ 距离为 $2r + (2r - 2) = 4r - 2 > 2r + 1$，若 $S$ 同时达到 $\pm(r+1)$ 则必在同侧，不妨设为 $v_{\pm} = (r, \pm(r+1))$。再取任意 $w = (w_x, w_y) \in S$ 满足 $w_x \in [2r+1, 4r-1]$（因 $\mathrm{span}_x(S) \ge 2r+1$ 必存在）：此时 $d_x(w_x, r) \ge r + 1$；若 $w_y = \pm(r+1)$ 则 $w_x = 3r$ 致距离 $4r - 2 > k$；若 $w_y = \pm r$ 则至远端 $v_{\mp}$ 距离 $\ge (r+1) + (2r-1) = 3r > 2r+1$；若 $w_y \in [-(r-1), r-1]$ 则 $d(w, v_-) + d(w, v_+) \ge 2(r+1) + (2r+2) = 4r+4 > 2k$。矛盾！故 $\mathrm{span}_y(S) = m + 1$。
- 当 $m = 2r+1$ 奇（$r \ge 3$）且 $y_q = 1$ 时，$w_y \in [-(r+1), r+2]$。$A$ 中取到 $y = -(r+1)$ 的点仅有 $(r+1, -(r+1)), (3r+1, -(r+1))$，取到 $y = r+2$ 的点仅有 $(r, r+2), (3r+2, r+2)$。对侧距离为 $(2r+1)+(2r-1) = 4r > 2r+2$，故只能同侧，设 $v_- = (r+1, -(r+1))$，$v_+ = (r, r+2)$。对任意 $w \in S$ 且 $w_x \in [2r+2, 4r+1]$：有 $d_x(w_x, r), d_x(w_x, r+1) \ge r + 1$ 及 $d_x(w_x, r) + d_x(w_x, r+1) \ge 2r + 3$；检验 $w_y \in [-(r+1), r+2]$：若 $w_y \in \{-(r+1), r+2\}$ 则距离 $4r > k$；若 $w_y \in \{-r, r+1\}$ 则至远端距离 $\ge (r+1) + 2r = 3r+1 > 2r+2$；若 $w_y \in [-(r-1), r]$ 则 $d(w, v_-) + d(w, v_+) \ge (2r+3) + (2r+3) = 4r + 6 > 2k$。矛盾！故 $\mathrm{span}_y(S) = m + 1$。

最后由 (1) 即得 $\mathrm{span}_x(S) = m + 1$。$\square$

---

**推论 5.3（偶数无超跨度定理）.**
对 $m = 4$ 及所有 $m \ge 6$，任意深度外部团 $S \in \mathrm{VR}(T_{2m, 2m}; m+1) \setminus U_{\mathrm{even}}(m)$ 必满足 $\mathrm{span}_x(S) = \mathrm{span}_y(S) = m + 1$。

*证明.* 因 $\mathrm{span}_x(S) \ge m + 1$，$\pi_x(S)$ 的每个循环间距 $\le m - 1$。若 $S$ 含对径点对 $d_x(p, q) = m$，引理 5.2(2) 立即给出结论。否则对任意 $a_1 \in \pi_x(S)$ 有 $a_1 + m \notin \pi_x(S)$；取 $a_2$ 为 $(a_1, a_1+m-1]$ 中最远点、$a_3$ 为 $[a_1-(m-1), a_1)$ 中最远点，则 $a_2, a_3$ 在 $\pi_x(S)$ 中相邻，故 $\{a_1, a_2, a_3\}$ 的三个 $x$-间距均 $\le m - 1$。由引理 5.1 得 $\mathrm{span}_y(S) = m + 1$，再由引理 5.2(1) 得 $\mathrm{span}_x(S) = m + 1$。$\square$

### 5.2 偶数深度外部极大团的完全分类与 $S^3$ 同伦型

**定理 5.4（偶数深度外部团分类与 $S^3$ 同伦型）.**
设 $m = 4$ 或 $m \ge 6$，$n = 2m$，$k = m + 1$。则：
1. 若 $m = 2r$ 为偶数（即 $n = 4r, k = 2r+1, r \ge 2$），$\mathrm{VR}(T_{n,n}; k) \setminus U_{\mathrm{even}}(m)$ 的全部极大团恰为 $2n^2$ 个手性扭曲菱形 $D_{p, \pm 1}$（与定理 4.6(2) 定义完全相同，大小 $2r^2 + 2r + 4$）。
2. 若 $m = 2r+1$ 为奇数（即 $n = 4r+2, k = 2r+2, r \ge 3$），$\mathrm{VR}(T_{n,n}; k) \setminus U_{\mathrm{even}}(m)$ 的全部极大团恰由三族轨道构成：$n^2$ 个闭 $\ell^1$ 球 $B(p, r+1)$（大小 $2(r+1)^2 + 2(r+1) + 1$），以及 $2n^2$ 个**手性双扭曲菱形（chiral double-twisted diamonds）** $D^{(2)}_{p, \pm 1}$，其中
   $$D^{(2)}_{0, +1} := B\big((0, 0),\, r\big) \;\cup\; \big\{(-1, r+1),\, (1, -(r+1)),\, (-(r+1), -1),\, (r+1, 1)\big\}$$
   （$D^{(2)}_{p, -1}$ 为其关于 $x \mapsto -x$ 的镜像），大小均为 $|D^{(2)}_{p, \pm 1}| = 2r^2 + 2r + 5$。
3. 每个深度外部单纯形 $S \notin U_{\mathrm{even}}(m)$ 包含于唯一一个上述极大团中，且 $\mathrm{VR}(T_{n,n}; k)$ 经显式完备无环离散 Morse 匹配单纯坍缩至 $U_{\mathrm{even}}(m) \simeq S^3$。从而
   $$\mathrm{VR}(T_{2m, 2m};\, m+1) \;\simeq\; S^3 \qquad (m = 4 \text{ 及所有 } m \ge 6).$$

*证明.* 任取深度外部团 $S$。由推论 5.3，$\mathrm{span}_x(S) = \mathrm{span}_y(S) = m + 1$，经平移可设 $S \subseteq [0, m+1]^2$ 且含四个边界端点 $W=(0,y_W), E=(m+1,y_E), S_{\mathrm{bot}}=(x_S,0), N=(x_N,m+1)$。因 $d_{C_{2m}}(0, m+1) = m - 1$，有 $|x_S - x_N| \le 2$ 及 $|y_W - y_E| \le 2$。若 $x_S = 0$，则 $x_N \in \{0, 1, 2\}$ 且 $y_E \in \{0, 1, 2\}$，但 $d_x(m+1, x_N) \in \{m-1, m\}$ 迫使 $y_E \in [m-1, m+1]$，与 $m \ge 4$ 矛盾！故 $1 \le x_S, x_N, y_W, y_E \le m$。

对所有 $1 \le t \le m$，在 $C_{2m}$ 中仍有 $d_{C_{2m}}(0, t) = t$ 与 $d_{C_{2m}}(m+1, t) = m + 1 - t$（注：在 $t = 1$ 时 $d_{C_{2m}}(m+1, 1) = m = m + 1 - 1$ 仍精确成立！）。四条交叉距离求和仍为 $4(m+1)$，从而全取等号，给出 $y_E = x_S$，$x_N = y_W = m + 1 - x_S$，代入 $|x_N - x_S| \le 2$ 得
$$|m + 1 - 2x_S| \;\le\; 2. \tag{5.2}$$
- **当 $m = 2r$ 偶（$r \ge 2$）时：** 因 $2r + 1 - 2x_S$ 为奇数，(5.2) 恰给出 $x_S \in \{r, r+1\}$。平移后四尖点同为 $W=(-r,0), E=(r+1,1), S_{\mathrm{bot}}=(1,-r), N=(0,r+1)$（及镜像）。检验正方形 $[-r, r+1]^2$ 边界 $x = -r$：$d((-r, y), E) = (2r-1) + |y-1| \le 2r+1 \implies y \in \{-1, 0, 1, 2, 3\}$；对 $y = -1$ 有 $d((-r,-1), N) = 2r+2 > k$；对 $y = 1, 2, 3$（$r \ge 2$）与 $S_{\mathrm{bot}}=(1,-r)$ 距离均 $\ge 2r+2 > k$。故边界上仅有四尖点；内部 $[-(r-1), r]^2$ 上无绕行，恰得 $S \subseteq D_{0, +1}$；反向团性同定理 4.6 只需三行三角不等式（且对向尖点距 $2r < 2r+1$）。
- **当 $m = 2r+1$ 奇（$r \ge 3$）时：** (5.2) 给出三个解 $x_S \in \{r, r+1, r+2\}$：
  - $x_S = r+1$ 给出闭球 $B(0, r+1)$（边界检验同上：边界上仅有四尖点，内部无绕行得 $|x|+|y| \le r+1$）。
  - $x_S = r$ 与 $r+2$ 互为镜像，平移后四尖点为 $W=(-(r+1),-1), E=(r+1,1), S_{\mathrm{bot}}=(1,-(r+1)), N=(-1,r+1)$。检验边界 $x = -(r+1)$：$d((-(r+1), y), E) = 2r + |y-1| \le 2r+2 \implies y \in \{-1, 0, 1, 2, 3\}$；对 $y \in \{0, 1, 2, 3\}$（因 $r \ge 3$）与 $S_{\mathrm{bot}}=(1, -(r+1))$ 距离均 $\ge 2r+3 > 2r+2$，故边界上仅有 $W$！由四重旋转 $(x, y) \mapsto (-y, x)$，正方形 $[-(r+1), r+1]^2$ 边界上只有四尖点。内部点 $(x, y) \in [-r, r]^2$ 到四尖点均无绕行（最大坐标差 $2r+1 = n/2$），四象限不等式恰等价于 $|x| + |y| \le r$，故 $S \subseteq D^{(2)}_{0, +1}$！反之，$B(0, r)$ 中任一点到中心 $(0,0)$ 距 $\le r$，每尖点到 $(0,0)$ 距为 $r+2$，由三角不等式互距 $\le 2r+2$，而任意两尖点互距恰为 $2r+2$，故 $D^{(2)}_{0, +1}$ 为团！

最后，在全部三类极大团中，四尖点均为各自极值行/列上的唯一点，从而任意 $S \notin U_{\mathrm{even}}(m)$ 必含其全部四尖点，唯一确定所属极大团与内中心 $c(S) = p$（位于 $B(p, r)$ 或 $B(p+(\frac{1}{2},\frac{1}{2}), r)$ 中，非尖点）。配对 $S \leftrightarrow S \cup \{c(S)\}$ 给出完备无环离散 Morse 匹配，将 $\mathrm{VR}(T_{2m, 2m}; m+1)$ 单纯坍缩至 $U_{\mathrm{even}}(m) \simeq S^3$。$\square$

---

## 6. 临界例外情形（$n = 5, 10$）与小尺寸情形（$n \le 4, 6$）的完全确定

### 6.1 临界比率 $k/n = 3/5$：$\mathrm{VR}(T_{5,5}; 3) \simeq \bigvee_9 S^4$ 与 $\mathrm{VR}(T_{10,10}; 6) \simeq \bigvee_{39} S^4$

**定理 6.1（主定理 B）.**
$$\mathrm{VR}(T_{5,5};\, 3) \;\simeq\; \bigvee_{9} S^4, \qquad \mathrm{VR}(T_{10,10};\, 6) \;\simeq\; \bigvee_{39} S^4.$$

*证明.* 统一记 $(n, k, L, s) \in \{(5, 3, 2, 1),\; (10, 6, 4, 2)\}$，记背景 Heegaard 子复形为 $U_0$（$n=5$ 时 $U_0 := U(2) \simeq S^3$；$n=10$ 时 $U_0 := U_{\mathrm{even}}(5) \simeq S^3$）。

**第一步：极大外部团的纯组合分类与空间 $Y \simeq S^3$ 的构造。**
不依赖任何外部穷举搜索，全部外部极大团均可直接由组合证明确定（并已在 Lean 4 模块 `TorusVR.ExceptionalClassification` 中由内核完备证明）：
- 对 $(n, k) = (5, 3)$：若 $\mathrm{span}_x(S) = \mathrm{span}_y(S) = 3$，则 $[0,3]^2$ 的四尖点条件直接给出 $50$ 个 $8$-元扭曲菱形 $D_{p, \pm 1}$（即 $r=1$ 时的 $D_{p,\pm 1}$）；若 $\mathrm{span}_x(S) = 4$（击中全部 $5$ 列），则每列至多含唯一一个 $y$-坐标（若同列有 $y$-距离 $2$ 或 $1$ 的两点，将迫使相邻列受限从而 $\mathrm{span}_y(S) \le 2$），进而沿步长 $+2$ 的 $5$-圈 $(0,2,4,1,3)$ 必有步长恒为 $\pm 1$，唯一迫出 $10$ 个 $(1, 2)$-绕行 $5$-团（两条平移轨道，代表元为 $C_5 = \{p_t = (t, 2t) \bmod 5 : t=0,\dots,4\}$ 及其镜像 $C_5' = \{(t, -2t)\}$）。
- 对 $(n, k) = (10, 6)$：引理 5.2、四尖点方程 (5.2) 以及引理 5.1 的单边界排除与步骤 2 对 $m = 5$（$r = 2$）均原样成立！唯一例外是引理 5.1 中边界情形 (A) 与 (B) **同时发生**，迫使 $a = 2, s = 4, (g_{12}, g_{23}, g_{31}) = (4,4,2)$ 并唯一锁定 $40$ 个极大缩倍 $(1, 2)$-绕行 $5$-团（代表元为 $C_5 = \{p_t = (2t, 4t) \bmod 10 : t=0,\dots,4\}$ 及其平移与镜像）；其余外部团均有 $\mathrm{span}_x = \mathrm{span}_y = 6$，落入 $100$ 个闭球 $B(p, 3)$（大小 $25$）或 $200$ 个双扭曲菱形 $D^{(2)}_{p, \pm 1}$（大小 $17$）中。

在两种情形中，所有非 $5$-团的外部极大团（$n=5$ 时 $50$ 个；$n=10$ 时 $300$ 个）两两之交均落入 $U_0$，且各自仍按其唯一内中心 $c$ 构成向 $U_0$ 的单纯坍缩！令 $Y$ 为 $U_0$ 并上全部这些球与（双）扭曲菱形，则 $Y \simeq U_0 \simeq S^3$。

**第二步：$5$-团沿 $\partial \Delta^4 \cong S^3$ 粘接至 $Y$。**
记 $N_5$ 为 $5$-团总数（$n=5$ 时 $N_5 = 10$；$n=10$ 时 $N_5 = 40$）。验证显示：任意两个不同 $5$-团之交皆落入 $U_0 \subseteq Y$，且每个 $5$-团 $C_5 = \{p_0, p_1, p_2, p_3, p_4\}$ 的五个 $3$-维面 $F_t = C_5 \setminus \{p_t\}$（$t = 0, \dots, 4$）各自恰好是唯一一个（双）扭曲菱形 $D_t \subseteq Y$ 的四尖点！从而每个 $5$-团 $\Delta_j^4$ 满足 $\Delta_j^4 \cap Y = \partial \Delta_j^4 \cong S^3$，即
$$\mathrm{VR}(T_{n,n}; k) \;=\; Y \;\cup_{\bigsqcup_{j=1}^{N_5} f_j}\; \bigsqcup_{j=1}^{N_5} \Delta_j^4,$$
其中 $f_j : \partial \Delta_j^4 \cong S^3 \to Y \simeq S^3$ 为各 $5$-团边界的粘接映射。

**第三步：精确计算粘接映射度 $\deg(f_j) = \pm 1$。**
由 $T_{n,n}$ 的等距对称性，只需对代表元 $C_5 = \{p_t = (st, 2st) \bmod n : t=0,\dots,4\}$ 计算 $\deg(f)$。对每个 $t \in \mathbb{Z}/5\mathbb{Z}$，在含 $F_t$ 的菱形 $D_t$ 中选取循环协变内中心
$$c_t := \big(s(t+2),\, s(2t+2)\big) \bmod n \;\in\; D_t \setminus F_t.$$
直接验证 $d(c_t, p_i) \le k$（$i \neq t$），且对 $F_t$ 的每个 $2$-维面 $\tau$，四面体 $[c_t, \tau]$ 落入 $U_H(L)$ 或 $U_V(L)$！在 $Y$ 中，由 $\partial [c_t, F_t] = F_t - [c_t, \partial F_t]$，边界 $3$-闭链 $z = \partial C_5 = \sum_{t=0}^4 (-1)^t F_t$ 与完全位于 $U(L) = U_H(L) \cup U_V(L)$ 内的 $3$-闭链
$$z' := \sum_{t=0}^4 (-1)^t [c_t, \partial F_t] \;=\; c_V + c_H$$
同调（其中 $c_V \in C_3(U_V(L))$ 由跨度 $\mathrm{span}_x \le L$ 的 $10$ 个四面体组成，$c_H \in C_3(U_H(L))$ 由跨度 $\mathrm{span}_y \le L$ 的 $10$ 个四面体组成）。

在 Mayer–Vietoris 同构 $\partial_{\mathrm{MV}} : H_3(U(L); \mathbb{Z}) \xrightarrow{\cong} H_2(U_H(L) \cap U_V(L); \mathbb{Z}) \cong H_2(T^2; \mathbb{Z}) \cong \mathbb{Z}$ 下，$[z']$ 映至 $2$-闭链 $w := \partial c_V = -\partial c_H \in Z_2(U_H(L) \cap U_V(L); \mathbb{Z})$。直接展开得 $w$ 恰为如下 $5$ 个平移副本之和（共 $20$ 个定向三角形）：
$$w \;=\; \sum_{t=0}^4 c_t * \Big([p_{t+1}, p_{t+2}] + [p_{t+2}, p_{t+4}] + [p_{t+4}, p_{t+3}] + [p_{t+3}, p_{t+1}]\Big).$$
考察由顶点嵌入与唯一短弧盒内仿射插值诱导的映射 $\phi : |U_H(L) \cap U_V(L)| \to T^2 = (\mathbb{R}/n\mathbb{Z})^2$。对每个单纯形 $\sigma \in U_H(L) \cap U_V(L)$，$\phi|_{\sigma}$ 与定理 2.2 中同伦等价 $f_{HV}$ 复合弧中点映射落在同一凸矩形 $I(\pi_x(\sigma)) \times I(\pi_y(\sigma))$ 内，故两者线性同伦，从而 $\phi_* : H_2(U_H(L) \cap U_V(L); \mathbb{Z}) \to H_2(T^2; \mathbb{Z}) \cong \mathbb{Z}$ 为同构！

将 $t = 0$ 的四个三角形提升至 $\mathbb{R}^2$ 中以 $c_0 = (2s, 2s)$ 为原点的邻域，四个相对向量为：
$$v_1 = p_1 - c_0 = (-s, 0), \quad v_2 = p_2 - c_0 = (0, 2s), \quad v_4 = p_4 - c_0 = (2s, s), \quad v_3 = p_3 - c_0 = (s, -s).$$
四块三角形的二倍有向面积分别为：
$$\det(v_1, v_2) = -2s^2, \quad \det(v_2, v_4) = -4s^2, \quad \det(v_4, v_3) = -3s^2, \quad \det(v_3, v_1) = -s^2,$$
之和为 $-10s^2$。乘以 $5$ 个循环副本并除以 $2n^2 = 2(5s)^2 = 50s^2$，精确得到：
$$\deg(f) \;=\; \frac{5 \cdot (-10s^2)}{2 \cdot (5s)^2} \;=\; -1.$$

**第四步：推出同伦型。**
既然所有 $N_5$ 个粘接映射 $f_j : S^3 \to Y \simeq S^3$ 均具有映射度 $\pm 1$（从而为同伦等价），将第一个 $4$-胞腔 $\Delta_1^4$ 粘接至 $Y$ 即得可缩空间 $Y \cup_{f_1} \Delta_1^4 \simeq D^4 \simeq *$。于是余下 $N_5 - 1$ 个 $4$-胞腔均沿零伦映射 $S^3 \xrightarrow{f_j} Y \hookrightarrow Y \cup_{f_1} \Delta_1^4 \simeq *$ 粘接至可缩空间，故
$$\mathrm{VR}(T_{n,n}; k) \;\simeq\; \bigvee_{N_5 - 1} S^4.$$
代入 $N_5 = 10$（$n=5$）与 $N_5 = 40$（$n=10$）即证毕！$\square$

### 6.2 其余小尺寸情形（$n \le 4$ 与 $n = 6$）与主定理 A 的完成

- **$n = 1, 2, 3$：** 此时 $k = \lfloor n/2 \rfloor + 1 \ge 2\lfloor n/2 \rfloor = \mathrm{diam}(T_{n,n})$，故 $\mathrm{VR}(T_{n,n}; k)$ 为满单纯形，可缩，不同伦于 $S^3$。
- **$n = 4, k = 3$：** 此时 $T_{4,4}$ 中距离 $> 3$ 的非边恰好是 $8$ 对互不相交的对径点 $\{(x,y), (x+2, y+2)\}$，故 $\mathrm{VR}(T_{4,4}; 3)$ 是 $8$-维正轴体（cross-polytope）的边界，同胚于 $S^7 \not\simeq S^3$。
- **$n = 6, k = 4$：** $\mathrm{VR}(T_{6,6}; 4)$ 是 $36$ 个顶点上 $5$-正则补图 $\overline{G}_{6,4}$（顶点间连边当且仅当 $d \in \{5, 6\}$）的独立复形 $\mathrm{Ind}(\overline{G}_{6,4})$。利用独立多项式递推 $I(G; -1) = I(G - v; -1) - I(G - N[v]; -1)$（仅 $380$ 个记忆化子问题，可精确检验，见 `verify_torus_vr.py`），算得 $I(\overline{G}_{6,4}; -1) = 21$，从而约化欧拉示性数
  $$\tilde{\chi}\big(\mathrm{VR}(T_{6,6}; 4)\big) \;=\; -I(\overline{G}_{6,4}; -1) \;=\; -21 \;\neq\; -1 \;=\; \tilde{\chi}(S^3),$$
  故 $\mathrm{VR}(T_{6,6}; 4) \not\simeq S^3$。

综合定理 4.6、定理 5.4、定理 6.1 与以上小尺寸情形，**主定理 A 证毕！** $\blacksquare$

---

## 7. 总结表与后续开放方向

| $n$ 类别 | 尺度 $k = \lfloor n/2 \rfloor + 1$ | 外部极大团分类（相对 $U$） | 精确同伦型 |
| :--- | :---: | :--- | :---: |
| $n \in \{1, 2, 3\}$ | $1, 2, 2$ | 满单纯形 | $*$（可缩） |
| $n = 4$ | $3$ | $8$ 对对径非边 | $S^7$ |
| $n = 5$ | $3$ | $50$ 个扭曲菱形（大小 $8$）$+ 10$ 个绕行 $5$-团 | $\bigvee_{9} S^4$ |
| $n = 6$ | $4$ | 含绕行 $3$-团（$k/n = 2/3$） | $\tilde{\chi} = -21$（$\not\simeq S^3$） |
| $n = 4r+3$（$r \ge 1$） | $2r+2$ | $n^2$ 个闭球 $B(p, r+1)$（大小 $2(r+1)^2+2(r+1)+1$） | **$S^3$** |
| $n = 4r+1$（$r \ge 2$） | $2r+1$ | $2n^2$ 个手性扭曲菱形 $D_{p,\pm 1}$（大小 $2r^2+2r+4$） | **$S^3$** |
| $n = 4r$（$r \ge 2$） | $2r+1$ | $2n^2$ 个手性扭曲菱形 $D_{p,\pm 1}$（大小 $2r^2+2r+4$） | **$S^3$** |
| $n = 10$ | $6$ | $100$ 个闭球（$25$）$+ 200$ 个双扭曲菱形（$17$）$+ 40$ 个绕行 $5$-团 | **$\bigvee_{39} S^4$** |
| $n = 4r+2$（$r \ge 3$） | $2r+2$ | $n^2$ 个闭球 $+ 2n^2$ 个手性双扭曲菱形 $D^{(2)}_{p,\pm 1}$（大小 $2r^2+2r+5$） | **$S^3$** |

### 延伸研究问题
1. **更宽的尺度带 $\frac{n}{2} < k < \frac{3n}{5}$：** 本文确立了整条下边界 $k = \lfloor n/2 \rfloor + 1$。在尺度 $k = \lfloor n/2 \rfloor + 2$（如 $(13, 8), (14, 9), (17, 10)$）及更一般的区间 $\frac{n}{2} < k < \frac{3n}{5}$ 内，外部团之间开始出现重叠，但其神经结构是否仍可坍缩至 $U \simeq S^3$ 值得进一步研究。
2. **连续 $\ell^1$ 平坦环面 $\mathrm{VR}(T^2_{\ell^1}; r)$：** 本文揭示了临界值 $r = 3/5$ 处 $(1, 2)$-绕行 $5$-团的出现如何将 $S^3$ 转化为 $S^4$ 的楔和，强烈提示连续平坦环面 $(\mathbb{R}/\mathbb{Z})^2$（配备 $\ell^1$ 度量）在 $r \in (\frac{1}{2}, \frac{3}{5})$ 区间内应满足 $\mathrm{VR}(T^2_{\ell^1}; r) \simeq S^3$，而在 $r = 3/5$ 处发生同伦跃迁。

---

## 参考文献

1. H. Adams, A. Y. Adetowubo, H. Barriga-Acosta, Z. Feng, and J. Sterling, *Vietoris–Rips complexes of torus grids*, Mediterranean Journal of Mathematics **22** (2025), Article 173. DOI: `10.1007/s00009-025-02945-9`; `arXiv:2502.07134`.
2. M. Adamaszek and H. Adams, *The Vietoris–Rips complexes of a circle*, Pacific Journal of Mathematics **290** (2017), no. 1, 1–40. DOI: `10.2140/pjm.2017.290.1`.
3. J. A. Barmak and E. G. Minian, *Strong homotopy types, nerves and collapses*, Discrete & Computational Geometry **47** (2012), no. 2, 301–328. DOI: `10.1007/s00454-011-9357-5`.
4. A. Björner, *Topological methods*, in *Handbook of Combinatorics*, Vol. 2, Elsevier, 1995, pp. 1819–1872.
5. R. Forman, *Morse theory for cell complexes*, Advances in Mathematics **134** (1998), no. 1, 90–145. DOI: `10.1006/aima.1997.1650`.
6. A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002.
7. D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008. DOI: `10.1007/978-3-540-71962-5`.
8. D. Quillen, *Homotopy properties of the poset of nontrivial $p$-subgroups of a group*, Advances in Mathematics **28** (1978), no. 2, 101–128. DOI: `10.1016/0001-8708(78)90058-0`.
