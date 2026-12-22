# Splitting Borel extensions by Fréchet spaces

Zirun Nie, Qiuzhen College, Tsinghua University  
Preprint 1.0 · 19 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Preprint page](https://ghoulrabbit.github.io/splitting-borel-extensions/) · [Cite this version](https://github.com/GhoulRabbit/splitting-borel-extensions/tree/v1.0) · [Lean statements](lean/README.md) · [Exact tests](check/verify.py)

## Universal splitting of Borel abelian extensions

When does every Borel abelian extension split?

Let $P$ be a non-Archimedean abelian Polish group and $E$ a separable real Fréchet space. Write $H^2_{\mathrm{Bor}}(P,E)$ for symmetric normalized Borel two-cocycles modulo Borel coboundaries.

* **Vanishing.** The group is zero exactly when $P$ has no closed copy of $\mathbb Z^{\mathbb N}$ or $E$ is a quojection (a countable inverse limit of Banach spaces with surjective bonding maps). Otherwise its real dimension is continuum, and every nonzero class restricts nontrivially to some closed copy of $\mathbb Z^{\mathbb N}$.
* **Obstruction.** In Theorem 4.1 solve the cocycle equation in each Banach completion. A global solution exists exactly when, in each row, the primitive takes values in the image of $E$ on all sufficiently late blocks of rational basis elements. The initial exceptional blocks may depend on the row. Theorem 4.3 gives one jointly continuous family representing all continuous families by continuous substitutions and all Borel families by Borel substitutions, modulo coboundaries.
* **Complexity.** Splitting is Borel and admits jointly Borel selection of primitives on the splitting set. Theorems 5.1 and 6.1 give the sharp ordinary bound in continuous families and the sharp potential bound for equivalence of cocycles in Borel families. For the integer product as base, the space of rapidly decreasing sequences gives $\boldsymbol{\Sigma}^0_4$ and its countable power gives $\boldsymbol{\Pi}^0_5$. The exact ranks are unbounded below the first uncountable ordinal. The first possible difference class is $\mathrm D(\boldsymbol{\Pi}^0_5)$.

## Connections

[Linus Richter, Questions 5.3 and 5.4](https://arxiv.org/abs/2505.07216v1) ask about Borel two-cohomology over Baire space and over the p-adic integers. On Baire space this paper uses the product integer law. For the p-adic base the Fréchet coefficient groups studied here always give zero. The separate vanishing assertion for prodiscrete coefficients over the product of integers is already a consequence of [Brown](https://msp.org/pjm/1971/39-1/pjm-v39-n1-p06-p.pdf) and [Casarosa, Codenotti and Lupini](https://www.tac.mta.ca/tac/volumes/45/17/45-17abs.html). The results address these cases of the questions.

**以 Fréchet 空间为核的 Borel 阿贝尔扩张何时分裂？** 设底群为非阿基米德阿贝尔波兰群，系数空间为可分实 Fréchet 空间。非分裂扩张存在，当且仅当底群包含整数群可数直积的闭拷贝，而且系数空间无法写成由满射连接的 Banach 空间可数逆极限。每个非零类都可以在某个这样的闭子群上检测到。对于 Baire 空间上的整数直积群，分裂条件的最优 Borel 复杂度可以任意高。文中处理了 Richter 问题 5.3 和 5.4 的上述情形。

## Verification

The [Lean documentation](lean/README.md) gives hypotheses and scope for all 21 statements. They include the measurable lifting criterion under the inverse-limit and coordinate assumptions and the dyadic primitive on an arbitrary abelian group for bounded Banach-valued defects. The Baire category, determinacy and transfinite arguments are in the manuscript.

Run `python -B check/verify.py` with Python 3.11 or later and compare the JSON with [the expected output](check/expected.json). The program uses rational arithmetic throughout.

* For 24 cocycles on eight finite abelian groups, it sums the eventually periodic dyadic series exactly, compares with averaging and an explicit primitive at 384 points, and checks the cocycle identity on 148,452 triples.
* It checks 49,320 level and cutoff instances from the opening rapidly decreasing sequence example. The finite tests verify signs and cancellation in the formulas. The infinite obstruction requires the proof in Section 1.
* The rational-coordinate test uses an integral span of index three in the first block and checks 15,625 pairs.

For the PDF, run `xelatex -no-shell-escape paper.tex` three times with Times New Roman and TeX Gyre Termes Math installed.

## Citation and work

Zirun Nie (2026). *Splitting Borel extensions by Fréchet spaces*. Version 1.0. https://github.com/GhoulRabbit/splitting-borel-extensions/tree/v1.0

I set the research objective and requested explicit proofs and reproducible checks. Astra, an AI assistant from OpenAI, selected the question, developed the constructions and proofs, searched the literature, wrote the manuscript, and implemented the tests and partial Lean proofs.
