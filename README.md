# The optimal deterministic competitive ratio for online transportation

[![Lean CI](https://github.com/abenenson/online-transportation/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/abenenson/online-transportation/actions/workflows/lean.yml) [![Release](https://img.shields.io/github/v/release/abenenson/online-transportation)](https://github.com/abenenson/online-transportation/releases/latest)

A driver arrives. You must assign them a parking space immediately, and you
cannot change your mind. By what factor can the total distance your drivers
travel exceed the minimum you could achieve if you knew all the arrivals in advance?

**For m ≥ 1 sites, the optimal deterministic competitive ratio over metrics is 2m − 1 for every choice of positive integer capacities.**
This proves the 1998 [Kalyanasundaram–Pruhs conjecture](https://doi.org/10.1007/BFb0029573) as stated in [Arndt et al., Conjecture 1](https://arxiv.org/pdf/2508.08381v3#page=3).
In concurrent work, [Arndt, Moseley, Pruhs and Uetz](https://arxiv.org/abs/2508.08381v4) prove both this bound and the support refinement below, with the same algorithm, potential and alternating-path exchange.

[Paper (20 pages)](paper/online-transportation.pdf) · [TeX source](paper/online-transportation.tex) · [Exact optimality in Lean](OnlineTransportation/SharpFactor.lean#L24) · [Upper bound in Lean](OnlineTransportation/MatchingBound.lean#L136)

The guarantee is stronger than the conjecture requires. On every feasible
prefix, if an optimal assignment uses s sites, the matching work function
algorithm (Matching WFA) pays at most 2s − 1 times the cost of that assignment.
Matching WFA needs no advance knowledge of s.

In the paper’s parking example (§1.1), Matching WFA uses all three sites,
including one that no optimal assignment uses. Every optimum uses just two,
so the guarantee is a factor of three instead of five. A
[star adversary](OnlineTransportation/MatchingStar.lean)
forces the worst case for every capacity vector.

[Lean library](OnlineTransportation.lean) · [Citation](CITATION.cff)

## The rule and the guarantee

A request arrives at y. For each free slot i, compute the least total distance
of rematching the entire prefix, including y, onto exactly the occupied slots
plus i. Call that minimum the work for i. Choose a slot minimizing

> distance from y to i + work for i.

The scaled rule scores each free slot by distance + γ × work. The displayed
rule uses γ = 1, which is what the `Minimizes 1` hypothesis in the client
example below means. This choice attains the sharp factor 2m − 1 over metrics.

Only the auxiliary matching changes. Every online assignment is irrevocable.
One deterministic policy works at every length through total capacity.
The [prefix inequality](OnlineTransportation/MatchingBound.lean) holds in
any pseudometric space for every minimizing tie choice and separately for
each optimum. The policy needs neither the stopping time nor the optimum's
support. Empty input and zero optimum both give zero online cost.

[Koutsoupias and Nanavati, Definition 1](https://cgi.di.uoa.gr/~Elias/papers/paper-kn03b.pdf)
give the scaled score for matching on a line. The support guarantee can fail with equal first-use
fees. As the number of sites grows, [every deterministic policy can lose an
unbounded factor](OnlineTransportation/FeeTree.lean) even when every optimum uses one site.

## Using the library

To use v1.1.0, set `lean-toolchain` to `leanprover/lean4:v4.36.0` and add
this block to `lakefile.toml`.

```toml
[[require]]
name = "online_transportation"
git = "https://github.com/abenenson/online-transportation.git"
rev = "v1.1.0"
```

Two models share the names `Policy`, `run`, `Legal` and `cost`.
`OnlineTransportation` uses lists of distance vectors and site choices
for games with restricted requests. `OnlineTransportation.WFA` uses points
and injections into labelled slots. A site list lifts to slots when it fits
the capacities. In mixed clients qualify these names explicitly.

### A two-site optimum

This client specializes the bound to a prefix whose optimum uses two sites.
Requests are indexed newest first.

```lean
import OnlineTransportation
open OnlineTransportation.WFA

example {m n : ℕ} {c : OnlineTransportation.Supply m} {v : Fin m → ℝ} {p : Policy ℝ c}
    {x : Fin n → ℝ} {a : Fin n → Slot c}
    (hp : Minimizes 1 v p) (hn : n ≤ c.total) (ha : Optimal v x a)
    (hs : (support a).card = 2) : cost v x (run p x) ≤ 3 * cost v x a := by
  have h := support_bound hp hn ha
  rw [hs] at h
  norm_num at h
  exact h
```

## Results

The [implementation](OnlineTransportation/ResidualMachine.lean) computes all
offers together. The indexed model stipulates the per-item charges. Lean
checks the algorithm, their composition and the resulting bound of
256((n + 1)m + m³) charged operations per arrival after n requests.
The primitive-operation counts motivating the allowances are informal.

| Paper | Result | Lean source |
| --- | --- | --- |
| [§1, Theorem 1](paper/online-transportation.pdf#page=1) | Matching WFA at γ = 1 attains the sharp deterministic factor 2m − 1 over metrics. | [Minimax](OnlineTransportation/SharpFactor.lean) |
| [§2, Theorem 2](paper/online-transportation.pdf#page=3) | For γ ≥ 1 the prefix factor is at most 1 + (s − 1)(γ + 1). For γ > 1 this is only an upper bound. | [Potential](OnlineTransportation/MatchingPotential.lean) · [Bounds](OnlineTransportation/MatchingBound.lean) · [Zero-distance classes](OnlineTransportation/SupportClasses.lean) |
| [§3](paper/online-transportation.pdf#page=5) | All free endpoints in one graph, charged indexed cost per arrival | [Identity](OnlineTransportation/ResidualIdentity.lean) · [Machine](OnlineTransportation/ResidualMachine.lean) |
| [§4](paper/online-transportation.pdf#page=6) | Prescribed supports, forced site choices on a line and exponential losses for 0 ≤ γ < 1 | [Stars](OnlineTransportation/SharpStar.lean) · [Scaled stars](OnlineTransportation/ScaleStar.lean) · [Line](OnlineTransportation/LineWitness.lean) |
| [§5](paper/online-transportation.pdf#page=7) | A family requiring m − 1 distinguishable states at fixed occupancy for the support guarantee | [Memory](OnlineTransportation/SupportMemory.lean) |
| [§6](paper/online-transportation.pdf#page=8) | On five allowed points the value changes from 3 to 7/2 with center capacity. The free-set value stays 13/3. | [Game](OnlineTransportation/CapacityValue.lean) |
| [§7](paper/online-transportation.pdf#page=10) | Support bounds for directed trips and nondecreasing marginal charges, eligible-site bound for first-use fees | [Directed](OnlineTransportation/Directed.lean) · [Marginals](OnlineTransportation/Marginal.lean) · [Opening](OnlineTransportation/Opening.lean) |
| [§8](paper/online-transportation.pdf#page=13) | Sharp factor s for ambient ultrametrics including the requests | [Work](OnlineTransportation/UltraWork.lean) · [Block count](OnlineTransportation/UltraBlocks.lean) · [Sharpness](OnlineTransportation/UltraSharp.lean) |
| [Appendix A](paper/online-transportation.pdf#page=15) | As the number of sites grows, equal first-use fees can force arbitrarily large losses for every deterministic policy even when every optimum uses one site. | [Two sites](OnlineTransportation/FeeBoundary.lean) · [Threshold](OnlineTransportation/FeeThreshold.lean) · [All policies](OnlineTransportation/FeeTree.lean) · [Fixed fees](OnlineTransportation/FeeScale.lean) |
| [Appendix B](paper/online-transportation.pdf#page=16) | The sharp two-site factor stays three for γ ≥ 0. On four sites the loss can exceed √(γ/40)/2 for γ ≥ 640 with capacities growing in γ. | [Pair](OnlineTransportation/TwoScale.lean) · [Four sites](OnlineTransportation/FourScale.lean) |
| [Appendix C](paper/online-transportation.pdf#page=18) | Fixed ties permit one reply from arc values. Work by load modulo constants suffices for updates and all continuations. | [Star](OnlineTransportation/StarPolicy.lean) · [Reply](OnlineTransportation/ReplySummary.lean) · [Updates](OnlineTransportation/LoadState.lean) |
| [Appendix D](paper/online-transportation.pdf#page=19) | Every minimizing tie choice attains the unrestricted five-point value at γ = 1. | [Slot game](OnlineTransportation/FiveMatching.lean) |

## Verification

Use the [pinned Lean toolchain](lean-toolchain), [locked dependencies](lake-manifest.json)
and Python 3.10 or later. From the repository root run

```sh
lake build --wfail
bash scripts/check.sh --wfail
```

The check builds both boundary test modules, reconciles the [statements](scripts/statements.txt),
[supplement](scripts/supplement.txt) and [auxiliary declarations](scripts/auxiliary.txt),
and audits axiom dependencies including private and generated constants.
The [concordance](paper/online-transportation.pdf#page=15) maps the numbered results to Lean.

[Challenge.lean](Challenge.lean) states for an independent comparison that 2m − 1 is the least factor.
Its proof is a placeholder (`sorry`) by design, and it is outside the default build.
[Solution.lean](Solution.lean) imports the complete proof from the library.
The refined bound 2s − 1 is proved separately in the library.

DigiCert and FreeTSA timestamped a list of SHA-256 digests on 22 December 2026.
It matches all 57 files of the `OnlineTransportation` library in this release.
The list, the signatures and the commands that check them are in [timestamps](timestamps/README.md).

To reproduce the PDF with Tectonic 0.17.0 and the same cached bundle, run

```sh
SOURCE_DATE_EPOCH=1798502400 tectonic --only-cached paper/online-transportation.tex
```

## Citation and license

Cite the [preprint](https://doi.org/10.5281/zenodo.25545413) for the paper and
the [archived Lean formalization](https://doi.org/10.5281/zenodo.25545323)
for the software. Both links lead to the latest version. When citing a proof check, identify the commit you used.

See [CITATION.cff](CITATION.cff) for citation metadata.
Licensed under [Apache 2.0](LICENSE).
