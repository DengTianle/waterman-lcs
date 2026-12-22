# Waterman verification notes

The full project built with Lean 4.37.0 and Mathlib v4.37.0, including the measure-theoretic formulation. The lower bound and the cut estimate were checked for axiom dependencies. Both use only `propext`, `Classical.choice` and `Quot.sound`. The additional package-wide replay and combined axiom report were interrupted because of memory pressure.

## Results

- [Lower.lean](Formalization/Lower.lean) proves `Waterman.cut_estimate` and `Waterman.waterman_lower` without additional hypotheses.
- [Upper.lean](Formalization/Upper.lean) proves the upper bound at every length.
- [Waterman.lean](Formalization/Waterman.lean) proves `Waterman.waterman`, the two-sided theorem for large n.
- [Probability.lean](Formalization/Probability.lean) proves `Waterman.waterman_mathlib` on the canonical product space and `Waterman.waterman_independent` on an arbitrary probability space.

## Existing local build

When memory pressure has subsided, close Lean editor sessions and run the following from the project directory to inspect the existing compiled proofs.

```sh
LEAN_NUM_THREADS=1 lake env lean -j1 -M4096 Verify.lean
```

This reads the built modules. It does not rebuild them. The memory setting is a limit on allocations monitored by Lean, not a cap on the machine's total memory. If the command reaches the limit, use the cluster.

## Source-only cluster build

Use a compute node with Elan available. A single node with 32 GiB and two CPUs is a suggested starting allocation. Peak memory has not been measured. Extract the source archive in a new directory, then run the commands from that directory. Use a network-enabled environment for the toolchain and dependency downloads. If compute nodes are offline, prepare the dependencies on a compatible network-enabled node in shared storage, following the cluster's rules.

```sh
mkdir waterman-check
tar -xzf waterman-lean-src.tar.gz -C waterman-check
cd waterman-check
export LEAN_NUM_THREADS=1
lean --version
lake exe cache get
lake build
lake env lean -j1 Verify.lean
```

The pinned toolchain is in `lean-toolchain`, and dependency revisions are in `lake-manifest.json`. The cache supplies Mathlib artifacts. The archive includes no compiled project files. A successful build checks the proofs. Review the axiom report for the three standard axioms named above. There should be no `sorryAx` or project-specific axioms.

## Optional kernel replay on the cluster

After the build, run the following in Bash from the same project directory. It launches one checker at a time for the flat collection of source modules. The root module contains only an import. Each checker replays the declarations of its module against its imports using Lean's kernel. This is an extra consistency check.

```bash
export LEAN_NUM_THREADS=1
lake env bash -ec '
  for file in Formalization/*.lean
  do
    name=${file##*/}
    leanchecker -v "Formalization.${name%.lean}"
  done
'
```

Leave the package-wide replay off the laptop. In the pinned toolchain, even `leanchecker --help` can start a check of the entire package. The `--fresh` mode additionally replays imported dependencies.
