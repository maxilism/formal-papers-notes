# Lean proofs for the Wang paper

The final theorem, `WangRoundCheck.solvable_in_k_iff`, characterizes agreement for every round budget in Wang et al.’s synchronous oral-message model. It uses the upper and lower bounds developed here and the previously formalized impossibility of agreement in $b+1$ rounds. [Paper](../paper.pdf) · [Final certificate](UpstreamRoundCheck.lean) · [Upstream formalization at the revision used](https://github.com/google-deepmind/formal-papers-2015/tree/d1a09f942eaaff36124e16b989eb6fd3aa29d7e9/arxiv/1511.08232)

## Check the standalone proofs

Use Lean 4.36.0 and run these commands from this directory in one shell. The first three files prove the tight upper bound, the lower bound, and their combined characterization. The other three check the alternative protocol and concrete examples.

```sh
wang_build=$(mktemp -d)
lean -DwarningAsError=true -o "$wang_build/ExactThresholdProof.olean" ExactThresholdProof.lean
lean -DwarningAsError=true -o "$wang_build/LowerBoundProof.olean" LowerBoundProof.lean
LEAN_PATH="$wang_build" lean -DwarningAsError=true -o "$wang_build/CombineDichotomyCheck.olean" CombineDichotomyCheck.lean
lean -DwarningAsError=true FastBAProof.lean
lean -DwarningAsError=true RefereeVerify.lean
LEAN_PATH="$wang_build" lean -DwarningAsError=true EvalExactAndThm1.lean
```

## Check the final certificate

Continue in the same shell. These commands fetch the pinned Wang package, build its round lower bound, and check how it applies to the standalone model.

```sh
cp UpstreamRoundCheck.lean "$wang_build/"
git clone --filter=blob:none --no-checkout https://github.com/google-deepmind/formal-papers-2015.git "$wang_build/upstream"
git -C "$wang_build/upstream" sparse-checkout set arxiv/1511.08232
git -C "$wang_build/upstream" checkout --detach d1a09f942eaaff36124e16b989eb6fd3aa29d7e9
cd "$wang_build/upstream/arxiv/1511.08232"
lake build Papers.arxiv_1511_08232.TimeOptimality
lake env sh -c 'LEAN_PATH="$LEAN_PATH:$1" lean -DwarningAsError=true "$1/UpstreamRoundCheck.lean"' sh "$wang_build"
```

The last command prints the axioms of the final theorem. They are `propext`, `Classical.choice`, and `Quot.sound`.
