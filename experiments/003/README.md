# Minimum Net-Saturated Graphs on Eight and Ten Vertices

- **Research question.** Which graphs minimize the edge count among net-saturated graphs on 8 and 10 vertices, using ordinary subgraph containment? The net is a triangle with a pendant edge at each vertex. [Cao–Wang](https://arxiv.org/abs/2611.02399).
- **Result.** The enumeration found 10 nonisomorphic minimizers at order 8 (12 edges) and 8 at order 10 (15 edges), including the Wagner and Petersen graphs, respectively.
- **Novelty.** Independent replication of an earlier classification. The experiment makes no novelty claim for the diameter-2 lemma. [Earlier classification](https://github.com/the-omega-institute/trureturing/issues/37552).
- **Verification and limitations.** Two saturation filters agreed, Burnside counts matched the enumeration layers, and brute-force checks verified net-freeness and a witness for each missing edge. A full human-readable classification proof and independent human review are pending.
- **Reproduce.** In a scratch copy of this directory with a C compiler, nauty (`geng`), Python 3 and NetworkX, generate the graph layers and run the verifiers. The scripts expect the canonical lists from `data/` and the generated layers in the working directory.

  ```sh
  cc -O2 -o netsat code/netsat.c
  for n in 8 10; do
    max=$((3 * n / 2))
    for e in $(seq 0 "$max"); do
      geng -q "$n" "$e:$e" | ./netsat > "sat_n${n}_e${e}.g6" 2> "log_n${n}_e${e}.txt"
    done
    cp "data/satcanon$n.g6" .
    geng -q "$n" "$max:$max" > "all_n${n}_e${max}.g6"
    python3 code/crosscheck.py "all_n${n}_e${max}.g6" all
  done
  python3 code/verify.py
  ```

- **Artifacts.** [Experiment page](index.html), [notes](NOTES.md), [PDF](note.pdf), [LaTeX](note.tex), [certificates](data/certificates.json), [adjacency lists](data/adjacency_lists.txt).

## Author confirmation — December 9, 2026

The original authors, Xuanyu Cao and Chunxiang Wang, confirmed via private correspondence that their original analysis included the complete classifications on eight and ten vertices, although these details were omitted from their paper for conciseness.

They confirmed that our independent computations reached the same conclusions.

This experiment is therefore classified as an author-confirmed independent replication, with no claim of mathematical novelty.
