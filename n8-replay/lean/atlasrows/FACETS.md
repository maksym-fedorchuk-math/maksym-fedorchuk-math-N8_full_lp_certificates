# Deletion charts

For a current size-$k$ frontier row $i$ and position $t<k$, `facetRow k i t` is the row of the size-$(k-1)$ frontier and `facetPerm k i t` is a marking-permutation ordinal in the lexicographic enumeration of $S_8$. These are numeric lookups into literal data indexed in the original cluster order. `FacetAddress.lean` exposes both to the other checks.

The chart inputs are the unsigned little-endian `.idx` and `.perm` payloads from the orbit-hint exporter. The embedding uses four base-64 digits for the index and three for the permutation, least significant digit first. Each ASCII byte is its digit plus 32. There are 122,570,755 charts. The Lean predicates test both ranges before using the selected reference as a certificate.

For each source row, the verifier computes the bit mask of the images of all source labels other than the deleted label. It compares this number to the bit mask built from the actual target frontier labels. Equality is therefore an equality of full sets. `FacetKernel.mask_spec` and `image_spec` prove the bit-mask semantics for every natural index. The action table is the `OrbitHints.action` computed from all marking permutations. `chart_maps_of_check` uses the geometric interpretation in `AtlasComplete`.

The Lean negative controls independently change the size-three row index, its marking permutation, and one high-order index digit. Each altered chart fails.

The resulting statements quantify over $k>0$, $i<\operatorname{counts}(k)$ and $t<k$. The assembly uses `facet_row_OK` to invoke the numeric semantics or the geometric map theorem. The formal direction is

$$
  \mathrm{cellAt}(k-1,q)=\mathrm{atlasCell}(p,\mathrm{cellAt}(k,i)\setminus\{j\}),
$$

with $q=\mathrm{facetRow}(k,i,t)$, $p=\mathrm{chartAction}(k,i,t)$ and $j$ the partition at position $t$. The empty size-thirteen input is handled explicitly.

With `FrontierLookup.olean`, `AtlasComplete.olean` and their dependencies on `LEAN_PATH`, run `replay_facets.sh ORBIT_HINTS_DIRECTORY BUILD_DIRECTORY`. The build creates the large Lean literals and keeps them in the chosen build directory. `facet-literals.json` records their hashes. The generated plugin is compiled exclusively from the included Lean definitions with the standard Lean C backend. The proofs use the usual `native_decide` trust boundary.

For a chunk-level reproduction, `check_facets.py` emits one theorem for each 400,000-row block. The `--only` flag selects chunk numbers. The whole-grade script checks the same rows with a single previous-level mask table per stage.
