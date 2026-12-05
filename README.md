# mathoverflow-130141

Lean 4 formalization and companion paper resolving MathOverflow question 130141
(Will Sawin, May 9, 2013, *Binary Operation on a Cubic Surface*) in the
affirmative across all fields (characteristic-free, including characteristics
`2` and `3`), classifying three-variable and plane-cubic secant identities,
establishing an infinite strict projective dimension hierarchy for cubic
hypersurfaces, and determining the medial subvariety and low-rank free algebras
of the cubic-surface variety.

## Main Results

- **Polar tangent-plane law and four-variable identities**
  (`Mathoverflow130141.polar_tangent_identity`,
  `Mathoverflow130141.tangentChord_isCubicIdentity`,
  `Mathoverflow130141.strictTangent_isStrictCubicIdentity`):
  characteristic-free proof that `tau(u; a, b)` lies in the polar tangent
  hyperplane at `u`, yielding the `12`-node `4`-variable identity `T_4` and the
  strictly transverse `4`-variable identity `S_4` across all `P^(m - 1)` with
  `m >= 4`.
- **Classification, finite bases, and non-derivability from `<= 3` variables**
  (`Mathoverflow130141.foliumSurface_smooth_and_secant`,
  `Mathoverflow130141.threeVar_and_plane_identity_iff`,
  `Mathoverflow130141.threeVar_and_plane_finite_basis`,
  `Mathoverflow130141.fourVar_not_implied_by_threeVar`): complete
  characterization and three-identity Birkhoff bases for plane-cubic identities
  and `<= 3`-variable cubic-surface identities via the smooth rational folium
  cubic surface, proving unconditionally that neither `T_4` nor `S_4` is
  derivable in Birkhoff equational logic from all non-vacuous `<= 3`-variable
  identities.
- **Hyperplane stabilization and infinite projective dimension hierarchy**
  (`Mathoverflow130141.hyperplane_stabilization`,
  `Mathoverflow130141.sharp_fiveVar_surface_vs_threefold`,
  `Mathoverflow130141.infinite_dimension_hierarchy`): sharp `5`-variable
  identities `K_5` and `M_5` holding on all cubic surfaces in `P^3` and failing
  on smooth cubic threefolds in `P^4`, and `(2k + 4)`-variable families `C_k`
  and `D_k` strictly separating cubic hypersurfaces across every projective
  dimension.
- **Cubic-surface variety, Laurent-series valuation quotients, and free
  algebras** (`Mathoverflow130141.cubicSurfaceVariety_structure`,
  `Mathoverflow130141.valued_cubic_surface_homomorphisms`,
  `Mathoverflow130141.medial_subvariety_classification`,
  `Mathoverflow130141.free_cubicSurface_algebras`): smooth `Q((t))` triangle
  and plane-plus-quadric degenerations forcing `6 | (lambda_i(w_1) -
  lambda_i(w_2))`, characterization of the medial subvariety as
  `{c - x - y : 6 G = 0, 2 c = 0}`, exact free-algebra cardinalities
  `|F_n^med| = 2 * 6^(n - 1)` and `|F_1| = 2`, `|F_2| = 12`, `|F_3| = 72`, and
  Hall's `81`-element non-medial commutative Moufang Steiner quasigroup.

## Repository Layout

- `Mathoverflow130141.lean` -- self-contained formalization of all 19 exported
  theorems and 83 public definitions (standard axioms `propext`,
  `Classical.choice`, `Quot.sound` only; zero `sorry`).
- `Challenge.lean` -- public definitions and theorem statements with `sorry`
  placeholders for kernel-level verification via `comparator.json`.
- `Solution.lean` -- solution entrypoint re-exporting `Mathoverflow130141`.
- `paper/mathoverflow_130141.tex`, `paper/mathoverflow_130141.pdf` --
  companion mathematical paper.
- `formalization.yaml` -- project and alignment metadata.

## Building

```sh
lake exe cache get
lake build
```

## Submission

Palomar registry submission form: https://submit.palomar-registry.org/

## License

Apache-2.0 (see `LICENSE`).
