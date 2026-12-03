import projection_obstruction.curvature.SU2Curvature
import WitnessedDifference.ChordSquareRepairPrice

/-!
# Plaquette holonomy over a group record: reversal, basepoint, gauge, torus seam

Source: PFP (proposal_fidelity_protocol_pfp) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`. Paths read:
`papers/pfp/010_pfp_holonomy_checks_and_model_pilots/lean4/LatticeDecimation.lean`
(`SymbolGame010.DiscreteGroup`, `plaquette_holonomy`, `identity_links_give_identity_product`);
`papers/pfp/010_pfp_holonomy_checks_and_model_pilots/code/holonomy.py` (`FiniteGroup`,
`symmetric_group_s3`, `quaternion_group_q8`, `Lattice.plaquette`, `Connection.path_holonomy`,
`gauge_transform`, `check_flatness`);
`papers/pfp/010_pfp_holonomy_checks_and_model_pilots/code/tests/test_holonomy_checker.py`
(`seam_connection`, `test_orientation_reversal_inverts_plaquette_holonomy`,
`test_gauge_transformation_conjugates_plaquette_holonomy`,
`test_flat_cycle_holonomies_commute_on_every_seam_pair`,
`test_identity_skipping_never_changes_the_result`,
`test_package_groups_are_nonabelian_of_orders_6_and_8`);
`papers/pfp/010_pfp_holonomy_checks_and_model_pilots/paper.md` sections 2.1 to 2.4 and
`papers/pfp/publication/010/source.md` section 2 (same text);
`papers/pfp/publication/010/claim_ledger.source.md` rows PFP10-01, PFP10-05, PFP10-06,
PFP10-07, PFP10-12, PFP10-13, PFP10-15;
`papers/pfp/010_pfp_holonomy_checks_and_model_pilots/tools/study_capstone.py` (seam census
counts); `papers/pfp/010_pfp_holonomy_checks_and_model_pilots/code/data/c017/base_02.json`
(case `base_02_s3`); and
`workflows/tasks/certified_challenges/c017_nonabelian_lattice_holonomy/CHALLENGE.md`
(sections 2, 3 and 11: sign or determinant tests, order reversal) with
`.../judge_packet/cases/poisoned/pois_09.json` (case `pois_09_s3_commutator_trap_periodic`).
This module is a Lean 4.33 core-only reconstruction, not a copy.

Layer: formal distinction (the conjugation, reversal and basepoint laws over any group
record) and structural obstruction (the torus seam: flat exactly when the two seam links
commute; abelian readouts are blind to the seam plaquette). It is not a flatness checker,
not an operational specification and not a performed witnessing; no physical reading.

Reuse. The group record is `WitnessedDifference.ChordSquareRepairPrice.Grp` (operation,
identity, inverse, five laws, no commutativity field), imported with its lemmas `inv_e`,
`inv_inv`, `inv_op_rev`; nothing about it is redefined. `ProjectionObstruction.Curvature.SU2Curvature`
is imported for its integer quaternions `Quat`: the Q8 table on `Fin 8` used here is checked
against `Quat.mul` and `Quat.conj` (`q8_hamilton`, `q8_inv_conj`, `q8Quat_injective`), so
the Q8 fixture is the unit group of that module's Hamilton product, not a second table. The
trace and curvature-defect statements of SU2Curvature are not used: they are trace readouts,
and here holonomy is compared with the identity element itself.

Content. Section 1, words of links: `prod` (ordered product of a list of links),
`prod_append`, `prod_of_all_e` (identity links give the identity), the legacy oriented form
`oriented` with `identity_links_give_identity`, `prod_revLinks` (reversing a closed word
inverts its product), `prod_rotate` (starting one link later conjugates the product by the
inverse of the first link) and `prod_reverse_of_comm` (in a commutative record, reversing a
word does not change its product). Section 2, vertex paths over any vertex
type: `pathHol`, `gauge`, `pathHol_gauge` (a gauge multiplies a path product by `g` at its
first vertex on the left and by `g⁻¹` at its last vertex on the right), `closed_gauge_conj`
and `closed_gauge_flat_iff`, `pathHol_reverse` under the antisymmetry `U v u = (U u v)⁻¹`.
Section 3, the torus `Fin L × Fin M` with horizontal and vertical links: `plaq`,
`plaq_reverse`, `plaq_rotate`, `plaq_gauge` (gauge conjugates each plaquette by `g` at its
first vertex), `gauge_flat_iff`, `skip_verdict` (skipping plaquettes whose four links are
the identity does not change the flatness verdict), and the cycle holonomies `cycA`, `cycB`
with `cycA_gauge`, `cycB_gauge`. Section 4, the seam connection (column `M-1` to `0` carries
`a`, row `L-1` to `0` carries `b`, all else `e`), for every `L, M > 0` and every group record:
`seam_plaq` (each plaquette is a commutator word), `seam_corner` (the corner plaquette is
`b a b⁻¹ a⁻¹`), `seam_other_flat`, `seam_flat_iff_commute`, `seam_cycA`, `seam_cycB`,
`seam_gauge_trivial_iff` (gauge-trivial exactly when `a = b = e`) and
`seam_flat_nontrivial`. Section 5, abelian readouts: `Hom`, `Hom.map_e`, `Hom.map_inv`,
`hom_comm4`, `abelian_readout_blind_seam`. Section 6, decided tables and fixtures: `s3`, `q8`,
`z2`, `s3sign`; the census `s3_seam_flat_count`, `q8_seam_flat_count`,
`s3_seam_nonflat_count`, `q8_seam_nonflat_count`, `seam_trivial_count` with
`s3_seam_gauge_trivial_iff` and `q8_seam_gauge_trivial_iff`; the sign-blind
countermodels `s3_seam_sign_blind`, `s3_seam_not_flat`, `s3_seam_corner_three_cycle`,
`pois09_sign_blind`, `pois09_not_flat`, `pois09_two_nonflat` (one non-identity link gives
exactly two non-flat plaquettes, PFP10-10 at the `pois_09` case),
`abelian_readout_not_decides_s3`; the order countermodels `s3_word_closes`,
`s3_reversed_word_is_r`; the skip witness on `base_02` (`base02_gauge_trivial`,
`base02_flat`, `base02_no_skippable`, `base02_nonidentity_links`).

Admissions, by name: `S0_lean_core_host`; the group record `Grp` is supplied data (operation,
identity, inverse and laws as fields), not derived; chosen carriers (vertices `Fin L × Fin M`
on the torus and `Fin (L+1) × Fin (M+1)` on the open lattice, the vertex type `V` of
Section 2 arbitrary, groups `Fin 6`, `Fin 8`, `Bool`); supplied tables (the S3 table is the
case table of `base_02` and `pois_09` with elements `e, r, r2, s, sr, sr2` numbered 0 to 5;
the Q8 table is the Hamilton product on `e, -e, i, -i, j, -j, k, -k` numbered 0 to 7; the
sign readout is a supplied map `Fin 6 → Bool`); the seam construction and the plaquette
vertex order `(r,c), (r+1,c), (r+1,c+1), (r,c+1)` are fixed as in the legacy;
`DecidableEq G` for `skip_verdict` only; fixture links and gauges are supplied data. Finite
fixtures are decided by `decide`.

Minimum or lower bound: none is claimed. The sign-blind statements are an unsoundness
result, not a bound. Task: test flatness of a connection (is every plaquette holonomy the
identity?). Comparison class: readouts `φ ∘ hol` where `φ` is a homomorphism into a
commutative group record (sign and determinant are of this kind). Cost measure: none; the
statement is that every readout in the class returns the identity on every seam plaquette,
whatever it costs; for S3, where a noncommuting pair exists, `abelian_readout_not_decides_s3`
states that no member of the class decides flatness of the seam corner
(`abelian_readout_blind_seam`, with the S3 sign as decided instance).

Definitional notes, not carried as results: `seam_plaq` unfolds the definitions of `plaq`
and `seam` (closed by `rfl`); `plaq_rotate` is `prod_rotate` applied to the plaquette word;
`comm4_eq`, `seqProd_seam_lt`, `seqProd_all_e`, `nxt_finMod`, `finMod_self`, `pathHol_snoc`
and `inv_conj` are helpers.

Hypotheses shown needed. `seam_flat_iff_commute` and `seam_gauge_trivial_iff` need `0 < L`
and `0 < M`: `seam_empty_flat` and `seam_empty_gauge_trivial` (at `L = 0`) and
`seam_empty_flat_cols` and `seam_empty_gauge_trivial_cols` (at `M = 0`) give a flat and
gauge-trivial seam for the noncommuting S3 pair `s, r`. `closed_gauge_conj` needs the path to
be closed: `open_path_not_conj`. `pathHol_reverse` needs antisymmetric links:
`nonantisymmetric_reverse`. `abelian_readout_blind_seam` needs the target commutative:
`identity_readout_sees_seam` (the identity map of S3 sees the corner). `prod_reverse_of_comm`
needs commutativity: `s3_word_closes` with `s3_reversed_word_is_r`. `seam_other_flat` needs
the plaquette to be off the corner: `s3_seam_not_flat` at the corner.

Differences from the legacy. (1) The legacy Lean lemma has four hypotheses `e_i = one`; here
`prod_of_all_e` is stated for any word of identity links and `identity_links_give_identity`
is its substituted legacy form; the legacy record `DiscreteGroup` (with an extra field
`inv_one`) is replaced by the imported `Grp`, where `inv_e` is derived. (2) Reversal, basepoint
shift and gauge conjugation are Python checks on seeded random connections in the legacy; here
they are theorems for every group record and every connection. (3) The seam statement of the
legacy is exhaustive over `S3 × S3` and `Q8 × Q8` on the `3 × 4` torus only; here it is
stated for every group record on every `L × M` torus with `L, M > 0` (the legacy needs
`L, M ≥ 3` only to name edges by endpoints, which this encoding does not do), and the `3 × 4`
census (58 flat, 2 of them gauge-trivial, 42 not flat) is decided. (4) The legacy claim
"a flat torus connection is gauge-trivial iff `A = B = e`" (PFP10-07) is a cited standard
fact; only its seam-family instance is carried (`seam_gauge_trivial_iff`), the general claim
for every flat torus connection and the open-lattice tree gauge are not derived. (5) The
legacy skip remark is carried as `skip_verdict` (verdict unchanged) plus the `base_02` witness
(flat, gauge-trivial, no skippable plaquette, 28 of 31 links not the identity); the gauge of
`base_02` is a supplied tree gauge recomputed from the case links, not read from a file.
(6) The sign-blind claim is stated for every homomorphism into a commutative group record,
of which the S3 sign is a decided instance; the `pois_09` case is carried at its size
(`4 × 4` torus, one link `r`). (7) Not carried: the Python checker's three-way verdict and
certificate checks, table and loader refusals, the replay of the retained model answers, SL(2, F3), the gauged
seam cycle products of the legacy test other than through `cycA_gauge` and `cycB_gauge`, and
any statement about continuum gauge fields.
-/

namespace ProjectionObstruction.Curvature.GroupPlaquetteHolonomy

set_option autoImplicit false

open WitnessedDifference.ChordSquareRepairPrice (Grp)

variable {G : Type} (P : Grp G)

/-! ## 1. Words of links -/

/-- Ordered product of a word of links, `x₀ x₁ ⋯ xₖ`. -/
def prod : List G → G
  | [] => P.e
  | x :: xs => P.op x (prod xs)

theorem prod_append (l₁ l₂ : List G) :
    prod P (l₁ ++ l₂) = P.op (prod P l₁) (prod P l₂) := by
  induction l₁ with
  | nil => exact (P.e_op _).symm
  | cons x xs ih =>
      show P.op x (prod P (xs ++ l₂)) = P.op (P.op x (prod P xs)) (prod P l₂)
      rw [ih, P.assoc]

/-- A word of identity links has the identity product. -/
theorem prod_of_all_e (l : List G) (h : ∀ x ∈ l, x = P.e) : prod P l = P.e := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      show P.op x (prod P xs) = P.e
      rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy)), P.e_op]

/-- The legacy oriented plaquette product `e0 e1 e2⁻¹ e3⁻¹`. -/
def oriented (e0 e1 e2 e3 : G) : G := P.op (P.op (P.op e0 e1) (P.inv e2)) (P.inv e3)

/-- Four identity links give the identity oriented product. -/
theorem identity_links_give_identity : oriented P P.e P.e P.e P.e = P.e := by
  unfold oriented
  rw [Grp.inv_e, P.e_op, P.e_op, P.e_op]

/-- The word read backwards, each link inverted. -/
def revLinks (l : List G) : List G := (l.map P.inv).reverse

/-- Reversing a word inverts its product. -/
theorem prod_revLinks (l : List G) : prod P (revLinks P l) = P.inv (prod P l) := by
  induction l with
  | nil => exact (Grp.inv_e P).symm
  | cons x xs ih =>
      unfold revLinks at ih ⊢
      rw [List.map_cons, List.reverse_cons, prod_append, ih]
      show P.op (P.inv (prod P xs)) (P.op (P.inv x) P.e) = P.inv (P.op x (prod P xs))
      rw [P.op_e, Grp.inv_op_rev]

/-- Starting one link later conjugates the product by the inverse of the first link. -/
theorem prod_rotate (x : G) (xs : List G) :
    prod P (xs ++ [x]) = P.op (P.op (P.inv x) (prod P (x :: xs))) x := by
  rw [prod_append]
  show P.op (prod P xs) (P.op x P.e) = P.op (P.op (P.inv x) (P.op x (prod P xs))) x
  rw [P.op_e, ← P.assoc, P.inv_op, P.e_op]

/-- In a commutative group record, reversing a word does not change its product. -/
theorem prod_reverse_of_comm (hc : ∀ x y : G, P.op x y = P.op y x) (l : List G) :
    prod P l.reverse = prod P l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [List.reverse_cons, prod_append, ih]
      show P.op (prod P xs) (P.op x P.e) = P.op x (prod P xs)
      rw [P.op_e, hc]

/-! ## 2. Vertex paths and gauge -/

section Paths

variable {V : Type}

/-- Product `U(v₀v₁) U(v₁v₂) ⋯` along a vertex path. -/
def pathHol (U : V → V → G) : List V → G
  | [] => P.e
  | [_] => P.e
  | u :: w :: rest => P.op (U u w) (pathHol U (w :: rest))

/-- Last vertex of the path `v :: vs`. -/
def lastV : V → List V → V
  | v, [] => v
  | _, w :: rest => lastV w rest

/-- Gauge transformation `U'(u v) = g(u) U(u v) g(v)⁻¹`. -/
def gauge (g : V → G) (U : V → V → G) : V → V → G :=
  fun u v => P.op (P.op (g u) (U u v)) (P.inv (g v))

/-- A gauge multiplies a path product by `g` at the first vertex and `g⁻¹` at the last. -/
theorem pathHol_gauge (g : V → G) (U : V → V → G) :
    ∀ (v : V) (vs : List V), pathHol P (gauge P g U) (v :: vs) =
      P.op (P.op (g v) (pathHol P U (v :: vs))) (P.inv (g (lastV v vs))) := by
  intro v vs
  induction vs generalizing v with
  | nil =>
      show P.e = P.op (P.op (g v) P.e) (P.inv (g v))
      rw [P.op_e, P.op_inv]
  | cons w rest ih =>
      show P.op (gauge P g U v w) (pathHol P (gauge P g U) (w :: rest)) =
        P.op (P.op (g v) (P.op (U v w) (pathHol P U (w :: rest)))) (P.inv (g (lastV w rest)))
      rw [ih w]
      unfold gauge
      simp only [P.assoc]
      rw [← P.assoc (P.inv (g w)) (g w), P.inv_op, P.e_op]

/-- On a closed path the gauge conjugates the product by `g` at the base vertex. -/
theorem closed_gauge_conj (g : V → G) (U : V → V → G) (v : V) (vs : List V)
    (hc : lastV v vs = v) :
    pathHol P (gauge P g U) (v :: vs) = P.op (P.op (g v) (pathHol P U (v :: vs))) (P.inv (g v)) := by
  rw [pathHol_gauge, hc]

theorem conj_eq_e_iff (h x : G) : P.op (P.op h x) (P.inv h) = P.e ↔ x = P.e := by
  constructor
  · intro hx
    have h1 : P.op h x = h := Grp.eq_of_op_inv_eq_e P hx
    exact Grp.cancel_left P h1
  · intro hx
    rw [hx, P.op_e, P.op_inv]

/-- Flatness of a closed path is unchanged by a gauge transformation. -/
theorem closed_gauge_flat_iff (g : V → G) (U : V → V → G) (v : V) (vs : List V)
    (hc : lastV v vs = v) :
    pathHol P (gauge P g U) (v :: vs) = P.e ↔ pathHol P U (v :: vs) = P.e := by
  rw [closed_gauge_conj P g U v vs hc]
  exact conj_eq_e_iff P (g v) _

theorem pathHol_snoc (U : V → V → G) (w x : V) :
    ∀ l : List V, pathHol P U (l ++ [w, x]) = P.op (pathHol P U (l ++ [w])) (U w x) := by
  intro l
  induction l with
  | nil =>
      show P.op (U w x) P.e = P.op P.e (U w x)
      rw [P.op_e, P.e_op]
  | cons a t ih =>
      cases t with
      | nil =>
          show P.op (U a w) (P.op (U w x) P.e) = P.op (P.op (U a w) P.e) (U w x)
          rw [P.op_e, P.op_e]
      | cons b t' =>
          show P.op (U a b) (pathHol P U (b :: t' ++ [w, x])) =
            P.op (P.op (U a b) (pathHol P U (b :: t' ++ [w]))) (U w x)
          rw [ih, P.assoc]

/-- With antisymmetric links, the reversed path has the inverse product. -/
theorem pathHol_reverse (U : V → V → G) (hU : ∀ u v, U v u = P.inv (U u v)) :
    ∀ l : List V, pathHol P U l.reverse = P.inv (pathHol P U l) := by
  intro l
  induction l with
  | nil => exact (Grp.inv_e P).symm
  | cons u t ih =>
      cases t with
      | nil => exact (Grp.inv_e P).symm
      | cons w rest =>
          have hr : (u :: w :: rest).reverse = rest.reverse ++ [w, u] := by
            rw [List.reverse_cons, List.reverse_cons, List.append_assoc]; rfl
          have hw : (w :: rest).reverse = rest.reverse ++ [w] := List.reverse_cons
          rw [hr, pathHol_snoc, ← hw, ih, hU]
          show P.op (P.inv (pathHol P U (w :: rest))) (P.inv (U u w)) =
            P.inv (P.op (U u w) (pathHol P U (w :: rest)))
          rw [Grp.inv_op_rev]

end Paths

/-! ## 3. Connections on the torus `Fin L × Fin M` -/

section Torus

variable {L M : Nat}

/-- Next index modulo the size. -/
def nxt {n : Nat} (r : Fin n) : Fin n :=
  ⟨(r.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩

/-- Horizontal links `H r c : (r,c) → (r,c+1)` and vertical links `V r c : (r,c) → (r+1,c)`. -/
structure Conn (G : Type) (L M : Nat) where
  H : Fin L → Fin M → G
  V : Fin L → Fin M → G

/-- The four directed links of plaquette `(r,c)` in the vertex order
`(r,c), (r+1,c), (r+1,c+1), (r,c+1)`; the last two traverse stored links backwards. -/
def plaqLinks (C : Conn G L M) (r : Fin L) (c : Fin M) : List G :=
  [C.V r c, C.H (nxt r) c, P.inv (C.V r (nxt c)), P.inv (C.H r c)]

/-- Plaquette holonomy. -/
def plaq (C : Conn G L M) (r : Fin L) (c : Fin M) : G := prod P (plaqLinks P C r c)

/-- The plaquette traversed in the opposite orientation, `(r,c), (r,c+1), (r+1,c+1), (r+1,c)`,
has the inverse holonomy. -/
theorem plaq_reverse (C : Conn G L M) (r : Fin L) (c : Fin M) :
    prod P [C.H r c, C.V r (nxt c), P.inv (C.H (nxt r) c), P.inv (C.V r c)] =
      P.inv (plaq P C r c) := by
  unfold plaq
  rw [← prod_revLinks]
  unfold revLinks plaqLinks
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Grp.inv_inv]

/-- Starting the plaquette at `(r+1,c)` conjugates its holonomy by `V(r,c)⁻¹`. -/
theorem plaq_rotate (C : Conn G L M) (r : Fin L) (c : Fin M) :
    prod P [C.H (nxt r) c, P.inv (C.V r (nxt c)), P.inv (C.H r c), C.V r c] =
      P.op (P.op (P.inv (C.V r c)) (plaq P C r c)) (C.V r c) :=
  prod_rotate P (C.V r c) [C.H (nxt r) c, P.inv (C.V r (nxt c)), P.inv (C.H r c)]

/-- Gauge transformation of a torus connection by `g` on vertices. -/
def gaugeConn (g : Fin L → Fin M → G) (C : Conn G L M) : Conn G L M where
  H r c := P.op (P.op (g r c) (C.H r c)) (P.inv (g r (nxt c)))
  V r c := P.op (P.op (g r c) (C.V r c)) (P.inv (g (nxt r) c))

theorem inv_conj (a x b : G) :
    P.inv (P.op (P.op a x) (P.inv b)) = P.op (P.op b (P.inv x)) (P.inv a) := by
  rw [Grp.inv_op_rev, Grp.inv_inv, Grp.inv_op_rev, P.assoc]

/-- A gauge transformation conjugates each plaquette holonomy by `g` at its first vertex. -/
theorem plaq_gauge (g : Fin L → Fin M → G) (C : Conn G L M) (r : Fin L) (c : Fin M) :
    plaq P (gaugeConn P g C) r c = P.op (P.op (g r c) (plaq P C r c)) (P.inv (g r c)) := by
  unfold plaq plaqLinks gaugeConn
  simp only [inv_conj]
  show P.op _ (P.op _ (P.op _ (P.op _ P.e))) = P.op (P.op _ (P.op _ (P.op _ (P.op _ (P.op _ P.e))))) _
  simp only [P.op_e, P.assoc]
  rw [← P.assoc (P.inv (g (nxt r) c)) (g (nxt r) c), P.inv_op, P.e_op,
    ← P.assoc (P.inv (g (nxt r) (nxt c))) (g (nxt r) (nxt c)), P.inv_op, P.e_op,
    ← P.assoc (P.inv (g r (nxt c))) (g r (nxt c)), P.inv_op, P.e_op]

/-- Flatness is unchanged by a gauge transformation. -/
theorem gauge_flat_iff (g : Fin L → Fin M → G) (C : Conn G L M) :
    (∀ r c, plaq P (gaugeConn P g C) r c = P.e) ↔ (∀ r c, plaq P C r c = P.e) := by
  constructor
  · intro h r c
    have := h r c
    rw [plaq_gauge, conj_eq_e_iff] at this
    exact this
  · intro h r c
    rw [plaq_gauge, conj_eq_e_iff]
    exact h r c

/-- Skipping plaquettes whose four links are the identity does not change the verdict. -/
theorem skip_verdict [DecidableEq G] (C : Conn G L M) :
    (∀ r c, plaq P C r c = P.e) ↔
      (∀ r c, ¬ (∀ x ∈ plaqLinks P C r c, x = P.e) → plaq P C r c = P.e) := by
  constructor
  · intro h r c _
    exact h r c
  · intro h r c
    exact if hs : ∀ x ∈ plaqLinks P C r c, x = P.e then prod_of_all_e P _ hs else h r c hs

/-- Ordered product `f 0 f 1 ⋯ f (n-1)`. -/
def seqProd (f : Nat → G) : Nat → G
  | 0 => P.e
  | n + 1 => P.op (seqProd f n) (f n)

theorem seqProd_tele (a x : Nat → G) :
    ∀ n, seqProd P (fun k => P.op (P.op (a k) (x k)) (P.inv (a (k + 1)))) n =
      P.op (P.op (a 0) (seqProd P x n)) (P.inv (a n)) := by
  intro n
  induction n with
  | zero =>
      show P.e = P.op (P.op (a 0) P.e) (P.inv (a 0))
      rw [P.op_e, P.op_inv]
  | succ n ih =>
      show P.op (seqProd P _ n) _ = P.op (P.op (a 0) (P.op (seqProd P x n) (x n))) _
      rw [ih]
      simp only [P.assoc]
      rw [← P.assoc (P.inv (a n)) (a n), P.inv_op, P.e_op]

/-- Index `n mod n'` in `Fin n'`. -/
def finMod {n : Nat} (h : 0 < n) (k : Nat) : Fin n := ⟨k % n, Nat.mod_lt _ h⟩

theorem nxt_finMod {n : Nat} (h : 0 < n) (k : Nat) : nxt (finMod h k) = finMod h (k + 1) := by
  apply Fin.ext
  show (k % n + 1) % n = (k + 1) % n
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem finMod_self {n : Nat} (h : 0 < n) : finMod h n = finMod h 0 := by
  apply Fin.ext
  show n % n = 0 % n
  rw [Nat.mod_self, Nat.zero_mod]

/-- Holonomy `A` around row 0, `(0,0) → (0,1) → ⋯ → (0,M-1) → (0,0)`. -/
def cycA (hL : 0 < L) (hM : 0 < M) (C : Conn G L M) : G :=
  seqProd P (fun k => C.H ⟨0, hL⟩ (finMod hM k)) M

/-- Holonomy `B` around column 0, `(0,0) → (1,0) → ⋯ → (L-1,0) → (0,0)`. -/
def cycB (hL : 0 < L) (hM : 0 < M) (C : Conn G L M) : G :=
  seqProd P (fun k => C.V (finMod hL k) ⟨0, hM⟩) L

/-- A gauge conjugates `A` by `g(0,0)`. -/
theorem cycA_gauge (hL : 0 < L) (hM : 0 < M) (g : Fin L → Fin M → G) (C : Conn G L M) :
    cycA P hL hM (gaugeConn P g C) =
      P.op (P.op (g ⟨0, hL⟩ ⟨0, hM⟩) (cycA P hL hM C)) (P.inv (g ⟨0, hL⟩ ⟨0, hM⟩)) := by
  unfold cycA gaugeConn
  simp only [nxt_finMod]
  rw [seqProd_tele P (fun k => g ⟨0, hL⟩ (finMod hM k)) (fun k => C.H ⟨0, hL⟩ (finMod hM k)) M,
    finMod_self]
  rfl

/-- A gauge conjugates `B` by `g(0,0)`. -/
theorem cycB_gauge (hL : 0 < L) (hM : 0 < M) (g : Fin L → Fin M → G) (C : Conn G L M) :
    cycB P hL hM (gaugeConn P g C) =
      P.op (P.op (g ⟨0, hL⟩ ⟨0, hM⟩) (cycB P hL hM C)) (P.inv (g ⟨0, hL⟩ ⟨0, hM⟩)) := by
  unfold cycB gaugeConn
  simp only [nxt_finMod]
  rw [seqProd_tele P (fun k => g (finMod hL k) ⟨0, hM⟩) (fun k => C.V (finMod hL k) ⟨0, hM⟩) L,
    finMod_self]
  rfl

end Torus

/-! ## 4. The seam connection -/

section Seam

variable {L M : Nat}

/-- Links from column `M-1` to column `0` carry `a`, links from row `L-1` to row `0` carry
`b`, all other links are the identity. -/
def seam (a b : G) : Conn G L M where
  H _ c := if c.val + 1 = M then a else P.e
  V r _ := if r.val + 1 = L then b else P.e

/-- The commutator word `x y x⁻¹ y⁻¹`. -/
def comm4 (x y : G) : G := prod P [x, y, P.inv x, P.inv y]

theorem comm4_eq (x y : G) :
    comm4 P x y = P.op (P.op (P.op x y) (P.inv x)) (P.inv y) := by
  unfold comm4
  show P.op x (P.op y (P.op (P.inv x) (P.op (P.inv y) P.e))) = _
  rw [P.op_e, P.assoc, P.assoc]

theorem comm4_e_left (y : G) : comm4 P P.e y = P.e := by
  rw [comm4_eq, P.e_op, Grp.inv_e, P.op_e, P.op_inv]

theorem comm4_e_right (x : G) : comm4 P x P.e = P.e := by
  rw [comm4_eq, P.op_e, P.op_inv, Grp.inv_e, P.op_e]

theorem comm4_e_iff (x y : G) : comm4 P x y = P.e ↔ P.op x y = P.op y x := by
  rw [comm4_eq]
  constructor
  · intro h
    have h1 : P.op (P.op x y) (P.inv x) = y := Grp.eq_of_op_inv_eq_e P h
    calc P.op x y = P.op (P.op (P.op x y) (P.inv x)) x := by rw [P.assoc, P.inv_op, P.op_e]
      _ = P.op y x := by rw [h1]
  · intro h
    rw [h, P.assoc y x, P.op_inv, P.op_e, P.op_inv]

/-- Each seam plaquette is the commutator word of its vertical and horizontal seam values. -/
theorem seam_plaq (a b : G) (r : Fin L) (c : Fin M) :
    plaq P (seam (L := L) (M := M) P a b) r c =
      comm4 P (if r.val + 1 = L then b else P.e) (if c.val + 1 = M then a else P.e) := rfl

/-- The corner plaquette at `(L-1, M-1)` has holonomy `b a b⁻¹ a⁻¹`. -/
theorem seam_corner (a b : G) (r : Fin L) (c : Fin M) (hr : r.val + 1 = L) (hc : c.val + 1 = M) :
    plaq P (seam P a b) r c = P.op (P.op (P.op b a) (P.inv b)) (P.inv a) := by
  rw [seam_plaq, if_pos hr, if_pos hc, comm4_eq]

/-- Every plaquette off the corner is flat. -/
theorem seam_other_flat (a b : G) (r : Fin L) (c : Fin M)
    (hrc : r.val + 1 ≠ L ∨ c.val + 1 ≠ M) : plaq P (seam P a b) r c = P.e := by
  rw [seam_plaq]
  cases hrc with
  | inl h => rw [if_neg h, comm4_e_left]
  | inr h => rw [if_neg h, comm4_e_right]

/-- The seam connection is flat exactly when `a` and `b` commute, for every group record
and every torus with `L, M > 0`. -/
theorem seam_flat_iff_commute (hL : 0 < L) (hM : 0 < M) (a b : G) :
    (∀ r c, plaq P (seam (L := L) (M := M) P a b) r c = P.e) ↔ P.op a b = P.op b a := by
  constructor
  · intro h
    have hc := h ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
    rw [seam_corner P a b _ _ (Nat.sub_add_cancel hL) (Nat.sub_add_cancel hM), ← comm4_eq,
      comm4_e_iff] at hc
    exact hc.symm
  · intro hab r c
    rw [seam_plaq]
    by_cases hr : r.val + 1 = L
    · by_cases hc : c.val + 1 = M
      · rw [if_pos hr, if_pos hc, comm4_e_iff]; exact hab.symm
      · rw [if_neg hc, comm4_e_right]
    · rw [if_neg hr, comm4_e_left]

theorem seqProd_seam_lt (a : G) {M : Nat} (hM : 0 < M) :
    ∀ n, n < M → seqProd P (fun k => if (finMod hM k).val + 1 = M then a else P.e) n = P.e := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro hn
      show P.op (seqProd P _ n) (if (n % M) + 1 = M then a else P.e) = P.e
      have hmod : n % M = n := Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_succ_self n) hn)
      have hne : n % M + 1 ≠ M := by rw [hmod]; exact Nat.ne_of_lt hn
      rw [ih (Nat.lt_trans (Nat.lt_succ_self n) hn), if_neg hne, P.op_e]

theorem seqProd_seam (a : G) {M : Nat} (hM : 0 < M) :
    seqProd P (fun k => if (finMod hM k).val + 1 = M then a else P.e) M = a := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, (Nat.sub_add_cancel hM).symm⟩
  show P.op (seqProd P _ m) (if (m % (m + 1)) + 1 = m + 1 then a else P.e) = a
  rw [seqProd_seam_lt P a hM m (Nat.lt_succ_self m), Nat.mod_eq_of_lt (Nat.lt_succ_self m),
    if_pos rfl, P.e_op]

/-- The row cycle of the seam connection has holonomy `a`. -/
theorem seam_cycA (hL : 0 < L) (hM : 0 < M) (a b : G) :
    cycA P hL hM (seam (L := L) (M := M) P a b) = a :=
  seqProd_seam P a hM

/-- The column cycle of the seam connection has holonomy `b`. -/
theorem seam_cycB (hL : 0 < L) (hM : 0 < M) (a b : G) :
    cycB P hL hM (seam (L := L) (M := M) P a b) = b :=
  seqProd_seam P b hL

/-- Some gauge makes every link of the connection the identity. -/
def GaugeTrivial (C : Conn G L M) : Prop :=
  ∃ g : Fin L → Fin M → G, ∀ r c, (gaugeConn P g C).H r c = P.e ∧ (gaugeConn P g C).V r c = P.e

theorem seqProd_all_e (f : Nat → G) (hf : ∀ k, f k = P.e) : ∀ n, seqProd P f n = P.e := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      show P.op (seqProd P f n) (f n) = P.e
      rw [ih, hf, P.op_e]

/-- The seam connection is gauge-trivial exactly when `a = b = e`. -/
theorem seam_gauge_trivial_iff (hL : 0 < L) (hM : 0 < M) (a b : G) :
    GaugeTrivial P (seam (L := L) (M := M) P a b) ↔ a = P.e ∧ b = P.e := by
  constructor
  · intro ⟨g, hg⟩
    have hA : cycA P hL hM (gaugeConn P g (seam P a b)) = P.e :=
      seqProd_all_e P _ (fun k => (hg _ _).1) M
    have hB : cycB P hL hM (gaugeConn P g (seam P a b)) = P.e :=
      seqProd_all_e P _ (fun k => (hg _ _).2) L
    rw [cycA_gauge, conj_eq_e_iff, seam_cycA] at hA
    rw [cycB_gauge, conj_eq_e_iff, seam_cycB] at hB
    exact ⟨hA, hB⟩
  · intro ⟨ha, hb⟩
    refine ⟨fun _ _ => P.e, fun r c => ⟨?_, ?_⟩⟩
    · show P.op (P.op P.e (if c.val + 1 = M then a else P.e)) (P.inv P.e) = P.e
      rw [ha, Grp.inv_e, P.e_op, P.op_e]
      by_cases h : c.val + 1 = M
      · rw [if_pos h]
      · rw [if_neg h]
    · show P.op (P.op P.e (if r.val + 1 = L then b else P.e)) (P.inv P.e) = P.e
      rw [hb, Grp.inv_e, P.e_op, P.op_e]
      by_cases h : r.val + 1 = L
      · rw [if_pos h]
      · rw [if_neg h]

/-- Commuting seam values, not both the identity, give a flat connection that is not
gauge-trivial. -/
theorem seam_flat_nontrivial (hL : 0 < L) (hM : 0 < M) (a b : G) (hab : P.op a b = P.op b a)
    (hne : ¬ (a = P.e ∧ b = P.e)) :
    (∀ r c, plaq P (seam (L := L) (M := M) P a b) r c = P.e) ∧
      ¬ GaugeTrivial P (seam (L := L) (M := M) P a b) :=
  ⟨(seam_flat_iff_commute P hL hM a b).2 hab,
    fun h => hne ((seam_gauge_trivial_iff P hL hM a b).1 h)⟩

end Seam

/-! ## 5. Abelian readouts are blind to the seam -/

section Readout

variable {K : Type}

/-- A homomorphism of group records. -/
structure Hom (P : Grp G) (Q : Grp K) where
  f : G → K
  map_op : ∀ x y, f (P.op x y) = Q.op (f x) (f y)

variable {P} {Q : Grp K}

theorem Hom.map_e (φ : Hom P Q) : φ.f P.e = Q.e := by
  have h : Q.op (φ.f P.e) (φ.f P.e) = φ.f P.e := by rw [← φ.map_op, P.e_op]
  exact Grp.cancel_left Q h

theorem Hom.map_inv (φ : Hom P Q) (x : G) : φ.f (P.inv x) = Q.inv (φ.f x) := by
  have h : Q.op (φ.f x) (φ.f (P.inv x)) = Q.e := by rw [← φ.map_op, P.op_inv, φ.map_e]
  exact Grp.eq_inv_of_op_eq_e_right Q h

/-- A readout into a commutative group record sends every commutator word to the identity. -/
theorem hom_comm4 (φ : Hom P Q) (hc : ∀ x y : K, Q.op x y = Q.op y x) (x y : G) :
    φ.f (comm4 P x y) = Q.e := by
  rw [comm4_eq, φ.map_op, φ.map_op, φ.map_op, φ.map_inv, φ.map_inv, hc (φ.f x) (φ.f y),
    Q.assoc (φ.f y), Q.op_inv, Q.op_e, Q.op_inv]

/-- Every readout into a commutative group record returns the identity on every seam
plaquette, for every pair `a, b`; so no such readout decides flatness on the seam family. -/
theorem abelian_readout_blind_seam {L M : Nat} (φ : Hom P Q)
    (hc : ∀ x y : K, Q.op x y = Q.op y x) (a b : G) (r : Fin L) (c : Fin M) :
    φ.f (plaq P (seam P a b) r c) = Q.e := by
  rw [seam_plaq]
  exact hom_comm4 φ hc _ _

end Readout

/-! ## 6. Decided tables and fixtures -/

/-- Table lookup with a default. -/
def look {n : Nat} (h : 0 < n) (t : List (List Nat)) (a b : Fin n) : Fin n :=
  ⟨((t.getD a.val []).getD b.val 0) % n, Nat.mod_lt _ h⟩

/-- The S3 case table of `base_02` and `pois_09`: `e, r, r2, s, sr, sr2` as `0..5`. -/
def s3Table : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5], [1, 2, 0, 4, 5, 3], [2, 0, 1, 5, 3, 4],
   [3, 5, 4, 0, 2, 1], [4, 3, 5, 1, 0, 2], [5, 4, 3, 2, 1, 0]]

def s3Inv (a : Fin 6) : Fin 6 := ⟨([0, 2, 1, 3, 4, 5].getD a.val 0) % 6, Nat.mod_lt _ (by decide)⟩

/-- S3 as a group record; laws decided on all elements, pairs and triples. -/
def s3 : Grp (Fin 6) where
  op := look (by decide) s3Table
  e := 0
  inv := s3Inv
  assoc := by decide
  e_op := by decide
  op_e := by decide
  op_inv := by decide
  inv_op := by decide

/-- The Q8 table of the Hamilton product on `e, -e, i, -i, j, -j, k, -k` as `0..7`. -/
def q8Table : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7], [1, 0, 3, 2, 5, 4, 7, 6], [2, 3, 1, 0, 6, 7, 5, 4],
   [3, 2, 0, 1, 7, 6, 4, 5], [4, 5, 7, 6, 1, 0, 2, 3], [5, 4, 6, 7, 0, 1, 3, 2],
   [6, 7, 4, 5, 3, 2, 1, 0], [7, 6, 5, 4, 2, 3, 0, 1]]

def q8Inv (a : Fin 8) : Fin 8 :=
  ⟨([0, 1, 3, 2, 5, 4, 7, 6].getD a.val 0) % 8, Nat.mod_lt _ (by decide)⟩

/-- Q8 as a group record; laws decided. -/
def q8 : Grp (Fin 8) where
  op := look (by decide) q8Table
  e := 0
  inv := q8Inv
  assoc := by decide
  e_op := by decide
  op_e := by decide
  op_inv := by decide
  inv_op := by decide

open ProjectionObstruction.Curvature (Quat)

/-- The eight units as integer quaternions of `SU2Curvature`. -/
def q8Quat (a : Fin 8) : Quat :=
  [Quat.one, Quat.neg Quat.one, Quat.qi, Quat.neg Quat.qi, Quat.qj, Quat.neg Quat.qj,
    Quat.qk, Quat.neg Quat.qk].getD a.val Quat.one

/-- The Q8 table is the Hamilton product `Quat.mul` of `SU2Curvature` on the eight units. -/
theorem q8_hamilton : ∀ a b : Fin 8, q8Quat (q8.op a b) = Quat.mul (q8Quat a) (q8Quat b) := by
  decide

/-- The Q8 inverse is quaternion conjugation `Quat.conj`. -/
theorem q8_inv_conj : ∀ a : Fin 8, q8Quat (q8.inv a) = Quat.conj (q8Quat a) := by decide

theorem q8Quat_injective : ∀ a b : Fin 8, q8Quat a = q8Quat b → a = b := by decide

theorem s3_nonabelian : s3.op 3 1 ≠ s3.op 1 3 := by decide

theorem q8_nonabelian : q8.op 2 4 ≠ q8.op 4 2 := by decide

/-- Q8 has exactly one element of order 2, namely `-e`. -/
theorem q8_unique_involution : ∀ x : Fin 8, (q8.op x x = 0 ∧ x ≠ 0) ↔ x = 1 := by decide

/-- All ordered pairs of `Fin n`. -/
def pairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun a => (List.finRange n).map (fun b => (a, b)))

/-- The seam connection with values `p` on the `3 × 4` torus is flat. -/
def seamFlat34 {G : Type} [DecidableEq G] (P : Grp G) (p : G × G) : Bool :=
  decide (∀ r : Fin 3, ∀ c : Fin 4, plaq P (seam P p.1 p.2) r c = P.e)

/-- Census on the `3 × 4` torus: 18 of the 36 S3 seam pairs are flat. -/
theorem s3_seam_flat_count : ((pairs 6).filter (seamFlat34 s3)).length = 18 := by decide

/-- Census on the `3 × 4` torus: 40 of the 64 Q8 seam pairs are flat. -/
theorem q8_seam_flat_count : ((pairs 8).filter (seamFlat34 q8)).length = 40 := by decide

theorem s3_seam_nonflat_count :
    ((pairs 6).filter (fun p => !seamFlat34 s3 p)).length = 18 := by decide

theorem q8_seam_nonflat_count :
    ((pairs 8).filter (fun p => !seamFlat34 q8 p)).length = 24 := by decide

/-- Of the 58 flat seam pairs, exactly 2 (one per group) are the pair `(e, e)`. This count
does not test gauge triviality itself; `s3_seam_gauge_trivial_iff` and
`q8_seam_gauge_trivial_iff` state that `(e, e)` is the only gauge-trivial seam pair. -/
theorem seam_trivial_count :
    ((pairs 6).filter (fun p => seamFlat34 s3 p && decide (p = (0, 0)))).length +
      ((pairs 8).filter (fun p => seamFlat34 q8 p && decide (p = (0, 0)))).length = 2 := by
  decide

/-- On the `3 × 4` torus the S3 seam is gauge-trivial exactly at `(e, e)`. -/
theorem s3_seam_gauge_trivial_iff (a b : Fin 6) :
    GaugeTrivial s3 (seam (L := 3) (M := 4) s3 a b) ↔ a = 0 ∧ b = 0 :=
  seam_gauge_trivial_iff s3 (by decide) (by decide) a b

/-- On the `3 × 4` torus the Q8 seam is gauge-trivial exactly at `(e, e)`. -/
theorem q8_seam_gauge_trivial_iff (a b : Fin 8) :
    GaugeTrivial q8 (seam (L := 3) (M := 4) q8 a b) ↔ a = 0 ∧ b = 0 :=
  seam_gauge_trivial_iff q8 (by decide) (by decide) a b

/-- The two-element group `Bool` under `xor`. -/
def z2 : Grp Bool where
  op := xor
  e := false
  inv := id
  assoc := by decide
  e_op := by decide
  op_e := by decide
  op_inv := by decide
  inv_op := by decide

/-- The sign of S3 (`true` for the three transpositions), a supplied readout. -/
def s3sign : Hom s3 z2 where
  f a := decide (3 ≤ a.val)
  map_op := by decide

/-- On the S3 seam with `a = s`, `b = sr`, every plaquette has even sign. -/
theorem s3_seam_sign_blind {L M : Nat} (r : Fin L) (c : Fin M) :
    s3sign.f (plaq s3 (seam s3 3 4) r c) = false :=
  abelian_readout_blind_seam s3sign (by decide) 3 4 r c

/-- Yet that seam connection is not flat on the `3 × 4` torus. -/
theorem s3_seam_not_flat : plaq s3 (seam (L := 3) (M := 4) s3 3 4) 2 3 ≠ s3.e := by decide

/-- Its corner holonomy is the 3-cycle `r2`. -/
theorem s3_seam_corner_three_cycle : plaq s3 (seam (L := 3) (M := 4) s3 3 4) 2 3 = 2 := by
  decide

/-- The identity readout of S3 (not commutative) sees the corner. -/
def s3id : Hom s3 s3 where
  f a := a
  map_op _ _ := rfl

theorem identity_readout_sees_seam : s3id.f (plaq s3 (seam (L := 3) (M := 4) s3 3 4) 2 3) ≠ s3.e := by
  decide

/-- The `pois_09` case: `4 × 4` torus, S3, link `(1,1) → (1,2)` is `r`, all else `e`. -/
def pois09 : Conn (Fin 6) 4 4 where
  H r c := if r.val = 1 ∧ c.val = 1 then 1 else 0
  V _ _ := 0

theorem pois09_sign_blind : ∀ r c, s3sign.f (plaq s3 pois09 r c) = false := by decide

theorem pois09_not_flat : plaq s3 pois09 0 1 = 1 := by decide

/-- Exactly two of the 16 plaquettes of `pois_09` are not flat. -/
theorem pois09_two_nonflat :
    ((List.finRange 4).flatMap (fun r => (List.finRange 4).map (fun c => plaq s3 pois09 r c))
      ).countP (fun x => x != 0) = 2 := by
  decide

/-- No readout into a commutative group record decides flatness of the S3 seam corner on the
`3 × 4` torus: at `a = s`, `b = sr` the readout returns the identity, the holonomy does not. -/
theorem abelian_readout_not_decides_s3 {K : Type} {Q : Grp K} (φ : Hom s3 Q)
    (hc : ∀ x y : K, Q.op x y = Q.op y x) :
    ¬ ∀ a b : Fin 6, (φ.f (plaq s3 (seam (L := 3) (M := 4) s3 a b) 2 3) = Q.e ↔
      plaq s3 (seam (L := 3) (M := 4) s3 a b) 2 3 = s3.e) := by
  intro h
  exact s3_seam_not_flat ((h 3 4).1 (abelian_readout_blind_seam φ hc 3 4 2 3))

/-- A closed word `s r e d` with `d = (s r)⁻¹ = sr2`. -/
theorem s3_word_closes : prod s3 [3, 1, 0, 5] = s3.e := by decide

/-- The same word in reverse order has product `r`, not `e`. -/
theorem s3_reversed_word_is_r : prod s3 [3, 1, 0, 5].reverse = 1 := by decide

/-! ### Countermodels for hypotheses -/

/-- At `L = 0` the noncommuting S3 pair `s, r` gives a flat seam. -/
theorem seam_empty_flat :
    (∀ r c, plaq s3 (seam (L := 0) (M := 4) s3 3 1) r c = s3.e) ∧ s3.op 3 1 ≠ s3.op 1 3 :=
  ⟨fun r _ => r.elim0, by decide⟩

/-- At `L = 0` the seam with `a = s ≠ e` is gauge-trivial. -/
theorem seam_empty_gauge_trivial :
    GaugeTrivial s3 (seam (L := 0) (M := 4) s3 3 1) ∧ (3 : Fin 6) ≠ s3.e :=
  ⟨⟨fun _ _ => 0, fun r _ => r.elim0⟩, by decide⟩

/-- At `M = 0` the noncommuting S3 pair `s, r` gives a flat seam. -/
theorem seam_empty_flat_cols :
    (∀ r c, plaq s3 (seam (L := 3) (M := 0) s3 3 1) r c = s3.e) ∧ s3.op 3 1 ≠ s3.op 1 3 :=
  ⟨fun _ c => c.elim0, by decide⟩

/-- At `M = 0` the seam with `a = s ≠ e` is gauge-trivial. -/
theorem seam_empty_gauge_trivial_cols :
    GaugeTrivial s3 (seam (L := 3) (M := 0) s3 3 1) ∧ (3 : Fin 6) ≠ s3.e :=
  ⟨⟨fun _ _ => 0, fun _ c => c.elim0⟩, by decide⟩

/-- On an open path the gauge does not act by conjugation. -/
theorem open_path_not_conj :
    pathHol s3 (gauge s3 (fun v : Bool => if v then 1 else 0) (fun _ _ => 0)) [false, true] ≠
      s3.op (s3.op 0 (pathHol s3 (fun _ _ => (0 : Fin 6)) [false, true])) (s3.inv 0) := by
  decide

/-- Without antisymmetry the reversed path need not have the inverse product. -/
theorem nonantisymmetric_reverse :
    pathHol s3 (fun _ _ : Bool => (1 : Fin 6)) [false, true].reverse ≠
      s3.inv (pathHol s3 (fun _ _ : Bool => (1 : Fin 6)) [false, true]) := by
  decide

/-! ### The `base_02` skip witness (open `4 × 5` lattice, S3) -/

/-- Links of an open lattice with `L+1` rows and `M+1` columns of vertices. -/
structure OpenConn (G : Type) (L M : Nat) where
  H : Fin (L + 1) → Fin M → G
  V : Fin L → Fin (M + 1) → G

def openLinks {L M : Nat} (C : OpenConn G L M) (r : Fin L) (c : Fin M) : List G :=
  [C.V r c.castSucc, C.H r.succ c, P.inv (C.V r c.succ), P.inv (C.H r.castSucc c)]

def tab {m n : Nat} (t : List (List Nat)) (r : Fin m) (c : Fin n) : Fin 6 :=
  ⟨((t.getD r.val []).getD c.val 0) % 6, Nat.mod_lt _ (by decide)⟩

/-- The links of case `base_02_s3`, read from its directed edge list. -/
def base02 : OpenConn (Fin 6) 3 4 where
  H := tab [[2, 5, 3, 5], [5, 1, 5, 5], [2, 5, 1, 3], [5, 3, 1, 1]]
  V := tab [[0, 3, 0, 1, 2], [2, 4, 1, 3, 5], [2, 5, 3, 4, 0]]

/-- A tree gauge for `base_02`: `g(0,0) = e`, `g(v) = g(u) U(u v)` along row 0 and down
each column. -/
def base02Gauge : Fin 4 → Fin 5 → Fin 6 :=
  tab [[0, 2, 4, 1, 3], [0, 5, 4, 2, 4], [2, 1, 3, 5, 2], [1, 3, 0, 1, 2]]

/-- The gauge makes every link of `base_02` the identity. -/
theorem base02_gauge_trivial :
    (∀ r c, s3.op (s3.op (base02Gauge r c.castSucc) (base02.H r c))
        (s3.inv (base02Gauge r c.succ)) = 0) ∧
      (∀ r c, s3.op (s3.op (base02Gauge r.castSucc c) (base02.V r c))
        (s3.inv (base02Gauge r.succ c)) = 0) := by
  decide

/-- All 12 plaquettes of `base_02` are flat. -/
theorem base02_flat : ∀ r c, prod s3 (openLinks s3 base02 r c) = 0 := by decide

/-- No plaquette of `base_02` has four identity links, so none can be skipped. -/
theorem base02_no_skippable : ∀ r c, ∃ x ∈ openLinks s3 base02 r c, x ≠ 0 := by decide

/-- 28 of the 31 links of `base_02` are not the identity. -/
theorem base02_nonidentity_links :
    ((List.finRange 4).flatMap (fun r => (List.finRange 4).map (fun c => base02.H r c))
      ++ (List.finRange 3).flatMap (fun r => (List.finRange 5).map (fun c => base02.V r c))
      ).countP (fun x => x != 0) = 28 := by
  decide

end ProjectionObstruction.Curvature.GroupPlaquetteHolonomy
