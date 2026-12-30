import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GenericFibre.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SymmetricTower
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Volume.IntersectionNumbers

noncomputable section
namespace FormsAsCovers.Blur.Bridge
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open Submodule (span)
open Grand.Volume (vol)
open Toric (points seg)
open scoped Pointwise

variable {K F J E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] {D d : ℕ} {Y : Numbers E D} {U : Ultrafilter J} {Q : Val E → ℝ} {ε : ℝ}
  (B : Bases K F Y U)

omit [Module ℚ E] in
theorem seg_eq (φ : E) (G : Val E) : seg φ G = max (G φ) 0 := by simp [seg, max_comm]

theorem excess_scalar_le {c : F} (h : IsScalar c) {P : Set F} (f : P.Finite) (b : F) (μ) :
    excess K μ (tens {c * b} P) (tens {b} P) ≤ excess K μ ((c * ·) '' P) P := by
  refine le_trans (le_of_eq ?_) ((excess_lmul (ev b) ..).trans (excess_image_oddEmbedding (f.image _) f).le)
  simp only [tens_eq, image2_singleton_left, image_image, map_mul, h.ev_eq, h.odd_eq_self, mul_assoc, (h.commute (ev b)).left_comm]

theorem eventually_shift (q : IsPolytope Q) {φ : E} (l : vol Y (seg φ + Q) - vol Y Q < ε) :
    ∀ᶠ j in U, excess K (B.κ j) ((B.x φ * ·) '' B.pad Q j) (B.pad Q j) ≤ ε := by
  refine eventually_excess_of_dimLe B.κ_pos (B.stable q) (fun Λ p η z => ?_) l
  filter_upwards [(B.stable (Q := seg φ + Q) (by fun_prop)).dimLe Λ p η z, B.mem_grid φ] with j h g
  have sub : B.pad Q j ∪ (B.x φ * ·) '' B.pad Q j ⊆ padOf B.x (B.grid j) (B.base j) (seg φ + Q) := union_subset
    (fun z m => by simpa using B.mul_mem (Q := seg φ + Q) (zero_mem _) m fun G => by simp [seg_eq]) (image_subset_iff.2 fun z m => B.mul_mem g m fun G => by simp [seg_eq])
  exact le_trans (by gcongr) h

theorem tendsto_shift {b : ℕ → F} (h : Tendsto (fun k => {b k}) atTop B.narrow) (φ : E) : Tendsto (fun k : ℕ => {B.x ((k : ℚ)⁻¹ • φ) * b k}) atTop B.narrow := by
  rw [← tendsto_add_atTop_iff_nat 1, B.tendsto_narrow] at h ⊢
  intro Q q ε p
  filter_upwards [h Q q _ (half_pos p), (tendsto_vol_add Y q (H := seg φ) (by fun_prop)).eventually_lt_const (lt_add_of_pos_left _ (half_pos p))] with k a l
  have e : seg (((k + 1 : ℕ) : ℚ)⁻¹ • φ) = ((k : ℚ) + 1)⁻¹ • seg φ := funext fun G => by
    rw [Pi.smul_apply, seg_eq, seg_eq, Val.map_rat, Rat.smul_def, mul_max_of_nonneg _ _ (by positivity)]; simp
  refine ⟨finite_singleton _, ?_⟩
  filter_upwards [a.2, eventually_shift B q (ε := ε / 2) (by rw [e, add_comm]; linarith)] with j x y
  exact (excess_triangle ..).trans ((add_le_add ((excess_scalar_le (B.scalar _) (B.finite_pad ..) ..).trans y) x).trans (add_halves ε).le)

theorem tendsto_narrow_union {S S' : ℕ → Set F} (h : Tendsto S atTop B.narrow) (k : Tendsto S' atTop B.narrow) : Tendsto (fun i => S i ∪ S' i) atTop B.narrow := by
  rw [B.tendsto_narrow] at *
  refine fun Q q ε p => ((h Q q _ (half_pos p)).and (k Q q _ (half_pos p))).mono fun i ⟨a, b⟩ => ⟨a.1.union b.1, (a.2.and b.2).mono fun j l => ?_⟩
  rw [union_tens]; exact (excess_union ..).trans (by linarith [l.1, l.2])

theorem vol_seg_le {ζ ζ' φ : E} (h : ∀ P, IsPolytope P → ∀ t : ℕ, vol Y (P + (t : ℝ) • Lower.cube ![ζ, ζ']) = vol Y P) (m : φ ∈ span ℚ {ζ, ζ'}) (q : IsPolytope Q) :
    vol Y (seg φ + Q) ≤ vol Y Q := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 m
  have this {χ} (l : ∀ G, seg χ G ≤ Lower.cube ![ζ, ζ'] G) (a : ℚ) {Q} (q : IsPolytope Q) : vol Y (seg (a • χ) + Q) ≤ vol Y Q := by
    wlog z : 0 ≤ a generalizing a
    · refine le_of_eq_of_le ?_ (this (-a) (by linarith))
      rw [vol, vol, Chow.of_add (IsPolytope.toric (by fun_prop)) q.toric, Chow.of_add (IsPolytope.toric (by fun_prop)) q.toric, neg_smul, Blur.Volume.of_seg_neg]
    refine (Lower.vol_mono _ (by fun_prop) (q.add ((Lower.isPolytope_cube _).natCast_smul _)) fun G => ?_).trans (h Q q ⌈a⌉₊).le
    have := mul_le_mul (show (a : ℝ) ≤ ⌈a⌉₊ from mod_cast Nat.le_ceil a) (l G) (by simp [seg_eq]) (by simp)
    rw [seg_eq, mul_max_of_nonneg _ _ (by positivity), mul_zero] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, seg_eq, Val.map_rat]; linarith
  refine le_trans (Lower.vol_mono _ (by fun_prop) (by fun_prop) fun G => ?_) ((this (χ := ζ) (by simp [Lower.cube, seg_eq]) a (by fun_prop)).trans
    (this (χ := ζ') (by simp [Lower.cube, seg_eq]) b q))
  simp only [Pi.add_apply, seg_eq, G.map_add, ← add_assoc, add_le_add_iff_right]
  exact max_le (add_le_add (le_max_left ..) (le_max_left ..)) (by positivity)

theorem exists_vertices {V : Type} [AddCommGroup V] [Module ℚ V] (f : E →ₗ[ℚ] V) (o : V) (q : IsPolytope Q) (ζ ζ' : E) (M : ℕ) {t : ℚ} (p : 0 < t) (k : ℚ) :
    ∃ S : Finset V, (∀ φ ∈ S, ∃ θ ∈ points Q, ∃ a b : ℚ, k • (o + (t • f θ + (a • f ζ + b • f ζ'))) = φ) ∧
      ∀ ψ ∈ points ((t : ℝ) • Q + (M : ℝ) • Lower.cube ![ζ, ζ']), k • (o + f ψ) ∈ convexHull ℚ (S : Set V) := by
  classical
  have b := (Lower.isPolytope_cube ![ζ, ζ']).natCast_smul M
  obtain ⟨s, x, y⟩ := isPolytope_iff.1 ((q.ratCast_smul p.le).add b)
  let S := s.image fun ψ => k • (o + f ψ)
  have conv := (((convex_convexHull ℚ (S : Set V)).smul_preimage k).translate_preimage_right o).linear_preimage f
  refine ⟨S, Finset.forall_mem_image.2 fun ψ m => ?_, (Toric.points_eq x y).trans_subset <|
    conv.convexHull_subset_iff.2 fun ψ m => subset_convexHull ℚ _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨ψ, m, rfl⟩))⟩
  have line (χ : E) : points (seg χ) ⊆ ℚ ∙ χ :=
    (Toric.points_eq (s := {χ, 0}) (by simp [Toric.mem_points, seg, Pi.le_def]) (by simpa [seg] using fun G : Val _ => le_total 0 (G χ))).trans_subset
      (convexHull_min (by simp [insert_subset_iff]) (Submodule.convex _))
  have e : (M : ℝ) • Lower.cube ![ζ, ζ'] = seg ((M : ℚ) • ζ) + seg ((M : ℚ) • ζ') := funext fun G => by
    simp only [Pi.add_apply, seg, Val.map_rat]; simp [Lower.cube, seg, mul_add, mul_max_of_nonneg]
  replace x : ψ ∈ points _ := x ψ m
  rw [Toric.points_add (q.ratCast_smul p.le) b, Grand.Volume.points_smul p, e, Toric.points_add (by fun_prop) (by fun_prop)] at x
  obtain ⟨_, ⟨θ, mθ, rfl⟩, _, ⟨u, mu, w, mw, rfl⟩, rfl⟩ := x
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (line _ mu)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (line _ mw)
  exact ⟨θ, mθ, a * M, b * M, by simp only [f.map_add, f.map_smul, mul_smul]⟩

theorem exists_large [Serves K F] {X : Tower K F late Unit d} {H : Polar Unit d Y} [NeZero d] {x Narrow Γ} (h : X.IsMade H x Narrow Γ)
    (mono : ∀ {δ δ' N}, Narrow δ N → δ ≤ δ' → Narrow δ' N) {Z : Set E} (null : ∀ φ ∈ Z, ∀ Q, IsPolytope Q → vol Y (seg φ + Q) ≤ vol Y Q) :
    (∀ t, Pos t → ∀ δ > 0, ∀ᶠ i in late, ∃ C ⊆ X.scalars t, C.Finite ∧ ∃ N, Narrow δ N ∧ X.pad t i = C * N) ∧
    ∃ (J : Type) (U : Ultrafilter J) (X' : Tower K F U Unit d), X'.Above X ∧ X'.v = X.v ∧ X'.scalars = X.scalars ∧
      (∀ γ ∈ Γ, IsAuto K γ → (∀ a, Pos a → γ '' X.scalars a = X.scalars a) → ∀ t s, Tame X' t s → Tame X' t (UltraPower.map late γ s)) ∧ ∀ {a t ε}, Pos a → Pos t → 0 < ε →
      ∃ δ > 0, ∀ N A, Narrow δ N → A.Finite → A ⊆ x '' Z * (X.scalars a * N) → ∀ᶠ i in U, excess K (X'.κ i) (tens A (X'.pad t i)) (od '' X'.pad (a + t) i) ≤ ε := by
  obtain ⟨Θ, J, U, B, f, scalar, rfl, own, small, v, scalars, pad, thin, moved⟩ := h
  have lim {J} {l : Filter J} {N : J → Set F} (h : ∀ δ > 0, ∀ᶠ j in l, Narrow δ (N j)) : Tendsto N l B.narrow :=
    B.tendsto_narrow.2 fun Q q ε p => let ⟨δ, z, k⟩ := small Q q ε p; (h δ z).mono fun _ => k _
  have pads (t) (p : Pos t) (δ) (q : δ > 0) : ∀ᶠ i in late, ∃ C ⊆ X.scalars t, C.Finite ∧ ∃ N, Narrow δ N ∧ X.pad t i = C * N :=
    let ⟨m, l⟩ := exists_nat_one_div_lt q
    (thin m).mono fun i h => (H.exists_pad B Θ p (f i)).imp fun _ k => ⟨scalars ▸ k.1, k.2.1, _, mono h l.le, (pad ..).trans k.2.2⟩
  let X' := H.tower (lim own) scalar
  have terms {a t ε} (p : Pos a) (q : Pos t) (z : 0 < ε) : ∃ δ > 0, ∀ N, Narrow δ N → ∀ C ⊆ X.scalars a, C.Finite →
      ∀ᶠ i in Polar.after U, excess K (X'.κ i) (tens (C * N) (X'.pad t i)) (od '' X'.pad (a + t) i) ≤ ε := by
    by_contra k
    simp only [not_exists, not_and, not_forall (α := Set F), Classical.not_imp (a := Narrow _ _)] at k
    choose! N a' b using k
    obtain ⟨δ, pos, h⟩ := (eventually_mem_nhdsWithin.and ((lim (l := 𝓝[>] 0) (N := N) fun δ p =>
      mem_of_superset (Ioo_mem_nhdsGT p) fun η m => mono (a' η m.1) m.2.le).eventually (H.eventually_terms (lim own) scalar p q z))).exists
    obtain ⟨C, n⟩ := b δ pos
    exact n (scalars ▸ h C)
  refine ⟨pads, _, _, X', ⟨fun p t ε q z => ?_, fun _ => scalars ▸ subset_rfl⟩, v.symm, scalars.symm, ?_, fun {a t ε} p q z => ?_⟩
  · obtain ⟨δ, pos, h⟩ := terms p q z
    exact (pads _ p δ pos).mono fun i ⟨C, s, f, N, n, e⟩ => e ▸ h N n C s f
  · rintro γ m auto perm a _ ⟨s, rfl, h⟩
    have above := H.above (lim own) scalar auto one_pos (by simpa only [one_smul, scalars] using perm) (lim (moved γ m))
    refine ⟨_, (UltraPower.map_mk ..).symm, fun t ε p z => (h p (ε := ε / 5) (by positivity)).mono fun i k => ?_⟩
    have row {J} {U : Ultrafilter J} (X : Tower K F U Unit d) (t i) : X.row (fun _ : Unit => 1) (fun _ => t) i = od '' X.pad t i := (iUnion_const _).trans (one_tens ..)
    replace k : ∀ᶠ j in Polar.after U, Close K (ε / 4) (X'.κ j * (ε / 4)) (tens {γ (s i)} (γ '' X'.pad t j))
        ((X'.map auto one_pos).row (fun _ : Unit => 1) (fun _ => (fun _ : Unit => a) + t) j) := k.mono fun j l => .of_excess (by simp) <| by
      rw [← auto.excess_eq, image_tens, image_singleton, image_comm (map_oddEmbedding γ)] at l
      rw [row]; simpa only [Tower.map, one_smul] using l.trans_lt (show ε / 5 < ε / 4 by linarith)
    refine (above.close (s := γ (s i)) (g := fun _ : Unit => 1) (a := fun _ : Unit => (fun _ : Unit => a) + t) (t := t) (δ := ε / 4) (r := ε / 4) (ε := ε / 4) (by positivity)
      (by simpa only [Tower.map, one_smul] using k) (by positivity)).mono fun j ⟨_, y, n, l⟩ => ?_
    rw [row, show X'.v / (X'.map auto one_pos).v = 1 by simp [Tower.map, X'.v_pos.ne']] at l
    exact (excess_le (by positivity) l).trans (by linarith)
  obtain ⟨δ, pos, h⟩ := terms p q (half_pos z)
  refine ⟨δ, pos, fun N A n fin sub => ?_⟩
  have : ∀ s ∈ A, ∃ φ ∈ Z, ∃ c ∈ X.scalars a, ∃ b ∈ N, B.x φ * (c * b) = s := fun s m => by
    obtain ⟨_, ⟨φ, x, rfl⟩, _, ⟨c, y, b, w, rfl⟩, e⟩ := sub m; exact ⟨φ, x, c, y, b, w, e⟩
  choose! φ mφ c mc b mb eq using this
  replace h := h N n (c '' A) (image_subset_iff.2 mc) (fin.image _)
  lift A to Finset F using fin
  obtain ⟨η, e, small⟩ := exists_pos_mul_lt (half_pos z) A.card
  have this (s) (m : s ∈ A) : ∀ᶠ i in Polar.after U, excess K (X'.κ i) ((B.x (φ s) * ·) '' X'.pad t i) (X'.pad t i) ≤ η :=
    Polar.eventually_after <| .of_forall fun k => (eventually_shift B (H.isPolytope q.le k) (φ := φ s) (ε := η)
      (by linarith [null _ (mφ s m) _ (H.isPolytope q.le k)])).mono fun j l => by
        rw [← (scalar t).excess_eq] at l
        simpa only [X', Polar.tower, Polar.pad, ite_eq_left q, image_image, ((scalar t).commute (B.x (φ s))).left_comm] using l
  filter_upwards [h, A.eventually_all.2 this] with i x y
  refine (excess_triangle ..).trans ((add_le_add ?_ x).trans (add_halves ε).le)
  rw [tens_eq (A : Set F), ← iUnion_image_left]
  refine (excess_biUnion A ..).trans ((Finset.sum_le_card_nsmul _ _ η fun s m => ?_).trans (by simpa using small.le))
  exact (excess_mono le_rfl (by simp [eq s m, tens_eq]) (tens_mono (singleton_subset_iff.2 (mul_mem_mul (mem_image_of_mem c m) (mb s m))) subset_rfl)).trans
    ((excess_scalar_le (B.scalar _) (X'.finite ..) (c s * b s) _).trans (y s m))

end FormsAsCovers.Blur.Bridge
