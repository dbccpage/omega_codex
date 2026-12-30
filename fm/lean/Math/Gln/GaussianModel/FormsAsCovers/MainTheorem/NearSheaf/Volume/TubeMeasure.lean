import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Volume.CoverPlaces
import Gln.GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.Main
import Gln.GaussianModel.FormsAsCovers.Cover.Model.LocalAffineness

namespace FormsAsCovers.Summit.Near.Volume
open Filter Topology Grand Grand.Limit NumberField FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tube
open FormsAsCovers.Graph (IsDivisor IsAffine IsGauss deg cl Made)
open FormsAsCovers.Graph.Covered (CoverPlaces pair pole)
open FormsAsCovers.Graph.Covered.Seen
open FormsAsCovers.Near.Cross (square isWeight_turn)
open FormsAsCovers.Tests.Cusp (IsTame weight)
open scoped Matrix.Norms.Operator

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {P : Type} {S : Set P} {τ : P → ℝ → ℝ}
  {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {ρ : ℝ → ℝ} {f : Lattices n N → ℝ}

theorem part_nonneg {Λ ι L k} [PseudoMetricSpace Λ] {Y : Space P} {A : Atlas Y k Λ ι L} (B : A.Net) (l x) : 0 ≤ B.part l x :=
  mul_nonneg (B.mem l x).1 ((Finset.prod_nonneg fun j _ => sub_nonneg.2 (B.mem j x).2).trans_eq (Finset.prod_apply x _ (1 - B.bump ·)).symm)

variable (f) in
def Lives : Prop := ∃ x : frames n, ∀ᶠ a in 𝓝 1, ∀ g : GL (Fin n) ℝ, g.1 = a → (g, 1) ∈ frames n → 0 < f (span N (x.1 * (g, 1)))

theorem lives_square (tame : IsTame N φ) (l : LocallyLipschitz ρ) (k : HasCompactSupport ρ) (nn : ∀ t, 0 ≤ ρ t) {g} (ne : φ g ≠ 0) (pos : 0 < ρ (-RamanujanBound.Change.detPos g)) :
    Lives (square N φ ρ) := by
  obtain ⟨x, m, e, ne⟩ := tame.exists_ne ne
  use ⟨x, m⟩
  obtain ⟨C, lip⟩ := (isWeight_turn tame l k (Cusp.value N φ (span N x))⁻¹).frames x m
  have small : ∀ᶠ a : Matrix (Fin n) (Fin n) ℝ in 𝓝 1, C * ‖1 - a‖ < ρ (-RamanujanBound.Change.detPos g) :=
    (show Continuous fun a : Matrix (Fin n) (Fin n) ℝ => C * ‖1 - a‖ by fun_prop).continuousAt.eventually_lt_const (by simpa)
  filter_upwards [small, eventually_norm_sub_lt 1 (by norm_num : (0 : ℝ) < 2⁻¹)] with _ a b y eq lin
  subst eq
  have := lip 1 y (one_mem _) lin (by simp) b.le
  rw [Prod.mk_one_one, mul_one, weight, mul_right_comm, inv_mul_cancel₀ ne, one_mul, Complex.ofReal_re, e, Units.val_one] at this
  refine (mul_nonneg (nn _) (Complex.normSq_nonneg _)).lt_of_ne' fun z => a.not_ge ?_
  obtain z | z := (mul_eq_zero.1 z).imp_right Complex.normSq_eq_zero.1 <;> simpa [weight, z] using this

section
variable [Divisors P] {c : P → Chain n} (K : Charts S c τ N)

theorem smooth_square (tame : IsTame N φ) (l : LocallyLipschitz ρ) (k : HasCompactSupport ρ) : square N φ ρ ∈ K.atlas.smooth := by
  obtain ⟨r, pos, sub⟩ := k.isCompact.isBounded.subset_closedBall_lt 0 0
  let b : ContDiffBump (0 : ℝ) := ⟨r, r + 1, pos, by simp⟩
  have s (c) := mul_mem ((isWeight_turn tame l k c).smooth K) ((isWeight_turn tame (b.contDiff (n := 1)).locallyLipschitz b.hasCompactSupport c).smooth K)
  convert add_mem (s 1) (s .I) using 1; ext z
  by_cases e : ρ (spot z) = 0; · simp [square, weight, e]
  simp [square, weight, b.one_of_mem_closedBall (sub (subset_tsupport _ e)), Complex.normSq_apply]; ring

omit [NeZero N] in
theorem exists_near (o x) : ∃ h, ∀ ε > 0, ∃ V ∈ 𝓝 x, ∃ g, Flat.Near (fun p : P => view (c p) h) ε
    (Subtype.val '' {p | 0 < (K.patch o).e p ∧ (K.patch o).label p ∈ V}) g ∧ ∀ p : S, Flat.seen (view (c p) h) (g p) = K.sees o p := by
  obtain ⟨A, near⟩ := K.exists_centre o x
  refine ⟨Frame.toGL (o.1 * (A, 1)), fun ε pos => ?_⟩
  have : ∀ᶠ g : GL (Fin n) ℝ in 𝓝 1, dist (columns g.1) Flat.std ≤ ε :=
    (Continuous.dist (f := fun g : GL (Fin n) ℝ => columns g.1) Units.continuous_val.matrix_transpose continuous_const).continuousAt.eventually_le_const
      (by simpa [columns_one])
  obtain ⟨g, e⟩ : ∃ g : P → Flat.Label n, ∀ p : S, g p = columns (A⁻¹ * Flat.frame ((K.patch o).label p)).1 :=
    ⟨_, Subtype.val_injective.extend_apply (fun p => columns (A⁻¹ * Flat.frame ((K.patch o).label p)).1) 0⟩
  have s (p : S) : Flat.seen (view (c p) (Frame.toGL (o.1 * (A, 1)))) (g p) = K.sees o p := by
    rw [view_toGL, e, seen_eq, frame_columns, look_look]; simp [Charts.sees, Charts.basis, move, mul_assoc]
  exact ⟨_, near _ this, g, ⟨by rintro _ ⟨p, m, rfl⟩; exact e p ▸ m.2 p m.1 rfl, by rintro _ ⟨p, m, rfl⟩; exact s p ▸ (K.isChart o).stays m.1⟩, s⟩

theorem exists_concave (o x) :
    ∃ V ∈ 𝓝 x, (space S).ConvexOn {p | K.point o p ∈ K.core o ∧ 0 < (K.patch o).e p ∧ (K.patch o).label p ∈ V} (-(K.patch o).e) := by
  obtain ⟨h, near⟩ := exists_near K o x
  have U := isUnits_view K.units h
  obtain ⟨ε, a, b, pos⟩ := ((U.concave_stop (t := 1) one_ne_zero).and ((U.convex_age (t := 1) one_ne_zero).and self_mem_nhdsWithin)).exists
  obtain ⟨V, v, g, near, s⟩ := near ε pos
  obtain ⟨⟨A, cA, eA⟩, B, cB, eB⟩ := And.intro (a _ _ near) (b _ _ near)
  refine ⟨V, v, _, ⟨_, (cA.add cB).add (K.units.isConvex_zp₂ N), rfl⟩, fun p m => ?_⟩
  have e : (K.patch o).e p = duration (K.sees o p) - _ := (K.of_core m.2.1 m.1).1
  simp only [Pi.neg_apply, Function.comp_apply, ← eA ⟨p, m.2, rfl⟩, ← eB ⟨p, m.2, rfl⟩, s, e, view_zParameter]; ring

end

variable [CoverPlaces n P] (K : Charts S (fun p => (pair p).chain) τ N)

omit [NeZero N] in
theorem exists_affine [IsGauss (Fld n)] (o x) : ∃ V ∈ 𝓝 x, IsAffine (Subtype.val '' {p | 0 < (K.patch o).e p ∧ (K.patch o).label p ∈ V}) := by
  obtain ⟨h, near⟩ := exists_near K o x
  obtain ⟨ε, a, pos⟩ := ((FormsAsCovers.Graph.Covered.isAffine_near (P := P) h).and self_mem_nhdsWithin).exists
  obtain ⟨V, v, g, near, -⟩ := near ε pos
  exact ⟨V, v, a _ _ near⟩

omit [NeZero n] in
theorem exists_deg_pos {D : P → ℝ} (d : IsDivisor D) (nn : 0 ≤ D) (h : ∃ᶠ p in horizontal P, 0 < D p) :
    ∃ H : P → ℝ, IsConvex H ∧ 0 < deg (cl D * cl pole * cl H ^ (2 * (frank n - 1))) := by
  by_contra! zero
  refine h ((@FormsAsCovers.Graph.almost_nonpos _ P (fibreMeets P) D fun H q ε pos => ⟨D, d, nn, fun _ => le_rfl, le_trans ?_ pos.le⟩).mono fun _ => LE.le.not_gt)
  refine le_trans ?_ (zero _ (.sum (s := .univ) fun i _ => (q i).convex))
  change deg (cl pole * (cl D * ∏ i, cl (H i))) ≤ _
  rw [mul_left_comm, ← mul_assoc]
  simpa only [Fintype.card_fin, LinearMap.comp_apply, LinearMap.mulLeft_apply] using FormsAsCovers.Graph.prod_le_pow (deg ∘ₗ .mulLeft ℝ (cl D * cl pole))
    (fun x m => by simpa [mul_assoc] using (m.cons FormsAsCovers.Graph.Covered.convex_pole).nonneg d nn) fun i => (q i).convex

theorem exists_label (all : ∀ p, pole p = 0 → p ∈ S) (Y : Shtukas n) (h : HasNumbers P Y.numbers) (s : f ∈ K.atlas.smooth) (lives : Lives f) :
    ∃ l y, 0 < K.atlas.weight (K.net.chart l) (K.net.part l * f) y ∧
      ∀ V ∈ 𝓝 y, ∃ᶠ p in horizontal P, ∃ m, 0 < (K.patch (K.net.chart l)).e ⟨p, m⟩ ∧ (K.patch (K.net.chart l)).label ⟨p, m⟩ ∈ V := by
  obtain ⟨x, near⟩ := lives
  by_contra! zero
  have null (l) : ∀ᶠ p in horizontal P, ∀ m, 0 < (K.patch (K.net.chart l)).e ⟨p, m⟩ →
      ¬0 < K.atlas.weight (K.net.chart l) (K.net.part l * f) ((K.patch (K.net.chart l)).label ⟨p, m⟩) := by
    choose! V v loc using zero l
    obtain ⟨t, sub, count, cov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := {y | 0 < K.atlas.weight (K.net.chart l) (K.net.part l * f) y})
      fun y w => nhdsWithin_le_nhds (v y w)
    filter_upwards [(eventually_countable_ball (l := horizontal P) count).2 fun y m => loc y (sub m)] with p k m e w
    obtain ⟨y, a, b⟩ := Set.mem_iUnion₂.1 (cov w)
    exact k y a m e b
  have lim : Tendsto (fun g : Flat.Label n => (Flat.frame g).1) (𝓝 Flat.std) (𝓝 1) :=
    (Charts.continuous_columns.tendsto' _ _ (by rw [← columns_one]; rfl)).congr' ((Flat.eventually_dist n (r := 8⁻¹)).mono fun _ d => (Flat.val_frame d).symm)
  obtain ⟨p, ⟨g, ⟨near, small⟩, st, acc⟩, z, zp, null⟩ := ((frequently_tube (N := N) Y h x.2 (lim.eventually (near.and (eventually_norm_sub_lt 1 K.pos)))).and_eventually
    (horizontal_pole.and ((eventually_horizontal_chainWeight_eq_zero N).and (eventually_countable_forall.2 null)))).exists
  rw [view_toGL, seen_eq, look_look] at st acc
  obtain ⟨fr, eq⟩ := (K.isChart x).core (p := ⟨p, all p z⟩) small.le st acc (by simpa [zp] using st.duration_pos)
  have e : 0 < (K.patch x).e ⟨p, all p z⟩ := by simpa [eq, zp] using st.duration_pos
  obtain ⟨_, sum⟩ := K.net.exists_sum x
  obtain ⟨l, -, (ne : K.net.part l (K.point x _) ≠ 0)⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum _ e).1.trans_ne one_ne_zero)
  obtain ⟨le, (same : K.point _ _ = K.point _ _)⟩ := K.atlas.le e (K.net.core l (left_ne_zero_of_mul ne))
  refine null l _ (e.trans_le le) (lt_of_lt_of_eq ?_ ((Atlas.weight_eq (A := K.atlas) (K.net.part_smooth l s) (e.trans_le le)).trans (congrArg _ same)).symm)
  exact mul_pos ((part_nonneg ..).lt_of_ne' ne) (near _ (congrArg _ fr) ((K.isChart x).linear e))

end FormsAsCovers.Summit.Near.Volume
