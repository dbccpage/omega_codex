import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.MaximumPrinciple
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.GenericCorners
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.DominatingBalls

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set
open MvPolynomial (aeval)
open Roots (log unity)
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {m : ℕ} (v : Vertex m) {K : Set (Pt (m + 1))} {z : Pt (m + 1)} {F : MvPolynomial (Option (Fin 2 × Fin m)) ℤ}

theorem nnnorm_sub_rev' (a b : ℂ_[ℓ]) : ‖a - b‖₊ = ‖b - a‖₊ := NNReal.eq (norm_sub_rev a b)

theorem max_near {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b : E} {r} (h : ‖a - b‖₊ ≤ r) : max r ‖a‖₊ = max r ‖b‖₊ :=
  eq_of_forall_ge_iff fun _ => by simp only [max_le_iff]; exact and_congr_right fun l => nn_le_iff (h.trans l)

theorem bounded_single (h : log z.base ≠ 0) : Bounded {z} :=
  ⟨‖z.entry‖, by simp [pi_norm_lt_iff, Roots.norm_lt_one], _, norm_pos_iff.2 h, by simp⟩

theorem mem_piece : z ∈ v.piece F 0 ↔ log z.base ≠ 0 ∧ (∀ j, ‖v.coord j z‖₊ = 1) ∧ 1 ≤ ‖aeval (v.coord · z) F‖₊ := by
  simp only [Vertex.piece, neg_zero, negPower_zero, Icc_self, mem_singleton_iff, mem_ofPred]

theorem piece_dvd {G} (h : F ∣ G) : v.piece G 0 ⊆ v.piece F 0 := fun z m => by
  rw [mem_piece] at *; exact ⟨m.1, m.2.1, unit_of_dvd h (fun j => (m.2.1 j).le) m.2.2⟩

theorem generic_basis : v.generic.HasBasis Prim (v.piece · 0) :=
  hasBasis_biInf_principal' (fun F a G b => ⟨_, Prim.mul a b, piece_dvd v (dvd_mul_right ..), piece_dvd v (dvd_mul_left ..)⟩) ⟨1, by simp⟩

theorem piece_poly (h : z ∈ v.piece F 0) : z ∈ poly (axes v 1) := (mem_poly v).2 fun k => by
  rw [mem_piece] at h
  have : ∀ i, ‖z.form k (v.row k i)‖₊ = ‖z.form k (v.row k 0)‖₊ := Fin.cases rfl fun i => by
    simp only [nn_row v h.1]; exact eq_of_div_eq_one (nnnorm_div (α := ℂ_[ℓ]) _ _ ▸ h.2.1 (some (k, i)))
  obtain ⟨U, l, s⟩ := exists_steady (bounded_single h.1)
  obtain ⟨c, p, o⟩ := exists_row (axes v 1) s k
  obtain ⟨i, o⟩ := o z (l rfl)
  exact ⟨nnnorm_pos.1 ((p.trans_le o).trans_eq (this i)), fun i => (this i).le⟩

theorem affine_poly {M} (b : Bounded K) (h : K ⊆ poly M) : Affine M K := fun k => let ⟨_, l, s⟩ := exists_steady b
  (exists_row M s k).imp fun c => .imp_right fun o z m => (o z (l m)).elim (Fin.cases id fun i l => l.trans (by simpa [gap, div_le_one, (h m).1] using (h m).2 (k, i)))

theorem generic_open (h : Affinoid K) : ∃ V ∈ around (K ∩ poly (axes v 1)), ∀ᶠ z in v.generic, z ∈ V → z ∈ K := by
  classical
  obtain ⟨s, d, hd, t, ht, e⟩ := h.out
  have b := h.bounded.subset (inter_subset_left (t := poly (axes v 1)))
  have ab : Above (K ∩ poly (axes v 1)) (‖d ·‖₊) := ⟨1, one_pos, fun z m => (e.le m.1).1⟩
  replace ht : ∀ g ∈ insert 1 t, g ∈ s.polys _ := (Finset.forall_mem_insert ..).2 ⟨one_mem _, ht⟩
  obtain ⟨T, f, plain, cover, -⟩ := exists_cover b ((fine_plain b (affine_poly b inter_subset_right)).and ((Slow.poly hd).above ab))
  have (V) (m : V ∈ T) (g) (i : g ∈ insert 1 t) : ∃ q > 1, ∀ᶠ z in v.generic, z ∈ V → ‖g z‖₊ / ‖d z‖₊ < q → ‖g z‖₊ ≤ ‖d z‖₊ := by
    obtain ⟨-, p, o⟩ := plain V m
    choose u a k using show ∀ j, HasAnalyticLeadingTerm V fun z => drop (place v j z / 1) from fun j =>
      hasAnalyticLeadingTerm₂_drop (by cases j; exacts [(p.bounded.leading_tilt v.centre).mul (.const (toC (scalar v.depth))⁻¹), p.leading _ 0]) 1
    simp only [div_one] at k
    refine (Balls.exists_jump p.bounded card_coords a (analytic_mul₂ ⟨s, .of_polys (ht g i)⟩ (analytic_inv₂ ⟨s, .of_polys hd⟩ o))).imp fun q => .imp_right fun h =>
      mem_iff_ultrafilter.2 fun 𝒰 l => 𝒰.eventually_imp.2 fun m => ((h 𝒰 fun F p => ?_).and m).mono fun z h => by
        simpa only [← div_eq_mul_inv, nnnorm_div, div_le_one (o.pos h.2)] using h.1 h.2
    filter_upwards [m, l ((generic_basis v).mem_of_mem p)] with z m h
    rw [mem_piece] at h
    have k (j) := ((akin_place v h.1 one_pos j).trans (akin_drop one_pos)).trans (akin_toC.2 (k j z m))
    exact (aeval_le F fun j => nnnorm_toC (u j z) ▸ (k j).le_iff.1 (h.2.1 j).le).antisymm
      (((unit_congr F (fun j => (h.2.1 j).le) fun j => (k j).lt (h.2.1 j).le).1 h.2.2).trans (nn_aeval ..).le)
  choose! q o k using this
  refine ⟨_, inter_mem cover (f.eventually_all.2 fun V m => (insert 1 t).eventually_all.2 fun g i => ((Slow.poly (ht g i)).div (.poly hd) ab).lt
    (fun z m => div_le_one_of_le₀ ?_ zero_le) (o V m g i)), (f.eventually_all.2 fun V m => (insert 1 t).eventually_all.2 (k V m)).mono fun z h ⟨⟨V, m, v⟩, l⟩ => ?_⟩
  · obtain rfl | i := Finset.mem_insert.1 i; exacts [by simpa using (e.le m.1).1, (e.le m.1).2 g i]
  · simpa [e] using fun g i => h V m g i v (l V m g i)

theorem aeval_growth {ι : Type} (F : MvPolynomial ι ℤ) : ∀ᶠ N : ℕ in atTop, ∀ r ≥ 1, ∀ t : ι → ℂ_[ℓ], (∀ i, ‖t i‖₊ ≤ r) → ‖aeval t F‖₊ ≤ r ^ N := by
  induction F using MvPolynomial.induction_on with
  | C c => exact .of_forall fun N r l t _ => by simpa using (IsUltrametricDist.nnnorm_intCast_le_one ℂ_[ℓ] c).trans (one_le_pow₀ l)
  | add _ _ a b => filter_upwards [a, b] with N a b r l t h; rw [map_add]; exact nn_add_le (a r l t h) (b r l t h)
  | mul_X _ i a => rw [← map_add_atTop_eq_nat 1]; exact a.mono fun N a r l t h => by simpa [pow_succ] using mul_le_mul' (a r l t h) (h i)

theorem exists_deep (b : Bounded K) (k : ∃ᶠ z in v.generic, z ∈ K) {V} (o : V ∈ around K) : ∃ F, Prim F ∧ ∀ ρ : _ → Pt (m + 1) → ℝ≥0, (∀ j, ρ j ∈ v.monomials F) →
    (∀ z μ, z ∈ v.piece F μ → (∀ j, max 1 (ρ j z) = max 1 ‖v.coord j z‖₊) ∧ ((∀ j, ρ j z < 1) → z ∈ v.piece F 0)) → ∀ q > (0 : ℚ), ∃ z ∈ V ∩ v.piece F 0, ∀ j, ρ j z ≤ pw q := by
  classical
  obtain ⟨F, p, H⟩ := v.exists_corners b (mem_map.1 o)
  obtain ⟨μ, H, (pos : 0 < μ)⟩ := ((H F dvd_rfl).and self_mem_nhdsWithin).exists
  replace pos : (0 : ℝ) < μ := mod_cast pos
  obtain ⟨x, hx, k⟩ := (generic_basis v).frequently_iff.1 k F p
  refine ⟨F, p, fun ρ mono h q q₀ => ?_⟩
  obtain ⟨i, top⟩ := Finite.exists_max (ρ · x)
  obtain l | l := le_total (ρ i x) (pw q); · exact ⟨x, ⟨subset_of_around o k, hx⟩, fun j => (top j).trans l⟩
  have const (q : ℚ) : (fun _ => pw q) ∈ v.monomials F := Submonoid.subset_closure (.inl ⟨q, rfl⟩)
  obtain ⟨T, cover, H⟩ := H _ (fun j z => if j = i then pw q else ρ j z) (fun _ => ρ i) _ rfl fun j =>
    ⟨by by_cases e : j = i <;> simp only [e, ↓reduceIte, const, mono], mono i, _, negPower_pos q, fun z m => by simpa using m.2 i⟩
  obtain ⟨W, t, w⟩ := cover ⟨k, ⟨hx.1, fun j => Icc_subset_Icc (negPower_anti pos.le) (negPower_anti (by linarith)) (hx.2.1 j), (negPower_anti pos.le).trans hx.2.2⟩, fun j => by split; exacts [l, top j]⟩
  obtain ⟨-, sub, ⟨_, -, near⟩, harm, H⟩ := H W t
  let g (j : Option _) (z) := ‖j.elim (aeval (v.coord · z) F) (v.coord · z)‖₊
  have lo (z) (m : z ∈ W) : ∀ j, pw μ ≤ g j z := Option.rec (sub m).1.2.2 fun j => ((sub m).1.2.1 j).1
  have G : ∀ j, Harmonic W fun z => lg (g j z) := fun j => by
    suffices ∃ f ∈ v.monomials F, ∀ z ∈ W, f z = g j z from
      let ⟨f, m, e⟩ := this; (harm f m ⟨_, negPower_pos μ, fun z m => e z m ▸ lo z m j⟩).congr fun z m => by rw [e z m]
    obtain _ | _ | ⟨k, i⟩ := j
    · exact ⟨_, Submonoid.subset_closure (.inr (.inr (.inr rfl))), fun _ _ => rfl⟩
    · exact ⟨_, mul_mem (Submonoid.subset_closure (.inr (.inr (.inl ⟨v.centre, rfl⟩)))) (const (-v.depth)), fun z _ => by simp [g, Vertex.coord, negPower_neg, div_eq_mul_inv]⟩
    · exact ⟨_, Submonoid.subset_closure (.inr (.inl ⟨k, v.row k i.succ, rfl⟩)), fun z m => by simp [g, Vertex.coord, nn_row v (sub m).1.1]⟩
  have big (z) (m : z ∈ W) : pw q ≤ ρ i z := by simpa using (sub m).2 i
  obtain ⟨N, growth, N₀⟩ := ((aeval_growth F).and (eventually_ne_atTop 0)).exists
  have R := harm _ (mono i) ⟨_, negPower_pos q, big⟩
  have Φ : Harmonic W fun z => ∑ j, (lg (g j z) - N * lg (ρ i z)) - lg (ρ i z) := .sub (by
    simpa only [Finset.sum_fn] using Finset.sum_induction (s := .univ) _ (Harmonic W) (fun _ _ => Harmonic.add) (.const 0) fun j _ => (G j).sub (R.const_mul N)) R
  obtain ⟨z, ⟨hz, corner⟩, high⟩ := H _ ((psh_iff.2 fun _ => Rough.zero).add Φ) x w _ (half_pos pos)
  obtain ⟨same, inner⟩ := h z _ (sub hz).1
  obtain tight | all := corner; swap
  · have : ∀ j, ρ j z ≤ pw q := by
      have := eq_univ_iff_forall.1 (eq_of_subset_of_ncard_le (subset_univ _) (le_trans (by simp) all))
      intro j; obtain rfl | e := eq_or_ne j i; exacts [by simpa using (this j).ge, by simpa [e] using ((this j).trans (this i).symm).le]
    exact ⟨z, ⟨near z hz, inner fun j => (this j).trans_lt (by simpa)⟩, this⟩
  have top' (j) : ρ j z ≤ ρ i z := by have := (sub hz).2 j; grind
  have one : 1 ≤ ρ i z := le_of_not_gt fun l => tight 0 pos (inner fun j => (top' j).trans_lt l)
  have le (j) : ‖v.coord j z‖₊ ≤ ρ i z := (le_max_right ..).trans (same j ▸ max_le one (top' j))
  have neg (j) : lg (g j z) - N * lg (ρ i z) ≤ 0 := by
    rw [← log_pow₂, sub_nonpos]; exact log_le_log₂ ((negPower_pos _).trans_le (lo z hz j)) (j.rec (growth _ one _ le) fun j => (le j).trans (le_self_pow₀ one N₀))
  have e := (mem_piece v).1 hx
  have X := log_nonpos_of_le_one (a := ρ i x) (by simpa [e.2.1] using (h x _ hx).1 i)
  have S : 0 ≤ ∑ j, (lg (g j x) - N * lg (ρ i x)) := Finset.sum_nonneg fun j _ => sub_nonneg.2 <|
    (mul_nonpos_of_nonneg_of_nonpos N.cast_nonneg X).trans (log_one₂.ge.trans (log_le_log₂ one_pos (j.rec e.2.2 fun j => (e.2.1 j).ge)))
  have Z := log_one₂.ge.trans (log_le_log₂ one_pos one)
  have key (j) : pw (μ / 2) ≤ g j z := by
    have := Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ {j}) fun j _ _ => neg j
    rw [Finset.sum_singleton] at this
    rw [← neg_neg (μ / 2 : ℝ), ← le_log_iff ((negPower_pos _).trans_le (lo z hz j)).ne']; linarith [mul_nonneg N.cast_nonneg Z]
  exact (tight _ (half_lt_self pos) ⟨(sub hz).1.1, fun j => ⟨key (some j), (le j).trans ((log_le_iff_le_powNeg (one_pos.trans_le one).ne').1
    (by linarith [Finset.sum_nonpos (s := .univ) fun j _ => neg j]))⟩, key none⟩).elim

theorem max_gap {M : Axes m} {j : Fin 2 × Fin m} {a} (o : z.form j.1 (M j.1 0) ≠ 0) (l : (z.side j.1).leg a ≤ 1) : max 1 ‖gap M j a z‖₊ = max 1 ‖gap M j 0 z‖₊ := by
  refine eq_of_forall_ge_iff fun r => max_le_iff.trans (.trans (and_congr_right fun k => ?_) max_le_iff.symm)
  have := mul_le_mul_left (l.trans k) ((z.side j.1).leg (M j.1 0 ⬝ᵥ z.vector j.1))
  simp only [nn_gap, div_le_iff₀ (nnnorm_pos.2 o), zero_mul, sub_zero]; rw [nn_form]
  exact ⟨Curve.val_le _ _ (by simpa), Curve.val_le _ _ (by simpa)⟩

theorem piece_ne {μ} (h : z ∈ v.piece F μ) (k) : z.form k (axes v 1 k 0) ≠ 0 := fun e => by
  obtain ⟨U, l, s⟩ := exists_steady (bounded_single h.1)
  obtain ⟨c, p, o⟩ := exists_row (axes v 1) s k
  have z₀ : v.form k 0 z = 0 := nnnorm_eq_zero.1 (nn_row v h.1 k 0 ▸ nnnorm_eq_zero.2 e)
  exact (o z (l rfl)).elim (Fin.cases (fun o => nnnorm_pos.1 (p.trans_le o) e) fun i _ => by simpa [Vertex.coord, z₀] using (h.2.1 (some (k, i))).1)

end Potential

namespace Vertex
open Potential
open SteinbergRankThree.Datum (ℓ)
open Filter Set
open Roots (log unity)
open scoped NNReal MatrixGroups Topology
variable [SteinbergRankThree.Datum] {m : ℕ} (v : Vertex m) {K : Set (Pt (m + 1))}

theorem points (h : Affinoid K) (k : ∃ᶠ z in v.generic, z ∈ K) : ∃ F : MvPolynomial _ ℤ, F.map (Int.castRingHom (ZMod ℓ)) ≠ 0 ∧ ∀ y a (t : Option (Fin 2 × Fin m) → ℂ_[ℓ]),
    (∀ j, ‖t j‖₊ ≤ 1) → ‖MvPolynomial.aeval t F‖₊ = 1 → ‖untilt (y - v.centre).coord / toC (scalar v.depth) - t none‖₊ < 1 →
    (∀ j, ‖(if j.1 = 0 then Roots.unity else y).sharp (a j) - t (some j)‖₊ < 1) → ∀ r > 0, ∃ z ∈ K ∩ v.tube a r, ‖z.base - y‖₊ ≤ r ∧ ∀ j, ‖v.coord j z - t j‖₊ < 1 := by
  obtain ⟨V, o, G⟩ := generic_open v h
  obtain ⟨G, q, inside⟩ := (generic_basis v).eventually_iff.1 G
  obtain ⟨F, p, H⟩ := exists_deep v (h.bounded.subset inter_subset_left)
    ((k.and_eventually ((generic_basis v).mem_of_mem q)).mono fun z h => ⟨h.1, piece_poly v h.2⟩) o
  obtain ⟨Z, pZ, far⟩ : ∃ Z, Prim Z ∧ ∀ t : Option (Fin 2 × Fin m) → ℂ_[ℓ], (∀ j, ‖t j‖₊ ≤ 1) → 1 ≤ ‖MvPolynomial.aeval t Z‖₊ → ¬Akin 1 (t none) (rim (v.centre, v.depth) 0) := by
    by_cases l : ‖rim (v.centre, v.depth) 0‖₊ ≤ 1; swap; · exact ⟨1, by simp, fun t h _ k => l (k.le_iff.1 (h _))⟩
    obtain ⟨i, j, o, h⟩ := exists_pow_near l
    refine ⟨.X none ^ i - .X none ^ j, by simpa [sub_eq_zero, MvPolynomial.X_pow_eq_monomial, (Finsupp.single_injective _).eq_iff], fun t b u k => h.not_ge ?_⟩
    simpa using (unit_congr (t := fun j : Option _ => j.elim (rim _ 0) fun j => t (some j)) _ b (Option.rec (k.lt (b _)) (by simp))).1 u
  refine ⟨F * G * (Z * ∏ j, .X j), (p.mul q).mul (pZ.mul (by simp [Finset.prod_eq_zero_iff])), fun y a t le unit base period r (r₀ : 0 < r) => ?_⟩
  replace unit := unit.ge
  have one (j) : ‖t j‖₊ = 1 := (le j).antisymm (by simpa using unit_of_dvd (((Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).mul_left _).mul_left _) le unit)
  have gen {z} (o : log z.base ≠ 0) (h : ∀ j, Akin 1 (t j) (place v j z)) : z ∈ v.piece (F * G) 0 ∧ ∀ j, ‖v.coord j z - t j‖₊ < 1 := by
    have k (j) := (h j).trans (akin_place v o one_pos j).symm
    exact ⟨piece_dvd v (dvd_mul_right ..) ((mem_piece v).2 ⟨o, fun j => ((k j).le_iff.1 (le j)).antisymm ((k j).ge_iff.1 (one j).ge),
      (unit_congr _ le fun j => (k j).lt (le j)).1 unit⟩), fun j => (k j).symm.lt ((k j).le_iff.1 (le j))⟩
  replace base := (Akin.of_lt base).symm.trans (comparable_untilt_div_discCoordinate (v.centre, v.depth) y one_pos)
  have rim₁ := base.le_iff.1 (le _)
  have y₀ : y ≠ 0 := fun e => far t le (unit_of_dvd ((dvd_mul_right ..).mul_left _) le unit) (e ▸ base)
  have side (k : Fin 2) : (if k = 0 then unity else y) ≠ 0 := by split <;> simp [y₀]
  have (j : Fin 2 × Fin m) : ∃ c b, ∃ q < 1, (∀ ρ, gauss ρ (c - teich b) ≤ q) ∧ Akin 1 (t (some j)) (untilt b) ∧ (if j.1 = 0 then unity else y).leg (a j - c) ≤ r := by
    have s := side j.1
    have near := Akin.of_lt (period j)
    generalize (if j.1 = 0 then unity else y) = x at s near
    have l : x.leg (a j) ≤ 1 := by simpa using near.le_iff.2 (le _)
    obtain ⟨N, small⟩ := (Rigid.eventually_pow_lt (powNeg_lt_one_iff.2 (Roots.size_pos s)) 1 (lt_min r₀ one_pos)).exists
    obtain ⟨c, m, ⟨b, q, o, tidy⟩, h⟩ := exists_centre (N := N) (C := 1) (f := a j) (g := 1) s (by simp) (by simpa)
    simp only [map_one, mul_one, lt_min_iff] at h small
    have B : ‖b‖₊ ≤ 1 := le_of_not_gt fun k => by
      simpa using (gauss 1).map_sub_lt ((gauss_sums m 1).trans_lt k) ((tidy 1).trans_lt (mul_lt_of_lt_one_left k.pos o))
    replace tidy (ρ) := (tidy ρ).trans (mul_le_of_le_one_right' B)
    refine ⟨c, b, q, o, tidy, near.symm.trans (.trans (b := x.sharp (teich b)) (.of_lt ?_) (.of_lt ?_)), h.trans small.1.le⟩
    · refine (Roots.sharp_sub_le (le_max_left ..) (le_max_right ..)).trans_lt (max_lt ?_ (mul_lt_of_lt_of_le_one (Roots.blur_lt_one s) l))
      simpa using x.leg.map_add_lt (h.trans_lt small.2) (((Roots.leg_le_gauss _ s).trans (tidy _)).trans_lt o)
    · exact (Curve.sharp_sub (C := 1) (by simpa) (by simp)).trans_lt (by simpa using Roots.blur_lt_one s)
  choose c b q q₁ tidy akin close using this
  obtain ⟨δ, δ₀, same⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun j : Fin 2 × Fin m => (HasBoundedRange.const (l := 𝓝 y) (side j.1)).close (x := fun x => if j.1 = 0 then unity else x)
    (by split; exacts [by simp, tendsto_sub_nhds_zero_iff.2 tendsto_id]) (const_mem_boundedFamilies (a j - c j)) r₀)
  obtain ⟨d, -, small⟩ := exists_btwn (lt_min (lt_min one_pos r₀) (div_pos (lt_min r₀ (show (0 : ℝ≥0) < ⟨δ, δ₀.le⟩ from δ₀)) (negPower_pos v.depth)))
  simp only [lt_min_iff, lt_div_iff₀ (negPower_pos _)] at small
  let ρ (j : Option (Fin 2 × Fin m)) (z : Pt (m + 1)) := j.elim (‖z.base - y‖₊ * pw (-v.depth : ℚ)) fun j => ‖z.form j.1 (v.row j.1 j.2.succ - c j • v.row j.1 0) / v.form j.1 0 z‖₊
  have ρ₀ (z) : ρ none z = ‖z.base - y‖₊ / pw v.depth := by simp [ρ, negPower_neg, div_eq_mul_inv]
  have ρ₁ {z} (o : log z.base ≠ 0) (j) : ρ (some j) z = ‖gap (axes v 1) j (c j) z‖₊ := by simp [ρ, gap, nn_row v o]
  have B (j) : ‖b j‖₊ ≤ 1 := by simpa using (akin j).le_iff.1 (le _)
  have leg {z : Pt (m + 1)} (o : log z.base ≠ 0) (j) := (Roots.leg_le_gauss _ (Shtuka.side_ne o j.1)).trans (tidy j _)
  have inner {z μ} (m : z ∈ v.piece F μ) (h : ∀ j, ρ j z < 1) := gen m.1 <| by
    rintro (_ | j); · exact base.trans (.of_lt (nnnorm_discCoordinate_sub_lt_one rim₁ ((div_lt_one (negPower_pos _)).1 (ρ₀ z ▸ h none))))
    exact (akin j).trans (Akin.of_lt ((gap_near (d := c j) m.1 (piece_ne v m _) (le_max_left ..) (le_max_of_le_right (le_max_of_le_left (by simpa using leg m.1 j)))
      (le_max_of_le_right (le_max_of_le_right (mul_le_of_le_one_right' (B j))))).trans_lt (max_lt (ρ₁ m.1 j ▸ h _) (max_lt (q₁ j) (Roots.blur_lt_one (Roots.ne_of_log m.1)))))).symm
  have mono : ∀ j, ρ j ∈ v.monomials F := by
    rintro (_ | j); swap; · exact Submonoid.subset_closure (.inr (.inl ⟨j.1, v.row j.1 j.2.succ - c j • v.row j.1 0, rfl⟩))
    exact (v.monomials F).mul_mem (x := (‖·.base - y‖₊)) (y := fun _ => pw (-v.depth : ℚ)) (Submonoid.subset_closure (.inr (.inr (.inl ⟨y, rfl⟩)))) (Submonoid.subset_closure (.inl ⟨_, rfl⟩))
  have outer {z μ} (m : z ∈ v.piece F μ) (j) : max 1 (ρ j z) = max 1 ‖v.coord j z‖₊ := by
    rw [(akin_place v m.1 one_pos j).max_eq]
    obtain _ | j := j
    · rw [nnnorm_discCoordinate, div_le_one (negPower_pos _)] at rim₁
      simp only [ρ₀, place, Option.elim, nnnorm_discCoordinate]; rw [← div_self (pw_ne_zero v.depth), max_div_div_right zero_le, max_div_div_right zero_le, max_near]
      rwa [sub_sub_sub_cancel_left, ← nnnorm_neg, neg_sub]
    · rw [ρ₁ m.1 j]; exact max_gap (M := axes v 1) (piece_ne v m _) (Curve.val_le _ _ ((leg m.1 j).trans (q₁ j).le) (by simpa using B j))
  obtain ⟨z, ⟨w, hz⟩, deep⟩ := H ρ mono (fun z μ m => ⟨outer m, fun h => piece_dvd v (dvd_mul_right F G) (inner m h).1⟩) d (Rat.cast_pos.1 (powNeg_lt_one_iff.1 small.1.1))
  obtain ⟨g, near⟩ := inner hz fun j => (deep j).trans_lt small.1.1
  have l := (div_le_iff₀ (negPower_pos _)).1 (ρ₀ z ▸ deep none)
  refine ⟨z, ⟨inside (piece_dvd v (dvd_mul_left ..) g) w, fun k i => ?_⟩, l.trans (lt_min_iff.1 small.2).1.le, near⟩
  have u := (deep (some (k, i))).trans small.1.2.le
  rw [ρ₁ hz.1, nn_gap, div_le_iff₀ (nnnorm_pos.2 (piece_ne v hz k))] at u
  have w : (z.side k).leg (a (k, i) - c (k, i)) ≤ r := max_eq_left_iff.1 ((same (mem_ball_iff_norm.2 (l.trans_lt (lt_min_iff.1 small.2).2)) (k, i)).trans (max_eq_left (close _)))
  simp only [nn_form, axes_apply, Pi.one_apply, Equiv.Perm.one_apply] at u ⊢
  convert Valuation.map_sub_le _ u ((Valuation.map_mul ..).trans_le (mul_le_mul_left w _)) using 2; simp; ring

theorem transitive (h : Affinoid K) (k : ∃ᶠ z in v.generic, z ∈ K) : ∀ᶠ z in v.generic, ∃ γ : SL(m + 1, ℚ_[ℓ]), γ • z ∈ K := by
  obtain ⟨F, p, H⟩ := v.points h k
  filter_upwards [(generic_basis v).mem_of_mem p] with x hx
  have e := (mem_piece v).1 hx
  have b := ((bounded_single e.1).union h.bounded).subset (inter_subset_left (t := poly (axes v 1)))
  have A := affine_poly b inter_subset_right
  have mem : x ∈ ({x} ∪ K) ∩ poly (axes v 1) := ⟨.inl rfl, piece_poly v hx⟩
  obtain ⟨C, centre⟩ := exists_centred b A
  obtain ⟨δ, q, s, contact⟩ := eventually_contact b A C (tight_mem h)
  obtain ⟨_, centre⟩ := centre _ (lt_min q x.base.blur_pos)
  obtain ⟨a, c, -⟩ := centre x mem
  have blur := Roots.blur_lt_one (Roots.ne_of_log e.1)
  obtain ⟨z, ⟨k, tube⟩, base, near⟩ := H x.base a (v.coord · x) (fun j => (e.2.1 j).le)
    (e.2.2.antisymm' (by simpa using (aeval_growth F).exists.choose_spec 1 le_rfl _ fun j => (e.2.1 j).le)) (by simp [coord]) (fun j => by
    refine (nnnorm_sub_rev' ..).trans_lt (((akin_place v e.1 one_pos (some j)).trans (Akin.of_le one_pos blur ?_).symm).lt (e.2.1 _).le)
    rw [nnnorm_sub_rev', Roots.nnnorm_sharp]
    refine gap_near e.1 (A.ne mem _) ((c j).2.2.trans (min_le_of_right_le (le_mul_of_one_le_right' (le_max_left ..)))) ?_ (by simp; gcongr; simp)
    rw [sub_zero]
    exact (Roots.leg_sub_lead _ (Shtuka.side_ne e.1 _)).trans (mul_le_mul' ((negPower_anti (min_le_right ..)).trans (x.blur_side _)) (le_max_right ..))) δ q
  have hz : z ∈ poly (axes v 1) := piece_poly v (F := 1) ((mem_piece v).2 ⟨h.bounded.log_ne k, fun j =>
    ((Akin.of_lt (near j)).le_iff.2 (e.2.1 j).le).antisymm ((Akin.of_lt (near j)).ge_iff.2 (e.2.1 j).ge), by simp⟩)
  exact (contact x mem z ⟨.inr k, hz⟩ base a fun j => ⟨(c j).1, (c j).2.2.trans (min_le_left ..),
    (nnnorm_div ..).trans_le (NNReal.div_le_of_le_mul (tube j.1 j.2))⟩).imp fun γ h => h.2.1 k

end Vertex
end SteinbergForms.Leaf
