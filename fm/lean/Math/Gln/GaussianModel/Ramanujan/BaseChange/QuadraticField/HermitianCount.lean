import Gln.GaussianModel.Ramanujan.BaseChange.QuadraticField.Adeles
import Gln.GaussianModel.Foundations.Ideles.SiteEquidistribution

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Quadratic
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped Classical ENNReal
open Module (finrank)
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {K : Set (Adele E)}

theorem count_line (k : IsCompact K) : ∃ B : ℝ, ∀ s, (∀ a : E, a ≠ 0 → (dilate E s).1 * algebraMap E _ a ∈ K → s ≤ B) ∧
    ∃ S : Finset E, (∀ a, (dilate E s).1 * algebraMap E _ a ∈ K → a ∈ S) ∧ S.card ≤ Real.exp (B + finrank ℚ E * max (-s) 0) := by
  obtain ⟨D, d, star⟩ : ∃ D, IsCompact D ∧ ∀ s t (a : E), t ≤ s → (dilate E s).1 * algebraMap E _ a ∈ K → site (dilate E t) 0 a ∈ D :=
    ⟨_, ((isCompact_Icc (a := 0) (b := 1)).prod k).image (f := fun p => withArch (algebraMap ℝ _ p.1) 1 * p.2) (by fun_prop), fun s t a l m =>
      ⟨((t - s).exp, _), ⟨⟨(Real.exp_pos _).le, by simpa⟩, m⟩, Adele.ext (by simp [site, ← mul_assoc, ← map_mul (algebraMap ℝ _), ← Real.exp_add]) (by simp [site])⟩⟩
  have deg : (0 : ℝ) < finrank ℚ E := mod_cast Module.finrank_pos
  have lim : Tendsto (dilate E) atBot (fine E) := tendsto_comap_iff.2 (by simpa [Function.comp_def] using tendsto_id.const_mul_atBot deg)
  obtain ⟨t, few⟩ := eventually_atBot.1 (lim.eventually (sites_lt d ((lt_add_one _).trans_le (Real.add_one_le_exp _))))
  obtain ⟨R, le⟩ := k.exists_bound_of_continuousOn continuous_arch.continuousOn
  have (a : E) : ∀ᶠ s in atTop, a ≠ 0 → (dilate E s).1 * algebraMap E _ a ∉ K := eventually_imp_distrib_left.2 fun ne =>
    ((Real.tendsto_exp_atTop.atTop_mul_const (norm_pos_iff.2 ((map_ne_zero (mixedEmbedding E)).2 ne))).eventually_gt_atTop R).mono fun s lt m =>
      lt.not_ge (by simpa only [map_mul, arch_dilate, arch_algebraMap, ← Algebra.smul_def, norm_smul, Real.norm_eq_abs, Real.abs_exp] using le _ m)
  obtain ⟨B, none⟩ := eventually_atTop.1 ((finite_sites d (dilate E 0) 0).eventually_all.2 fun a _ => this a)
  refine ⟨max B (volume.real D + finrank ℚ E * |t|), fun s => ⟨fun a ne m => not_lt.1 fun lt => ?_, (finite_sites d (dilate E (min s t)) 0).toFinset,
    fun a m => (Set.Finite.mem_toFinset _).2 (star _ _ _ (min_le_left ..) m), ?_⟩⟩
  · rw [max_lt_iff] at lt
    exact none s lt.1.le a (star _ _ _ (le_trans (by positivity) lt.2.le) m) ne m
  rw [← Set.ncard_eq_toFinset_card _ (finite_sites d _ _)]
  refine le_of_mul_le_mul_left ((few _ (min_le_right s t) 0).le.trans ?_) (inorm_pos _)
  rw [inorm_dilate, ← Real.exp_add, Real.exp_le_exp]
  have : 0 ≤ min s t + |t| + max (-s) 0 := by grind
  nlinarith [le_max_right B (volume.real D + finrank ℚ E * |t|)]

theorem sum_max_sub {t : Fin n → ℝ} (a : Antitone t) : ∑ i, ∑ j, max (t i - t j) 0 = ∑ p : Above n, (t p.1.1 - t p.1.2) := by
  rw [← Finset.sum_subtype {p : Fin n × Fin n | p.1 < p.2} (by simp) fun p => t p.1 - t p.2, Finset.sum_filter, Fintype.sum_prod_type]
  congr! 2 with i _ j
  split_ifs with h
  exacts [max_eq_left (sub_nonneg.2 (a h.le)), max_eq_right (sub_nonpos.2 (a (not_lt.1 h)))]

theorem count_forms (k : IsCompact K) : ∃ B : ℝ, ∀ t : Fin n → ℝ, Antitone t → ∑ i, t i = 0 →
    ({X : Fin n → Fin n → E | (∃ π : Equiv.Perm (Fin n), ∀ i, X (π i) i ≠ 0 ∨ X i (π i) ≠ 0) ∧
      ∀ i j, (dilate E (t i + t j)).1 * algebraMap E _ (X i j) ∈ K}.encard : ℝ≥0∞) ≤ .ofReal (B + finrank ℚ E * ∑ p : Above n, (t p.1.1 - t p.1.2)).exp := by
  obtain ⟨B, h⟩ := count_line k
  choose top S mem card using h
  refine ⟨n * (n * (B + finrank ℚ E * |n * B - B|)), fun t anti zero => ?_⟩
  generalize e : Set.ofPred _ = A
  obtain rfl | ⟨X, m⟩ := A.eq_empty_or_nonempty
  · simp
  subst e
  obtain ⟨⟨π, ne⟩, m⟩ := m
  have low (i) : B - (t (π i) + t i) ≤ n * B := by
    simpa [Finset.sum_add_distrib, Equiv.sum_comp π t, zero] using Finset.single_le_sum (f := fun i => B - (t (π i) + t i))
      (fun i _ => sub_nonneg.2 ((ne i).elim (top _ _ · (m ..)) (add_comm (t i) _ ▸ top _ _ · (m ..)))) (Finset.mem_univ i)
  refine (ENat.toENNReal_le.2 (Set.encard_le_encard (t := (Fintype.piFinset fun i => Fintype.piFinset fun j => S (t i + t j) : Finset _))
    fun Y m => by simpa using fun i j => mem _ _ (m.2 i j))).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Fintype.card_piFinset, Nat.cast_prod]
  calc _ ≤ ∏ i, ∏ j, Real.exp (B + finrank ℚ E * (|n * B - B| + max (t i - t j) 0)) := by
        rw [← Equiv.prod_comp π]
        gcongr with i _ j
        refine (card _).trans ?_
        gcongr
        have := low i
        have := le_abs_self (n * B - B)
        exact max_le (by linarith [le_max_left (t i - t j) 0]) (by positivity)
    _ = _ := by simp [← Real.exp_sum, mul_add, ← add_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, sum_max_sub anti]

variable {R S : Type} [CommRing R] [CommRing S] {c : R}

def quadMap (f : R →+* S) : Quad c →+* Quad (f c) where
  toFun z := ⟨f z.re, f z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_add' _ _ := by ext <;> simp

theorem quadMap_pair (f : R →+* S) (a b) : quadMap f (pair c a b) = pair _ (f a) (f b) := by simp [quadMap, pair]

theorem herm_map (f : R →+* S) (X : Matrix (Fin n) (Fin n) R) : herm (f c) (X.map f) = (herm c X).map (quadMap f) :=
  Matrix.ext fun _ _ => (quadMap_pair ..).symm

theorem move_map (f : R →+* S) (g : Matrix (Fin n) (Fin n) (Quad c)) (X) : move (g.map (quadMap f)) (X.map f) = (move g X).map f := by
  rw [move, herm_map, ← conjTranspose_map _ fun z => by ext <;> simp [quadMap], ← Matrix.map_mul, ← Matrix.map_mul]
  exact Matrix.ext fun _ _ => (map_add f ..).symm

theorem move_diagonal (d : Fin n → R) (X i j) : move (diagonal fun i => algebraMap R (Quad c) (d i)) X i j = d i * d j * X i j := by
  simp [move, herm, first, pair]; ring

theorem exists_perm {X : Matrix (Fin n) (Fin n) R} (ne : (herm c X).det ≠ 0) : ∃ π : Equiv.Perm (Fin n), ∀ i, X (π i) i ≠ 0 ∨ X i (π i) ≠ 0 := by
  contrapose! ne
  refine (det_apply _).trans (Finset.sum_eq_zero fun π _ => (ne π).elim fun i h => ?_)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [herm, h, pair_self]), smul_zero]

theorem continuous_move {T : Type} [TopologicalSpace T] [TopologicalSpace R] [IsTopologicalRing R] {g : T → Matrix (Fin n) (Fin n) (Quad c)}
    {X : T → Matrix (Fin n) (Fin n) R} (h : ∀ i j, Continuous fun x => (first (g x i j), (g x i j).re)) (k : Continuous X) :
    Continuous fun x => move (g x) (X x) := by
  have re (f : Fin n → Quad c) : (∑ i, f i).re = ∑ i, (f i).re := map_sum (QuadraticAlgebra.reₗ c 1) ..
  have im (f : Fin n → Quad c) : (∑ i, f i).im = ∑ i, (f i).im := map_sum (QuadraticAlgebra.imₗ c 1) ..
  have a (i j) : Continuous fun x => (g x i j).re := (h i j).snd
  have b (i j) : Continuous fun x => (g x i j).im := ((h i j).fst.sub (a i j)).congr fun _ => add_sub_cancel_left ..
  have := k.matrix_elem
  refine continuous_matrix fun i j => ?_
  simp only [move, map_apply, mul_apply, first, re, im, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, conjTranspose_apply, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star, herm, of_apply, pair]
  fun_prop

end RamanujanBound.Change.Quadratic
