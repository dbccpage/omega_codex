import Gln.GaussianModel.SteinbergRankThree.Automorphic.CompactImage.ThreeEigenvalues
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Characters

noncomputable section
namespace SteinbergRankThree.Analysis.Image
open Filter Topology Finset Module Polynomial
open Automorphic (IsChar isChar_trace isChar_one_iff isChar_const)
open scoped ComplexInnerProductSpace
variable {K V : Type} [Group K] [TopologicalSpace K] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {k : K} {x y z : ℂ}

theorem near_triple {α : Fin 3 → ℂ} {w : ℂ} {i j} {δ : ℝ} (e : ∏ i, α i = w) (o : ‖w‖ = 1) (p : ‖x‖ = 1) (q : ‖y‖ = 1) (n : i ≠ j) (a : ‖x - α i‖ ≤ δ)
    (b : ‖y - α j‖ ≤ δ) (s : δ ≤ 1 / 6) : ‖∑ i, α i - (x + y + w / (x * y))‖ ≤ 28 * δ ∧
      ∀ z l, ‖z‖ = 1 → ‖z - α l‖ ≤ δ → ‖(z - x) * (z - y) * (z - w / (x * y))‖ ≤ 28 * δ := by
  obtain ⟨k, u, v, all⟩ : ∃ k, i ≠ k ∧ j ≠ k ∧ (univ : Finset (Fin 3)) = {i, j, k} := by clear * - n; decide +revert
  have pos := (norm_nonneg _).trans a
  have r : ‖w / (x * y)‖ = 1 := by simp [o, p, q]
  have c : ‖w / (x * y) - α k‖ ≤ 6 * δ := by
    have : ‖w / (x * y) - α k‖ ≤ (1 + ‖w / (x * y) - α k‖) * (δ + δ + δ * 1) := calc
      _ = ‖α k * ((x - α i) * y + (y - α j) * x - (x - α i) * (y - α j)) / -(x * y)‖ := by
        have : x ≠ 0 ∧ y ≠ 0 := by constructor <;> rintro rfl <;> simp at p q
        congr 1; simp [← e, all, n, u, v]; field_simp [this.1, this.2]; ring
      _ ≤ _ := by
        simp only [norm_div, norm_neg, norm_mul, p, q, mul_one, div_one]
        gcongr
        · exact r ▸ norm_le_norm_add_norm_sub ..
        exact norm_sub_le_of_le (norm_add_le_of_le (by simpa [q]) (by simpa [p])) ((norm_mul_le_of_le a b).trans (by nlinarith))
    nlinarith [norm_nonneg (w / (x * y) - α k)]
  generalize w / (x * y) = t at r c
  refine ⟨?_, fun z l o d => ?_⟩
  · grw [norm_sub_rev, show x + y + t - ∑ i, α i = x - α i + (y - α j) + (t - α k) by simp [all, n, u, v]; ring, norm_add₃_le]; linarith
  have far {x : ℂ} (p : ‖x‖ = 1) : ‖z - x‖ ≤ 1 + 1 := norm_sub_le_of_le o.le p.le
  have near {x : ℂ} {η} (a : ‖x - α l‖ ≤ η) : ‖z - x‖ ≤ δ + η := by simpa using norm_sub_le_of_le d a
  obtain rfl | rfl | rfl : l = i ∨ l = j ∨ l = k := by simpa using all.le (mem_univ l)
  · grw [norm_mul, norm_mul, near a, far q, far r]; linarith
  · grw [norm_mul, norm_mul, far p, near b, far r]; linarith
  · grw [norm_mul, norm_mul, far p, far q, near c]; linarith

namespace Rep
variable (τ : Rep K V)

theorem norm_eig (m : z ∈ eig (τ k)) : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary (τ.mem k) (mem_spectrum.2 m)

def restrict (W : Submodule ℂ V) (h : ∀ k, ∀ v ∈ W, τ k v ∈ W) : Rep K W where
  hom := ⟨⟨fun k => (τ k).restrict (h k), by ext; simp⟩, fun _ _ => by ext; simp⟩
  continuous := continuous_clm_apply.2 fun v => (τ.continuous.clm_apply continuous_const).subtype_mk _
  star_eq k := ((ContinuousLinearMap.eq_adjoint_iff ..).2 fun u v => by simpa using (τ.inner_inv k⁻¹ u v).symm).symm

theorem exists_part {d : ℕ} (ρ : K →ₜ* Matrix.unitaryGroup (Fin d) ℂ) (p : 0 < d) : ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : FiniteDimensional ℂ V) (_ : Nontrivial V) (τ : Rep K V), τ.Irreducible ∧ ∀ k, ∀ z ∈ eig (τ k), z ∈ spectrum ℂ (ρ k).1 := by
  let e := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  obtain ⟨σ, s⟩ : ∃ σ : Rep K (EuclideanSpace ℂ (Fin d)), ∀ k, spectrum ℂ (σ k) = spectrum ℂ (ρ k).1 :=
    ⟨⟨⟨⟨fun k => e (ρ k), by simp⟩, by simp⟩, e.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional.comp ρ.2.subtype_val, by simp [← map_star]⟩,
      fun k => AlgEquiv.spectrum_eq e _⟩
  have : NeZero d := ⟨p.ne'⟩
  obtain ⟨W, ⟨h, n⟩, min⟩ := exists_minimal_of_wellFoundedLT (fun W : Submodule ℂ _ => (∀ k, ∀ v ∈ W, σ k v ∈ W) ∧ W ≠ ⊥) ⟨⊤, by simp⟩
  refine ⟨W, _, _, _, Submodule.nontrivial_iff_ne_bot.2 n, σ.restrict W h, fun U a b => ?_, fun k z m => s k ▸ mem_spectrum.2 ?_⟩
  · have inj := Submodule.map_injective_of_injective W.injective_subtype
    refine inj (((W.map_subtype_le U).antisymm (min ⟨?_, by simpa using inj.ne b⟩ (W.map_subtype_le U))).trans (by simp))
    rintro k _ ⟨v, m, rfl⟩; exact ⟨_, a k v m, rfl⟩
  obtain ⟨v, a, b⟩ := mem_eig.1 m
  exact mem_eig.2 ⟨v, congr(($a).1), by simpa⟩

theorem exists_chars : ∃ t d : K → ℂ, IsChar (finrank ℂ V) t ∧ IsChar 1 d ∧
    ∀ k, ∃ s : Multiset ℂ, s.card = finrank ℂ V ∧ eig (τ k) = s.toFinset ∧ t k = s.sum ∧ d k = s.prod := by
  let e := LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ V)
  let a := (End.toContinuousLinearMap (𝕜 := ℂ) V).symm.trans e.toAlgEquiv
  let ρ := a.toMonoidHom.comp τ.hom
  have c : Continuous ρ := a.toLinearMap.continuous_of_finiteDimensional.comp τ.continuous
  have u k : ρ k ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, show star (ρ k) = ρ k⁻¹ from (map_star e (τ k).1).symm.trans (congrArg a (τ.star_eq k)), ← map_mul]; simp
  refine ⟨_, fun k => (ρ k).det, (isChar_trace ρ c u).of_eq (by simp) fun _ => rfl,
    isChar_one_iff.2 ⟨c.matrix_det, fun k => CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary (u k)), by simp⟩,
    fun k => ⟨_, by simp [IsAlgClosed.card_roots_eq_natDegree], ?_, Matrix.trace_eq_sum_roots_charpoly _, Matrix.det_eq_prod_roots_charpoly _⟩⟩
  ext z
  rw [← mem_spectrum, ← AlgEquiv.spectrum_eq a, Multiset.mem_toFinset, mem_roots (Matrix.charpoly_monic _).ne_zero]
  exact Matrix.mem_spectrum_iff_isRoot_charpoly

theorem exists_gauge {T : Type} [TopologicalSpace T] [CompactSpace T] [Nonempty T] (p : K → T → ℂ[X]) (e : ∀ g k, p (g⁻¹ * k * g) = p k)
    (c : Continuous fun z : K × T => aeval (τ z.1) (p z.1 z.2)) : ∃ f : K → ℝ, Continuous f ∧ (∀ g k, f (g⁻¹ * k * g) = f k) ∧ 0 ≤ f ∧
      ∀ k, ∀ ε ≥ 0, f k ≤ ε ↔ ∃ t, ∀ z ∈ eig (τ k), ‖(p k t).eval z‖ ≤ ε := by
  let f k := sInf ((fun t => ‖aeval (τ k) (p k t)‖) '' Set.univ)
  have pos k : 0 ≤ f k := Real.sInf_nonneg (by simp)
  have le k ε (q : 0 ≤ ε) : f k ≤ ε ↔ ∃ t, ∀ z ∈ eig (τ k), ‖(p k t).eval z‖ ≤ ε := by
    obtain ⟨⟨t, -, a⟩, b⟩ := (isCompact_univ.image (c.norm.comp (.prodMk_right k))).isLeast_sInf (by simp [Set.range_nonempty])
    refine .trans (b := ∃ t, ‖aeval (τ k) (p k t)‖ ≤ ε) ⟨fun l => ⟨t, a.trans_le l⟩, fun ⟨t, l⟩ => (b ⟨t, trivial, rfl⟩).trans l⟩ (exists_congr fun t => ?_)
    have := τ.normal k
    rw [← cfc_polynomial _ (τ k), norm_cfc_le_iff _ _ q]; simp only [mem_spectrum]
  refine ⟨f, isCompact_univ.continuous_sInf c.norm, fun g k => ?_, pos, le⟩
  have same : eig (τ (g⁻¹ * k * g)) = eig (τ k) := by
    ext; simp only [← mem_spectrum, map_mul]; exact Set.ext_iff.1 (spectrum.units_conjugate' (u := τ.hom.toHomUnits g)) _
  have this ε (q : 0 ≤ ε) : f (g⁻¹ * k * g) ≤ ε ↔ f k ≤ ε := by rw [le _ ε q, le _ ε q, same, e]
  exact ((this _ (pos _)).2 le_rfl).antisymm ((this _ (pos _)).1 le_rfl)

def centre : Subgroup K where
  carrier := {k | ∃ c : ℂ, τ k = c • 1}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := fun ⟨a, e⟩ ⟨b, f⟩ => ⟨b * a, by simp [e, f, mul_smul]⟩
  inv_mem' := fun ⟨a, e⟩ => ⟨star a, by simp [← star_eq, e]⟩

variable [CompactSpace K] [Nontrivial V]

theorem exists_power [IsTopologicalGroup K] (h : (τ.centre : Set K) ∈ 𝓝 1) : ∃ n > 0, ∃ χ, IsChar 1 χ ∧ ∀ k, ∃ z ∈ eig (τ k), z ^ (n : ℕ) = χ k := by
  have := τ.centre.quotient_finite_of_isOpen (τ.centre.isOpen_of_mem_nhds h)
  obtain ⟨n, p, m⟩ : ∃ n > 0, ∀ k, k ^ (n : ℕ) ∈ τ.centre := ⟨_, Nat.factorial_pos _, fun k =>
    Subgroup.pow_mem_of_index_ne_zero_of_dvd Subgroup.index_ne_zero_of_finite k fun _ => Nat.dvd_factorial⟩
  obtain ⟨_, d, -, c, roots⟩ := τ.exists_chars
  refine ⟨n * finrank ℂ V, mul_pos p finrank_pos, (d · ^ n), isChar_one_iff.2 ⟨c.continuous.pow n, by simp [c.norm_eq], by simp [c.map_mul, mul_pow]⟩, fun k => ?_⟩
  obtain ⟨x, e⟩ := m k
  have pow z (m : z ∈ eig (τ k)) : z ^ n = x := (mem_eig.1 m).elim fun v h => smul_left_injective ℂ h.2 (by
    have := (aeval_apply h.1 (X ^ n)).symm
    rw [aeval_X_pow, ← map_pow, e] at this; simpa using this)
  obtain ⟨z, m⟩ := spectrum.nonempty (τ k)
  obtain ⟨s, a, b, -, prod⟩ := roots k
  refine ⟨z, mem_spectrum.1 m, ?_⟩
  dsimp only
  rw [pow_mul, pow z (mem_spectrum.1 m), prod, ← s.map_id', ← Multiset.prod_map_pow, Multiset.map_congr rfl fun z m => pow z (by simpa [b])]; simp [a]

def withScalars : Rep (K × Circle) V where
  hom := ⟨⟨fun k => (k.2 : ℂ) • τ k.1, by simp⟩, fun _ _ => by simp [smul_smul, mul_comm]⟩
  continuous := have := τ.continuous; show Continuous fun k : K × Circle => (k.2 : ℂ) • τ k.1 by fun_prop
  star_eq k := by simp [star_eq, ← Circle.coe_inv_eq_conj]

theorem exists_char (h : τ.Irreducible) (big : (τ.centre : Set K) ∉ 𝓝 1) {w : K → ℂ} (c : IsChar 1 w)
    (three : ∀ k, ∃ s : Multiset ℂ, s.card = 3 ∧ s.prod = w k ∧ ∀ z ∈ eig (τ k), z ∈ s) :
    ∃ f, IsChar 3 f ∧ ∀ k, ∀ x ∈ eig (τ k), ∀ y ∈ eig (τ k), x ≠ y → f k = x + y + w k / (x * y) := by
  choose S card prod sub using three
  have sub k : (eig (τ k)).1 ≤ S k := val_le_iff_val_subset.2 (sub k)
  have le k : #(eig (τ.withScalars k)) ≤ #(eig (τ k.1)) := card_le_card_of_injOn ((k.2 : ℂ)⁻¹ * ·)
    (fun z m => mem_eig.2 ((mem_eig.1 m).imp fun v h => ⟨by simp [mul_smul, ← h.1, withScalars], h.2⟩)) fun _ _ _ _ e => by simpa using e
  obtain ⟨dim, all⟩ := Cubic.small (τ := τ.withScalars) ⟨fun t => ⟨(1, .exp t), by simp [withScalars]⟩,
    fun W s => h W fun k => by simpa [withScalars] using s (k, 1), fun k => (le k).trans ((Multiset.card_le_card (sub _)).trans_eq (card _))⟩
    (((Continuous.prodMk_left 1).tendsto 1).frequently ((not_eventually.1 big).mono fun k n c e => n ⟨c, by simpa [withScalars] using e⟩))
  obtain ⟨t, d, a, b, roots⟩ := τ.exists_chars
  have split k x (i : x ∈ eig (τ k)) y (j : y ∈ eig (τ k)) (n : x ≠ y) :
      ∃ s : Multiset ℂ, s.card + 2 = finrank ℂ V ∧ t k = x + y + s.sum ∧ d k = x * y * s.prod := by
    obtain ⟨s, p, q, r⟩ := roots k
    rw [q, Multiset.mem_toFinset] at i j
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem i
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.1 j).resolve_left n.symm)
    exact ⟨s, by simpa using p, by simpa [add_assoc, mul_assoc] using r⟩
  obtain e | e | e : finrank ℂ V < 2 ∨ finrank ℂ V = 2 ∨ finrank ℂ V = 3 := by omega
  · exact ⟨_, isChar_const 3, fun k x i y j n => (split k x i y j n).elim (by omega)⟩
  · refine ⟨_, (e ▸ a).add (c.mul b.star), fun k x i y j n => ?_⟩
    obtain ⟨s, p, q, r⟩ := split k x i y j n
    obtain rfl : s = 0 := Multiset.card_eq_zero.1 (by omega)
    simp [← Complex.inv_eq_conj (b.norm_eq k)]; simp [q, r, div_eq_mul_inv]
  refine ⟨t, e ▸ a, fun k x i y j n => ?_⟩
  have det : d k = w k := all (MonoidHom.eqLocus ⟨⟨d, by simpa using b.map_one⟩, b.map_mul⟩ ⟨⟨w, by simpa using c.map_one⟩, c.map_mul⟩ |>.comap (.fst K Circle))
    (fun k l => show d k.1 = w k.1 by
      obtain ⟨s, p, q, -, r⟩ := roots k.1
      have l := l.trans (le k)
      rw [r, ← prod, ← Multiset.eq_of_le_of_card_le (sub _) (by rwa [card, ← e]), Multiset.eq_of_le_of_card_le (s := (eig _).1) (q ▸ s.dedup_le) (p.trans_le l)]) (k, 1)
  obtain ⟨s, p, q, r⟩ := split k x i y j n
  obtain ⟨z, rfl⟩ := (Multiset.card_eq_one (s := s)).1 (by omega)
  rw [← det, q, r, mul_div_cancel_left₀ _ (norm_ne_zero_iff.1 (by simp [τ.norm_eig i, τ.norm_eig j]))]; simp

end Rep
end SteinbergRankThree.Analysis.Image
