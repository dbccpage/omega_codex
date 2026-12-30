import Gln.GaussianModel.MaassForms.Adelic.Arithmetic.Level
import Gln.GaussianModel.MaassForms.Adelic.Arithmetic.ProjectiveLine

noncomputable section
namespace Maass.Adelic
open Filter Topology Matrix Set
open scoped MatrixGroups Pointwise
attribute [-simp] Padic.eq_padicNorm
variable {ℓ : ℕ} [Fact ℓ.Prime] {M M' B C p : ℕ}

theorem isCls_finPart {γ : Matrix (Fin 2) (Fin 2) ℚ} (a : 0 ≤ γ.det) (b : ‖(γ.det : ℚ_[ℓ])‖ = 1) :
    IsCls (finPart γ) (√(γ.det : ℚ) • 1) (γ.map (algebraMap ℚ (Af ℓ))) := by
  have e : (pairMat (√(γ.det : ℚ) • 1, γ.map (algebraMap ℚ (Af ℓ)))).det = algebraMap ℚ (𝔸 ℓ) γ.det :=
    (det_pairMat _).trans (Prod.ext (by simp [a]) (RingHom.map_det _ γ).symm)
  have h : ∃ g : AdelicGLRationalDet ℓ, g.1.1 = _ := ⟨⟨.mk'' _ (e.symm ▸ (Ne.isUnit fun z => by simp [z] at b).map _ :
    IsUnit (pairMat (√(γ.det : ℚ) • 1, γ.map (algebraMap ℚ (Af ℓ)))).det), _, b, e⟩, GeneralLinearGroup.val_mk'' ..⟩
  exact ⟨h.choose, h.choose_spec, by rw [finPart, dite_eq_left h]⟩

theorem IsCls.det_eq {g : G ℓ} {r m} (h : IsCls g r m) {q : ℚ} (e : r.det = q) : m.det = algebraMap ℚ _ q := by
  obtain ⟨⟨x, s, -, d⟩, a : x.1 = _, -⟩ := h
  rw [a, det_pairMat, Prod.ext_iff] at d
  obtain rfl : q = s := Rat.cast_injective (e.symm.trans d.1)
  exact d.2

theorem rat_eq_finPart {γ : RationalGLUnitDet ℓ} {r : SL(2, ℝ)} {c : ℝ} (h : γ.1.1.map (↑) = c • r.1) : rat γ = real r * finPart γ.1.1 := by
  have d : (γ.1.1.det : ℚ) = c ^ 2 := by simp [Rat.cast_det, h]
  have z : c ≠ 0 := by rintro rfl; simp [γ.1.det_ne_zero] at d
  refine ((isCls_rat γ).eq_iff ((isCls_real r).mul (isCls_finPart (Rat.cast_nonneg.1 (d ▸ sq_nonneg c)) γ.2))).2 ⟨⟨|c| / c, ?_⟩, 1, by simp⟩
  simp [d, h, smul_smul, z, Real.sqrt_sq_eq_abs]

theorem commute_real_finPart (r γ) : Commute (real (ℓ := ℓ) r) (finPart γ) := by
  unfold finPart; split_ifs with h
  · have k : IsCls _ _ _ := ⟨h.choose, h.choose_spec, rfl⟩
    exact ((isCls_real r).mul k).eq (k.mul (isCls_real r)) (by simp) (by simp)
  · exact .one_right _

theorem commute_real_heckeSet {t} (h : t ∈ heckeSet ℓ M p) (r) : Commute (real r) t := by
  obtain ⟨u, a, v, b, rfl⟩ := DoubleCoset.mem_doubleCoset.1 h
  exact ((commute_real_level a r).mul_right (commute_real_finPart ..)).mul_right (commute_real_level b r)

theorem mul_mul_mem_heckeSet {u t v} (a : u ∈ U ℓ M) (h : t ∈ heckeSet ℓ M p) (b : v ∈ U ℓ M) : u * t * v ∈ heckeSet ℓ M p :=
  (DoubleCoset.doubleCoset_eq_of_mem h).subset (DoubleCoset.mem_doubleCoset.2 ⟨u, a, v, b, rfl⟩)

variable (ℓ M p) in
def heckeRepresentativeFinite (i : Option (Fin p)) : Matrix (Fin 2) (Fin 2) (Af ℓ) := i.elim !![1, 0; 0, p] fun b => !![p, M * ℓ * b.1; 0, 1]

theorem natCast_mul_mem_box {x} (h : x ∈ Zhat ℓ) : M * x ∈ box ℓ M := by simpa using mul_Zhat (self_mem_box (M := M)) h

theorem heckeRepresentativeFinite_mem (i) : heckeRepresentativeFinite ℓ M p i ∈ order ℓ M M := by
  cases i <;> simp [heckeRepresentativeFinite, order, mul_assoc, natCast_mul_mem_box, mul_mem]

theorem isCls_hecke (h : p.Prime) (d : ¬p ∣ M * ℓ) (i) : IsCls (hecke ℓ M p i) (√p • 1) (heckeRepresentativeFinite ℓ M p i) := by
  have k (γ : Matrix (Fin 2) (Fin 2) ℚ) (e : γ.det = p) {m} (f : γ.map (algebraMap ℚ (Af ℓ)) = m) : IsCls (finPart γ) (√p • 1) m := by
    simpa [e, f] using isCls_finPart (ℓ := ℓ) (γ := γ) (by simp [e]) (by simp [e, norm_other_prime h (q := ℓ) (by rintro rfl; simp at d)])
  cases i <;> exact k _ (by simp) (by simp [heckeRepresentativeFinite, ← Matrix.ext_iff])

theorem isCls_of_mem_heckeSet (h : p.Prime) (d : ¬p ∣ M * ℓ) {t} (m : t ∈ heckeSet ℓ M p) : ∃ m ∈ order ℓ M M, IsCls t (√p • 1) m := by
  obtain ⟨_, ⟨u, a, rfl⟩, _, ⟨v, b, rfl⟩, rfl⟩ := DoubleCoset.mem_doubleCoset.1 m
  have := ((isCls_fin u).mul (isCls_hecke h d none)).mul (isCls_fin v)
  rw [one_mul, mul_one] at this
  exact ⟨_, mul_mem (mul_mem a.1 (heckeRepresentativeFinite_mem _)) b.1, this⟩

theorem hecke_mem (h : p.Prime) (d : ¬p ∣ M * ℓ) (i) : hecke ℓ M p i ∈ heckeSet ℓ M p := by
  obtain _ | b := i
  · exact DoubleCoset.mem_doubleCoset_self ..
  obtain ⟨a, y, e⟩ := ((h.coprime_iff_not_dvd.2 fun k : p ∣ M => d (k.mul_right ℓ)).pow_right 2).isCoprime
  replace e : (a * p + y * M ^ 2 : Af ℓ) = 1 := mod_cast e
  let u : SL(2, Af ℓ) := ⟨!![p, M * y; -M, a], by simp; grind⟩
  let v : SL(2, Af ℓ) := ⟨!![a * p, -(M * y); M, 1], by simp; grind⟩
  have k : (M : Af ℓ) ∈ box ℓ M := by simpa using natCast_mul_mem_box (ℓ := ℓ) (M := M) (one_mem _)
  refine DoubleCoset.mem_doubleCoset.2 ⟨fin (upper (M * ℓ * b.1 : Af ℓ) * u), fin_mem_level.2 (mul_mem ?_ ?_), fin v, fin_mem_level.2 ?_,
    (isCls_hecke h d _).eq (((isCls_fin _).mul (isCls_hecke h d none)).mul (isCls_fin v)) (by simp) ?_⟩
  iterate 3 simp [u, v, k, order, mul_assoc, natCast_mul_mem_box, mul_mem]
  change _ = (upper _).1 * u.1 * _ * _; simp [heckeRepresentativeFinite, u, v]; grind

theorem inv_smul_mem_box {p : Away ℓ} (d : ¬p.1 ∣ M) {x} (h : x ∈ box ℓ M) : (p.1 : ℚ)⁻¹ • x ∈ box ℓ M ↔ ‖ev p x‖ < 1 := by
  have e : ‖(M : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 (p.2.1.coprime_iff_not_dvd.2 d)
  rw [← norm_div_prime_le_one, div_eq_inv_mul]
  refine ⟨fun k => by simpa [e] using k p, fun k q => ?_⟩
  obtain rfl | n := eq_or_ne p q
  · simpa [e] using k
  · simpa [norm_other_prime p.2.1 (Subtype.coe_ne_coe.2 n)] using h q

theorem inv_smul_mem_order {p : Away ℓ} (d : ¬p.1 ∣ M) {m} (h : m ∈ order ℓ M M) :
    (p.1 : ℚ)⁻¹ • m ∈ order ℓ M M ↔ ‖ev p (m 0 0)‖ < 1 ∧ ‖ev p (m 0 1)‖ < 1 ∧ ‖ev p (m 1 0)‖ < 1 ∧ ‖ev p (m 1 1)‖ < 1 :=
  (inv_smul_mem_box p.2.1.not_dvd_one h.1).and <| (inv_smul_mem_box d h.2.1).and <|
    (inv_smul_mem_box d h.2.2.1).and (inv_smul_mem_box p.2.1.not_dvd_one h.2.2.2)

theorem IsCls.existsUnique_hecke (h : p.Prime) (d : ¬p ∣ M * ℓ) {t m} (o : m ∈ order ℓ M M) (k : IsCls t (√p • 1) m) :
    ∃! i, (hecke ℓ M p i)⁻¹ * t ∈ U ℓ M := by
  obtain ⟨p, rfl⟩ : ∃ q : Away ℓ, q.1 = p := ⟨⟨p, h, by rintro rfl; simp at d⟩, rfl⟩
  have z := h.ne_zero
  have e : m.det = p.1 := by simpa using k.det_eq (q := p.1) (by simp)
  have s (x : Matrix (Fin 2) (Fin 2) (Af ℓ)) : (p.1 : ℚ)⁻¹ • (p.1 : Af ℓ) • x = x := by ext; simp [z]
  have f i : (heckeRepresentativeFinite ℓ M p i).det = p.1 := by cases i <;> simp [heckeRepresentativeFinite]
  have c i : (hecke ℓ M p i)⁻¹ * t ∈ U ℓ M ↔ (p.1 : ℚ)⁻¹ • ((heckeRepresentativeFinite ℓ M p i).adjugate * m) ∈ order ℓ M M := by
    let u : SL(2, Af ℓ) := ⟨(p.1 : ℚ)⁻¹ • ((heckeRepresentativeFinite ℓ M p i).adjugate * m), by ext; simp [det_adjugate, e, f, ← sq, z]⟩
    rw [k.eq ((isCls_hecke h d i).mul (isCls_fin u)) (by simp) (by simp [u, ← mul_assoc, mul_adjugate, f, s]), inv_mul_cancel_left, fin_mem_level]
  simp only [c, inv_smul_mem_order (fun k => d (k.mul_right ℓ)) (mul_mem (adjugate_mem_order (heckeRepresentativeFinite_mem _)) o)]
  replace e : ev p (m 0 0) * ev p (m 1 1) - ev p (m 0 1) * ev p (m 1 0) = p.1 := by simpa [det_fin_two] using congrArg (ev p) e
  have l {N : ℕ} {x} (h : x ∈ box ℓ N) : ‖ev p x‖ ≤ 1 := mem_box_one.1 (box_le_Zhat h) p
  have w {N : ℕ} {x} (h : x ∈ box ℓ N) : (p.1 : ℝ)⁻¹ * ‖ev p x‖ < 1 := by
    simpa using (mul_le_of_le_one_right (norm_nonneg _) (l h)).trans_lt (Padic.norm_p_lt_one (p := p))
  refine (existsUnique_congr fun i => ?_).1 (existsUnique_row (Padic.norm_natCast_eq_one_iff.2 (h.coprime_iff_not_dvd.2 d))
    ⟨l (N := 1) o.1, l o.2.1, l o.2.2.1, l (N := 1) o.2.2.2⟩ (e ▸ Padic.norm_p_lt_one) ?_)
  · cases i <;> simp [heckeRepresentativeFinite, adjugate_fin_two, vecMul, dotProduct, w (N := 1) o.1, w o.2.1, w o.2.2.1, w (N := 1) o.2.2.2, sub_eq_add_neg]
  · simp only [← norm_div_prime_le_one]
    refine fun ⟨a, b, c, d⟩ => norm_one.not_lt (norm_div_prime_le_one (p := p).1 (le_of_eq_of_le (congrArg _ ?_)
      ((PadicInt.subring p).sub_mem (Subring.mul_mem _ a d) (Subring.mul_mem _ b c))))
    field_simp; exact e.symm

theorem mem_heckeSet_iff_isCls (h : p.Prime) (d : ¬p ∣ M * ℓ) {t} : t ∈ heckeSet ℓ M p ↔ ∃ m ∈ order ℓ M M, IsCls t (√p • 1) m := by
  refine ⟨isCls_of_mem_heckeSet h d, fun ⟨m, o, k⟩ => ?_⟩
  obtain ⟨i, u, -⟩ := k.existsUnique_hecke h d o
  simpa using mul_mul_mem_heckeSet (one_mem _) (hecke_mem h d i) u

theorem existsUnique_hecke (h : p.Prime) (d : ¬p ∣ M * ℓ) {t} (m : t ∈ heckeSet ℓ M p) : ∃! i, (hecke ℓ M p i)⁻¹ * t ∈ U ℓ M :=
  have ⟨_, o, k⟩ := isCls_of_mem_heckeSet h d m; k.existsUnique_hecke h d o

theorem IsCls.inv {g : G ℓ} {r m} : IsCls g r m → IsCls g⁻¹ r.adjugate m.adjugate := by
  rintro ⟨x, a, rfl⟩
  have e : x.1.1.adjugate.det = x.1.1.det := by simp [det_adjugate]
  refine ⟨⟨.mk'' x.1.1.adjugate (e ▸ isUnits_det_units x.1), x.2.imp fun _ => .imp_right e.trans⟩, ?_,
    eq_inv_of_mul_eq_one_left ((cls_eq_cls (g := 1) (h := _ * x)).2 ⟨_, adjugate_mul x.1.1⟩).symm⟩
  simp [a, adjugate_fin_two, ← Matrix.ext_iff]

theorem inv_mem_heckeSet (h : p.Prime) (d : ¬p ∣ M * ℓ) {t} (m : t ∈ heckeSet ℓ M p) : t⁻¹ ∈ heckeSet ℓ M p :=
  have ⟨_, o, k⟩ := isCls_of_mem_heckeSet h d m
  (mem_heckeSet_iff_isCls h d).2 ⟨_, adjugate_mem_order o, by simpa [adjugate_smul] using k.inv⟩

theorem mem_heckeSet (h : p.Prime) (d : ¬p ∣ M * ℓ) {t} :
    t ∈ heckeSet ℓ M p ↔ ∃ g : AdelicGLRationalDet ℓ, ∃ m ∈ order ℓ M M, g.1.1 = pairMat (√p • 1, m) ∧ cls g = t :=
  (mem_heckeSet_iff_isCls h d).trans ⟨fun ⟨m, o, g, e⟩ => ⟨g, m, o, e⟩, fun ⟨g, m, o, e⟩ => ⟨m, o, g, e⟩⟩

theorem conj_mem_heckeSet (h : p.Prime) (d : ¬p ∣ M * ℓ) {k t} (u : k ∈ DiagonalModLevelUnits ℓ M) (m : t ∈ heckeSet ℓ M p) :
    conj (finiteAdelicGL k) t ∈ heckeSet ℓ M p :=
  have ⟨_, o, c⟩ := isCls_of_mem_heckeSet h d m
  (mem_heckeSet_iff_isCls h d).2 ⟨_, mul_mem (mul_mem u.1 o) u.2, c.conj k⟩

theorem sum_hecke_reps (h : p.Prime) (d : ¬p ∣ M * ℓ) {E : Type*} [AddCommMonoid E] (φ : G ℓ → E) (l : ∀ u ∈ U ℓ M, ∀ g, φ (g * u) = φ g)
    (t : Option (Fin p) → G ℓ) (m : ∀ i, t i ∈ heckeSet ℓ M p) (n : ∀ i j, (t i)⁻¹ * t j ∈ U ℓ M → (hecke ℓ M p i)⁻¹ * hecke ℓ M p j ∈ U ℓ M) :
    ∑ i, φ (t i) = ∑ i, φ (hecke ℓ M p i) := by
  choose σ a using fun i => (existsUnique_hecke h d (m i)).exists
  refine Fintype.sum_bijective σ (Finite.injective_iff_bijective.1 fun i j e => ?_) _ _ fun i => by simpa using l _ (a i) (hecke ℓ M p (σ i))
  exact (existsUnique_hecke h d (hecke_mem h d j)).unique (n i j (by simpa [e, mul_assoc] using mul_mem (inv_mem (a i)) (a j))) (by simp)

theorem OfLevel.hecke {φ : G ℓ → ℝ} (l : OfLevel M φ) (h : p.Prime) (d : ¬p ∣ M * ℓ) : OfLevel M fun g => ∑ i, φ (g * hecke ℓ M p i) := by
  have k g := sum_hecke_reps h d (fun t => φ (g * t)) fun u m t => by rw [← mul_assoc, l.mul_right u m]
  refine ⟨fun u m g => ?_, fun u m g => ?_⟩
  · simp only [mul_assoc]
    exact k g _ (fun i => by simpa using mul_mul_mem_heckeSet m (hecke_mem h d i) (one_mem _)) (by simp [mul_assoc])
  · rw [← k _ _ (fun i => conj_mem_heckeSet h d m (hecke_mem h d i)) fun i j a => by simpa using conj_mem_U (inv_mem m) a]
    simp only [← map_mul, l.conj u m]

end Maass.Adelic
