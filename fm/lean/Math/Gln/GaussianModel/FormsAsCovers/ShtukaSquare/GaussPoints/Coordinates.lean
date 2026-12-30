import Gln.GaussianModel.AllRanks.MirrorAutomorphism.GenericCrossings

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand Grand.Mirror Filter Topology Finset 𝔸 Matrix NumberField Far

variable {n : ℕ} [HasField n] {κ : Type} [Fintype κ] [DecidableEq κ] {p : Nat.Primes}

variable (n κ) in
structure Coords where
  e : (Fin n → ℚ) ≃ₗ[ℚ] κ → Fld n
  linear (c t) : e (mult n c *ᵥ t) = c • e t
  int : (Fin n → ℤ) →+ κ → 𝓞 (Fld n)
  coe_int (z j) : (int z j : Fld n) = e (z ·) j

omit [DecidableEq κ] in
theorem nonempty_coords (h : Fintype.card κ = frank n) : Nonempty (Coords n κ) := by
  obtain ⟨e, B, lin, int⟩ := exists_coords (1 : GL (Fin n) 𝔸)
  let q := Fintype.equivFinOfCardEq h
  refine ⟨e.trans (.funCongrLeft _ _ q), fun c t => by rw [← multAt_one, LinearEquiv.trans_apply, lin]; rfl,
    .mk' (fun z j => ∑ i, z i • B (q j) i) fun _ _ => by ext; simp [add_mul, sum_add_distrib], fun z j => ?_⟩
  rw [pi_eq_sum_univ' (z · : _ → ℚ)]; simp only [map_sum, map_smul]; simp [int, Algebra.smul_def]

namespace Coords
variable (E : Coords n κ)

def mat : Matrix κ κ (Fld n) →+* Matrix (Fin n) (Fin n) ℚ :=
  (LinearMap.toMatrixAlgEquiv'.toRingHom.comp E.e.symm.conjRingEquiv.toRingHom).comp
    ⟨⟨⟨fun A => A.mulVecLin.restrictScalars ℚ, by ext; simp⟩, fun _ _ => by ext; simp⟩, by ext; simp, fun _ _ => by ext; simp⟩

@[simp] theorem mat_mulVec (A t) : E.e (E.mat A *ᵥ t) = A *ᵥ E.e t :=
  (congrArg E.e (LinearMap.toMatrix'_mulVec (E.e.symm.conjRingEquiv (A.mulVecLin.restrictScalars ℚ)) t)).trans (E.e.apply_symm_apply _)

theorem ext {A B : Matrix (Fin n) (Fin n) ℚ} (h : ∀ t, E.e (A *ᵥ t) = E.e (B *ᵥ t)) : A = B := ext_iff_mulVec.2 fun t => E.e.injective (h t)

theorem commute_mat (A c) : Commute (E.mat A) (mult n c) := E.ext fun t => by simp only [← mulVec_mulVec, mat_mulVec, E.linear, mulVec_smul]

theorem det_mat {A} (h : A.det = 1) : (E.mat A).det = 1 := by
  refine (LinearMap.det_toMatrix' _).trans ((LinearMap.det_conj (A.mulVecLin.restrictScalars ℚ) E.e.symm).trans ?_)
  rw [LinearMap.det_restrictScalars, ← toLin'_apply', LinearMap.det_toLin', h, map_one]

omit [DecidableEq κ] in
theorem exists_index : ∃ N > 0, ∀ x : κ → 𝓞 (Fld n), ∃ z, E.int z = N • x := by
  obtain ⟨S, top⟩ := (Module.Finite.iff_addGroup_fg.1 (inferInstance : Module.Finite ℤ (κ → 𝓞 (Fld n)))).out
  obtain ⟨⟨N, ne⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun x : S × Fin n => E.e.symm (x.1.1 ·) x.2
  refine ⟨N.natAbs, by simpa using ne, fun x => ?_⟩
  have : AddSubgroup.closure S ≤ E.int.range.comap (zsmulAddGroupHom N) := (AddSubgroup.closure_le _).2 fun x m => by
    choose z e using fun i => h (⟨x, m⟩, i)
    exact ⟨z, funext fun j => RingOfIntegers.ext (by rw [E.coe_int, show (z · : _ → ℚ) = N • E.e.symm (x ·) from funext e, map_zsmul]; simp)⟩
  obtain ⟨z, e⟩ := this (top ▸ AddSubgroup.mem_top (N.sign • x))
  exact ⟨z, e.trans (by rw [zsmulAddGroupHom_apply, smul_smul, Int.mul_sign_self, natCast_zsmul])⟩

omit [DecidableEq κ] in
theorem exists_bound : ∃ C > (0 : ℝ), ∀ t (r : ℝ), 0 ≤ r → ((∀ i, |(t i : ℝ)| ≤ r) → ∀ (σ : Fld n →+* ℂ) j, ‖σ (E.e t j)‖ ≤ C * r) ∧
    ((∀ (σ : Fld n →+* ℂ) j, ‖σ (E.e t j)‖ ≤ r) → ∀ i, |(t i : ℝ)| ≤ C * r) := by
  classical
  choose a h using fun i j => ((Algebra.traceForm ℚ (Fld n)).toDual (traceForm_nondegenerate ..)).surjective (.proj i ∘ₗ E.e.symm.toLinearMap ∘ₗ LinearMap.single ℚ (fun _ : κ => Fld n) j)
  obtain ⟨C, C0, l, l'⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((eventually_all.2 fun x : (Fld n →+* ℂ) × κ => eventually_ge_atTop (∑ i, ‖x.1 (E.e (Pi.single i 1) x.2)‖)).and
    (eventually_all.2 fun i => eventually_ge_atTop (∑ j, ∑ σ : Fld n →ₐ[ℚ] ℂ, ‖σ (a i j)‖)))).exists
  refine ⟨C, C0, fun t r z => ⟨fun b σ j => ?_, fun b i => ?_⟩⟩
  · grw [← l (σ, j), sum_mul, pi_eq_sum_univ' t, map_sum, Finset.sum_apply, map_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    grw [← b i, map_smul]; simp [Algebra.smul_def, mul_comm]
  have : t i = ∑ j, Algebra.trace ℚ _ (a i j * E.e t j) := by
    conv_lhs => rw [← E.e.symm_apply_apply t, ← univ_sum_single (E.e t), map_sum, Finset.sum_apply]
    exact sum_congr rfl fun j _ => (congr($(h i j) (E.e t j))).symm
  rw [← Complex.norm_ratCast, this, ← eq_ratCast (algebraMap ℚ ℂ), map_sum]
  grw [← l' i]; simp only [trace_eq_sum_embeddings, sum_mul]
  exact norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun σ _ => by rw [map_mul, norm_mul]; gcongr; exact b σ j

theorem exists_mat_le : ∃ C > (0 : ℝ), ∀ A (r : ℝ), 0 ≤ r → (∀ (σ : Fld n →+* ℂ) a b, ‖σ (A a b)‖ ≤ r) → ∀ i j, |(E.mat A i j : ℝ)| ≤ C * r := by
  obtain ⟨C, C0, h⟩ := E.exists_bound
  refine ⟨C * ((Fintype.card κ + 1) * C), by positivity, fun A r z l i j => ?_⟩
  have := (h (E.mat A *ᵥ Pi.single j 1) ((Fintype.card κ + 1) * C * r) (by positivity)).2 (fun σ a => by
    rw [mat_mulVec, mulVec, dotProduct, map_sum]
    grw [norm_sum_le, sum_le_card_nsmul _ _ (r * (C * 1)) fun b _ => ?_, card_univ, nsmul_eq_mul]; · nlinarith
    grw [map_mul, norm_mul, l, (h _ 1 zero_le_one).1 fun k => by rw [Pi.single_apply]; split <;> simp]) i
  simpa [mul_assoc] using this

theorem exists_int_mat {N : ℕ} (h : ∀ x : κ → 𝓞 (Fld n), ∃ z, E.int z = N • x) (A : Matrix κ κ (𝓞 (Fld n))) :
    ∃ Z : Matrix (Fin n) (Fin n) ℤ, Z.map (↑) = E.mat (N • A.map (↑)) := by
  choose z e using fun j => h (A *ᵥ E.int (Pi.single j 1))
  refine ⟨.of fun i j => z j i, ext_of_mulVec_single fun j => E.e.injective (funext fun a => ?_)⟩
  have s : (fun i => ((Pi.single j 1 : Fin n → ℤ) i : ℚ)) = Pi.single j 1 := by ext; simp [Pi.single_apply]
  rw [mat_mulVec, mulVec_single_one]
  refine (E.coe_int (z j) a).symm.trans ?_
  simp [e, mulVec, dotProduct, E.coe_int, s, mul_sum, mul_assoc]

theorem int_mulVec {Z : Matrix (Fin n) (Fin n) ℤ} {A} (h : Z.map (↑) = E.mat A) (z j) : (E.int (Z *ᵥ z) j : Fld n) = (A *ᵥ (E.int z ·)) j := by
  simp only [coe_int]; rw [← mat_mulVec, ← h]; exact congrArg (E.e · j) (funext fun _ => by simp [mulVec, dotProduct])

end Coords

omit [HasField n] in
theorem det_one_add_smul {R : Type} [CommRing R] {S : Matrix (Fin n) (Fin n) ℤ} (z : S * S = 0) (x : R) : (1 + x • S.map (↑) : Matrix _ _ R).det = 1 := by
  obtain ⟨u, -, e⟩ := Polynomial.isUnit_iff.1 (isUnit_charpolyRev_of_isNilpotent ⟨2, (sq S).trans z⟩)
  obtain rfl : u = 1 := by simpa [← e] using S.eval_charpolyRev
  have := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) (-x)) e
  rw [charpolyRev, RingHom.map_det, map_one, map_one] at this
  refine .trans (congrArg _ ?_) this.symm
  ext i j; simp [one_apply, apply_ite, -Polynomial.coe_eval₂RingHom]; simp

omit [HasField n] in
theorem exists_level {β : Set (GL (Fin n) 𝔸)} (m : β ∈ 𝓝 1) : ∃ r > (0 : ℝ), ∃ N > 0, ∀ g : GL (Fin n) 𝔸, g.1.det = 1 →
    (∀ i j, |((g.1 - 1) i j).1| ≤ r ∧ ((g.1 - 1) i j).2 ∈ multiples (N : ℕ)) → g ∈ β := by
  obtain ⟨U, u, sub⟩ := (mem_nhds_subtype ..).1 (SpecialLinearGroup.continuous_toGL.tendsto' 1 1 (map_one _) m)
  have : Tendsto (fun A : Fin n × Fin n → 𝔸 => (.of A.curry + 1 : Matrix _ _ 𝔸)) (𝓝 0) (𝓝 1) :=
    Continuous.tendsto' ((continuous_matrix fun i j => continuous_apply (i, j)).add continuous_const) _ _ (zero_add _)
  have v := this u
  rw [Filter.mem_map, nhds_pi] at v
  obtain ⟨I, -, V, v, le⟩ := Filter.mem_pi.1 v
  obtain ⟨⟨r, N⟩, ⟨r0, N0⟩, h⟩ := ((Metric.nhds_basis_closedBall (x := (0 : ℝ))).prod_nhds hasBasis_multiples).mem_iff.1 (iInter_mem.2 v : (⋂ i, V i) ∈ 𝓝 (0 : 𝔸))
  refine ⟨r, r0, N, N0.bot_lt, fun g d near => ?_⟩
  have := le (a := fun x => (g.1 - 1) x.1 x.2) fun x _ => Set.mem_iInter.1 (h ⟨mem_closedBall_zero_iff.2 (near ..).1, (near ..).2⟩) x
  exact Set.mem_of_eq_of_mem (y := SpecialLinearGroup.toGL ⟨g.1, d⟩) (Units.ext rfl) (@sub ⟨g.1, d⟩ (show g.1 ∈ U from Set.mem_of_eq_of_mem (sub_add_cancel g.1 1).symm this))

end FormsAsCovers.Blur.Gauss
