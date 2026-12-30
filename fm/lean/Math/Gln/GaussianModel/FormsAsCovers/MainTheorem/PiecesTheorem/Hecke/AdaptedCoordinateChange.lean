import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.Main

noncomputable section
namespace FormsAsCovers.Summit.Hecke
open Grand Grand.𝔸 FormsAsCovers.Tube FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Hecke FormsAsCovers.Tests.Cusp NumberField
open scoped Matrix
variable {n N : ℕ} {u g : GL (Fin n) 𝔸} {x y : Frame n}

theorem commute_real (one : realGL u = 1) (a : GL (Fin n) ℝ) : Commute u (adelic (a, 1)) := by
  have e (i j) : (u.1 i j).1 = (1 : Matrix _ _ ℝ) i j := congrArg (·.1 i j) one
  refine Units.ext (Matrix.ext fun i j => Prod.ext ?_ ?_) <;>
    simp [Matrix.mul_apply, adelic_apply, Prod.fst_sum, Prod.snd_sum, e, Matrix.one_apply, apply_ite Subtype.val]

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {γ : GL (Fin (frank n)) (𝓞 (Fld n))} {M : Matrix (Fin (frank n)) (Fin (frank n)) (𝓞 (Fld n))}

def rebase (γ : GL (Fin (frank n)) (𝓞 (Fld n))) : Frame n := ((intCastGL ℝ).prod (intCastGL Zhat)) (Units.map (toInt (coords n).vec).toMonoidHom γ)

theorem isInt_rebase : IsInt (adelic (rebase γ)) (toInt (coords n).vec γ.1) := Matrix.ext fun i j => by rw [adelic_apply]; rfl

theorem linear_int (i : IsInt g (toInt (coords n).vec M)) : reframe g ∈ linearGL n := reframe_mem fun a => by
  rw [i]; exact (((Commute.one_right _).smul_right a).map (toInt _)).map (Int.castRingHom 𝔸).mapMatrix

theorem rebase_mem : rebase γ ∈ frames n := linear_int isInt_rebase

theorem span_rebase [NeZero N] : span N x = span N (x * rebase γ) := span_rat ((congrArg (adelic x * ·) (adelic_int _).symm).trans (map_mul adelic x (rebase γ)).symm)

theorem commute_times (l : reframe g ∈ linearGL n) (b) : g * times b = times b * g := by
  have : g⁻¹ * times b * g = times b := .trans (by simp [times, reframe, mul_assoc]) (conj_mult l b)
  nth_rw 1 [← this]; group

theorem exists_toInt {A} (i : IsInt g A) (l : reframe g ∈ linearGL n) : ∃ M, toInt (coords n).vec M = A := by
  let φ : (Fin (frank n) → 𝓞 (Fld n)) →ₗ[𝓞 (Fld n)] _ := ⟨⟨fun v => (coords n).vec.symm (A *ᵥ (coords n).vec v), by simp [Matrix.mulVec_add]⟩, fun a v => by
    obtain rfl | z := eq_or_ne a 0
    · simp
    have c := congrArg Units.val (commute_times l (.mk0 (a : Fld n) (by simpa)))
    rw [Units.val_mul, Units.val_mul, i, isInt_mult (a := a) rfl, ← cast_mul, ← cast_mul] at c
    rw [AddEquiv.symm_apply_eq, RingHom.id_apply, ← Tube.scalar_mulVec, ← Tube.scalar_mulVec, AddEquiv.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (· *ᵥ _) (Matrix.map_injective (fun _ _ e => Int.cast_injective (congrArg Prod.fst e)) c)⟩
  refine ⟨φ.toMatrix', Matrix.mulVec_injective (funext ((coords n).vec.surjective.forall.2 fun v => ?_))⟩
  rw [toInt_mulVec, LinearMap.toMatrix'_mulVec]; exact AddEquiv.apply_symm_apply ..

theorem exists_factor {R : Type} [CommRing R] {k : ℕ} {A B : Matrix (Fin k) (Fin k) R} (l : B.mulVecLin.range ≤ A.mulVecLin.range) : ∃ X, A * X = B := by
  choose v e using fun j => l ⟨Pi.single j 1, rfl⟩
  exact ⟨(Matrix.of v)ᵀ, Matrix.ext fun i j => (congrFun (e j) i).trans (by simp)⟩

variable (G : Good n N)

theorem exists_adapted : ∃ (γ : Subspace n G.v.asIdeal → GL _ _) (g : _ → GL (Fin n) 𝔸) (m : _ → Fin (frank n) → ℕ),
    (∀ o, m o ≤ 1 ∧ IsInt (g o) (toInt (coords n).vec (.diagonal (G.ϖ ^ m o ·)))) ∧
    ∀ s, ∀ x ∈ frames n, ∃ o, ∃ y ∈ frames n, adelic (x * rebase (γ o)) * g o = G.windows.u s * adelic y := by
  have z : G.ϖ ≠ 0 := fun e => G.b.ne_zero (by simp [G.eq, e])
  have pr : Prime G.ϖ := (Ideal.span_singleton_prime z).1 (G.gen ▸ G.v.isPrime)
  have ker {v} : reduce (frank n) G.v.asIdeal v = 0 ↔ ∀ i, G.ϖ ∣ v i :=
    funext_iff.trans (forall_congr' fun _ => Ideal.Quotient.eq_zero_iff_mem.trans (G.gen ▸ Ideal.mem_span_singleton))
  have mem (o : Subspace n G.v.asIdeal) (v) : G.ϖ ^ 1 • v ∈ o.comap (reduce _ _) := by rw [Submodule.mem_comap, ker.2 (by simp)]; exact zero_mem _
  choose γ m eq using fun o => exists_smith pr (mem o)
  have le (o i) : m o i ≤ 1 := (pow_dvd_pow_iff z pr.not_isUnit).1 <| by
    simpa only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      using mem_smith.1 ((eq o).le (mem o ((γ o).1 *ᵥ 1))) i
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (G.gen ▸ G.mem)
  choose g int using fun o => exists_isInt (A := toInt (coords n).vec (.diagonal (G.ϖ ^ m o ·))) (B := toInt (coords n).vec (.diagonal fun i => G.ϖ ^ (1 - m o i) * q)) (by
    rw [← map_mul, ← map_natCast (toInt (coords n).vec), Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_natCast, hq]
    simp only [← mul_assoc, pow_mul_pow_sub _ (le o _), pow_one]) G.prime.ne_zero
  refine ⟨γ, g, m, fun o => ⟨le o, int o⟩, fun s x mx => ?_⟩
  obtain ⟨y, my, a, e⟩ := exists_shifts mx (G.windows.linear s)
  have win_iff {v} : v ∈ win (ratGL a) ↔ (adelic x).1 *ᵥ v ∈ win (G.windows.u s) := by rw [← mulVec_mem_adelicLattice_mul_iff (g := adelic x), e, adelicLattice_mul_adelic]
  obtain ⟨A, hA⟩ := Clears.exists_int (γ := a) (d := 1) fun v h => by
    obtain ⟨t, -, h⟩ := G.windows.mem.1 (win_iff.1 h)
    rw [one_nsmul, ← mulVec_mem_adelicLattice_mul_iff (g := adelic x), mul_one, ← one_mul (adelic x), adelicLattice_mul_adelic, one_mul, ← sub_add_cancel (_ *ᵥ v) (vector t)]
    exact add_mem (mem_adelicLattice_one_iff.2 ((isInt_mult G.eq).le h)) (mem_adelicLattice_one_iff.2 (finite_diag_mem _))
  have i : IsInt (ratGL a) A := Matrix.ext fun i j => by simpa [ratGL] using (congrArg (algebraMap ℚ 𝔸 <| · i j) hA).symm
  obtain ⟨M, rfl⟩ := exists_toInt i (by rw [eq_inv_mul_of_mul_eq e, map_mul, map_mul, map_inv]; exact mul_mem (inv_mem mx) (mul_mem (G.windows.linear s) my))
  let o : Subspace n G.v.asIdeal := M.mulVecLin.range.map (reduce _ _)
  have r := (eq o).symm.trans <| Submodule.comap_map_eq_self fun v h => by
    choose t ht using ker.1 h
    obtain ⟨w, k⟩ := i.exists_of_mem (v := (coords n).vec v) <| win_iff.2 <| G.windows.mono bot_le <| by
      rw [G.windows.adelicLattice_bot_eq G.gen G.eq, ← adelicLattice_mul_adelic (x := x), ← commute_times mx, mulVec_mem_adelicLattice_mul_iff]
      exact Windows.vector_mem G.gen G.eq fun i => G.gen ▸ Ideal.mem_span_singleton.2 ⟨_, ht i⟩
    obtain ⟨w, rfl⟩ := (coords n).vec.surjective w
    exact ⟨w, by simpa using k⟩
  obtain ⟨⟨X, hX⟩, Y, hY⟩ := And.intro (exists_factor r.le) (exists_factor r.ge)
  obtain ⟨X, rfl⟩ : IsUnit X := (Matrix.isUnit_iff_isUnit_det _).2 <| .of_mul_eq_one_right Y.det <|
    (mul_eq_left₀ ((det_smith (γ := γ o) (c := m o)).ne_zero_iff.2 (pow_ne_zero _ z))).1 (by rw [← Matrix.det_mul, ← Matrix.det_mul, ← mul_assoc, hY, hX])
  refine ⟨o, y * rebase X, mul_mem my rebase_mem, ?_⟩
  rw [map_mul, map_mul, ← mul_assoc, ← e, mul_assoc, mul_assoc]
  refine congrArg _ (Units.ext ?_)
  rw [Units.val_mul, Units.val_mul, isInt_rebase, isInt_rebase, i, int o, ← cast_mul, ← cast_mul, ← map_mul, ← map_mul, hX]; rfl

variable {c : Chain n} {h : GL (Fin n) 𝔸} {a : 𝓞 (Fld n)} {b : (Fld n)ˣ}

theorem age_covec (s : Stays (view c h)) (f : c.IsFixed) (m : h ∈ linearGL n) (e : b.1 = a) (l : c.fieldAnomaly b < duration (view c h)) {v} (z : v ≠ 0) :
    age (view c h).mirror ((coords n).covec (a • v)) = age (view c h).mirror ((coords n).covec v) + c.fieldAnomaly b := by
  have k := (s.fixes_view f m e).mirror
  rw [s.fieldAnomaly_mirror f m e (min_lt_of_left_lt l)] at k
  rw [← k.age (isInt_mult e).transpose s.mirror (by rwa [s.duration_mirror]) (by simpa), transpose_toInt, Matrix.transpose_smul, Matrix.transpose_one, Tube.scalar_mulVec]

omit [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem fieldAnomaly_le {d : ℕ} (f : c.IsFixed) (s : c.z = 0) (z : d ≠ 0) (m : ↑d ∈ G.v.asIdeal) : c.fieldAnomaly G.b ≤ c.zp d := by
  obtain ⟨q, e⟩ := Ideal.mem_span_singleton.1 (G.gen ▸ m)
  rw [← anomaly_eq s z, ← c.fieldAnomaly_rat (a := .mk0 d (by simpa)) (by simp), f.fieldAnomaly_of_sharp s, f.fieldAnomaly_of_sharp s, G.eq, Units.val_mk0]
  refine neg_le_neg (mul_le_mul_of_nonneg_left (Real.log_le_log (FinitePlace.pos_iff.2 (by simpa)) ?_) (c.zFin_nonneg _))
  rw [show (d : Fld n) = G.ϖ * q by simpa using congrArg (algebraMap _ (Fld n)) e, map_mul]
  exact mul_le_of_le_one_right (apply_nonneg ..) (Chain.Period.mk_le_one.2 (c.prime.valuation_le_one q))

attribute [local irreducible] duration age

theorem moved [NeZero N] {m : Fin (frank n) → ℕ} (f : c.IsFixed) (mx : x ∈ frames n) (i : In (G.p * N) (view c 1) x)
    (l : c.zp (G.p * N) < duration (look (view c 1) x)) (le : m ≤ 1)
    (int : IsInt g (toInt (coords n).vec (.diagonal (G.ϖ ^ m ·)))) (e : adelic x * g = u * adelic y) :
    let A := look (view c 1) x; let B := look (view (inWindow u c) 1) y
    In N (view (inWindow u c) 1) y ∧ |duration B - duration A| ≤ c.zp G.p ∧ (∃ κ, ∀ i, left B i = left A i + m i * c.fieldAnomaly G.b - κ) ∧
      ∃ κ, ∀ i, right B i = right A i + -(m i * c.fieldAnomaly G.b) - κ := by
  intro A B
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (G.gen ▸ G.mem)
  have z := mul_ne_zero G.prime.ne_zero (NeZero.ne N)
  have zp (d) : A.zp d = c.zp d := by simp [A, look]
  have eq : g⁻¹ • A = B := by simp only [A, B, view_inWindow, look, ← mul_smul, ← mul_inv_rev, e]
  obtain ⟨s, a, ⟨s₁, s₂⟩, ⟨t₁, t₂⟩, p₁, p₂⟩ := Accurate.sub (c := A) i.2 i.1 z (zp _ ▸ l) (B := toInt (coords n).vec (.diagonal fun i => G.ϖ ^ (1 - m i) * q)) (by
    rw [← map_mul, ← map_natCast (toInt (coords n).vec), Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_natCast, hq]
    simp only [← mul_assoc, pow_mul_pow_sub _ (show m _ ≤ 1 from le _), pow_one]) rfl int
  simp only [eq, zp] at s a s₁ s₂ t₁ t₂ p₁ p₂
  replace p₁ (j) := p₁ ((coords n).vec (Pi.single j 1)) (by simp)
  replace p₂ (j) := p₂ ((coords n).covec (Pi.single j 1)) (by simp)
  simp only [← Matrix.mulVec_transpose, transpose_toInt, toInt_mulVec, Matrix.diagonal_transpose, Matrix.diagonal_mulVec_single, mul_one] at p₁ p₂
  have ev : view c (Frame.toGL x) = A := view_toGL ..
  have lp : A.zp G.p < duration A := by linarith [zParameter_mul (c := A) i.1.sharp z, zp (G.p * N), Chain.fibreWeight_nonneg (c := A) (p := N)]
  have zm := Stays.mirror_zp_eq_of_min_lt_duration (c := A) i.1 G.prime.ne_zero (min_lt_of_left_lt lp)
  have lz := fieldAnomaly_le G f (by simpa [← view_toGL] using i.1.sharp) z (by simpa using Ideal.mul_mem_right _ _ G.mem)
  have st : Stays (view c (Frame.toGL x)) := ev ▸ i.1
  have a₁ (j) := st.age_smul (v := Pi.single j 1) f mx G.eq (ev ▸ lz.trans_lt l) (by simp)
  have a₂ (j) := age_covec (v := Pi.single j q) st f mx G.eq (ev ▸ lz.trans_lt l) (by simpa using right_ne_zero_of_mul (hq ▸ Nat.cast_ne_zero.2 G.prime.ne_zero))
  have a₃ (j) := Stays.age_nsmul (c := A.mirror) (v := (coords n).covec (Pi.single j 1)) i.1.mirror G.prime.ne_zero (by rwa [zm, i.1.duration_mirror]) (by simp)
  simp only [← map_nsmul, ← Pi.single_smul, nsmul_one, smul_eq_mul, mul_one, ev, zm, zp, hq] at a₁ a₂ a₃
  refine ⟨⟨s, a⟩, by unfold duration; exact abs_le.2 ⟨by linarith, by linarith⟩, ⟨start A - start B - A.G (g • Chain.origin n), fun j => ?_⟩,
    stop B - stop A + A.G (g • Chain.origin n), fun j => ?_⟩ <;> specialize p₁ j <;> specialize p₂ j <;> obtain o | o := Nat.le_one_iff_eq_zero_or_eq_one.1 (le j) <;>
    simp only [o, Tube.left, Tube.right, pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, one_mul, Nat.cast_zero, Nat.cast_one] at p₁ p₂ ⊢ <;> linarith [a₁ j, a₂ j, a₃ j]

end FormsAsCovers.Summit.Hecke
