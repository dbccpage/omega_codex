import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.RealDigits
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.ChangeOfFrequency
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Positive.Setting.Digits
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct Matrix
variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m) {δ : I → ℝ} {τ : ℝ}

def bil (i : I) : S.A ⊗[ℤ_[2]] S.A →ₗ[ℤ_[2]] ℤ_[2] :=
  (2 * (S.M i : ℤ) ^ 2) • (m.tr ∘ₗ LinearMap.mul' ℤ_[2] m.O ∘ₗ
    TensorProduct.map (m.d ∘ₗ LinearMap.fst ℤ_[2] m.O (Fin S.k → ℤ_[2])) (LinearMap.fst ℤ_[2] m.O (Fin S.k → ℤ_[2]))) -
  (S.x i : ℤ) ^ 2 • ∑ l, LinearMap.mul' ℤ_[2] ℤ_[2] ∘ₗ
    TensorProduct.map (LinearMap.proj l ∘ₗ LinearMap.snd ℤ_[2] m.O (Fin S.k → ℤ_[2]))
      (LinearMap.proj l ∘ₗ LinearMap.snd ℤ_[2] m.O (Fin S.k → ℤ_[2]))

theorem bil_tmul (i : I) (y y' : S.A) : bil S i (y ⊗ₜ y') =
    2 * (S.M i : ℤ_[2]) ^ 2 * m.tr (m.d y.1 * y'.1) - (S.x i : ℤ_[2]) ^ 2 * ∑ l, y.2 l * y'.2 l := by
  simp [bil]

def inner (δ : I → ℝ) (τ : ℝ) (i : I) : W.Flag (Res ℤ_[2] S.A (S.n i)) := (S.P δ τ i + S.Lo δ τ i)

theorem window_large : ∀ᶠ i in I.𝒰, I.U i ^ 3 ≤ √(S.x i) * Real.exp (-S.K * I.U i) := by
  have h := S.size_x.sqrt.mul (Index.HasSize.exp (I := I) (-S.K))
  filter_upwards [h.gt_of_sizeLE (Index.Negligible.pow (Index.hasSize_U (I := I)).sizeLE 3)
    (by linarith [S.large, S.cover.one_le])] with i h using (le_abs_self _).trans h.le

theorem load (hδ : ∀ i, 0 < δ i) :
    W.Load (fun i => windowLaw W (S.x i)) (fun i => δ i * Real.exp (-S.K * I.U i)) fun i => δ i * I.U i := by
  filter_upwards [window_large S, I.eventually_ge 2] with i h two
  have pos := mul_pos (hδ i) (I.U_pos i)
  refine ⟨pos, ?_⟩
  rw [windowLaw, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top, ← withDensity_const]
  refine withDensity_mono (.of_forall fun ω => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs with w
  · obtain ⟨p, -, le, -⟩ := Galois.mem_window.1 w
    have q : (0 : ℝ) < W.char ω := Nat.cast_pos.2 p.pos
    have l : Real.log (W.char ω) ≤ 2 * √(W.char ω) := by
      linarith [Real.log_le_self (Real.sqrt_nonneg (W.char ω)), Real.log_sqrt q.le]
    have u : 2 * I.U i ≤ √(W.char ω) * Real.exp (-S.K * I.U i) :=
      le_trans (by nlinarith [sq_nonneg (I.U i)]) (h.trans (by gcongr))
    rw [← ENNReal.ofReal_mul pos.le, mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hδ i).le)
    rw [← mul_div_assoc, div_le_iff₀ q]
    calc _ ≤ √(W.char ω) * (2 * I.U i) := by nlinarith
      _ ≤ √(W.char ω) * (√(W.char ω) * Real.exp (-S.K * I.U i)) := by gcongr
      _ = _ := by rw [← mul_assoc, Real.mul_self_sqrt q.le, mul_comm]
  · simp

variable [StateTheory] [HeightAverageLaws] [S.HasAverages] [W.HasShtukas]

theorem state_inner (hδ : ∀ i, 0 < δ i) (φ : W.Fibre I) (τ : ℝ) : φ.State (inner S δ τ) :=
  have a := state_P S hδ (W.generic I) τ
  have b := S.state_Lo hδ (W.generic I) τ
  (W.generic_finer φ).state (a.sum b (Fibre.isSum_self _ _ _) (a.tame.tame_add₃ b.tame))

theorem light_Lo (hδ : ∀ i, 0 < δ i) (τ : ℝ) : W.Light (S.Lo δ τ) fun i => δ i * I.U i :=
  (S.low_Lo hδ τ).light.mono one_pos (.of_forall fun i => by nlinarith [hδ i, I.one_le i])

theorem mor_inner (hδ : ∀ i, 0 < δ i) (τ : ℝ) : (W.generic I).Mor (S.P δ τ) (inner S δ τ) (fun _ => .id _) ∧
    (W.generic I).Mor (S.Lo δ τ) (inner S δ τ) fun _ => .id _ := by
  have a := state_P S hδ (W.generic I) τ
  have b := S.state_Lo hδ (W.generic I) τ
  have z := Fibre.state_zero (φ := W.generic I) a.sample
  exact ⟨(a.self.sum b.zero a a z b (Fibre.isSum_self _ _ _) (Fibre.isSum_self _ _ _)).congr (.of_eq (by simp)) (.refl _),
    (a.zero.sum b.self z a b b (Fibre.isSum_self _ _ _) (Fibre.isSum_self _ _ _)).congr (.of_eq (by simp)) (.refl _)⟩

theorem mor_bil (adj : S.Adjoint) (hδ : ∀ i, 0 < δ i) {τ : ℕ} (le : τ ≤ 3 * S.top) :
    (W.generic I).Mor (S.avg (.refl _ _) (inner S δ τ) (fun i => S.x i) (fun i => δ i * √(S.x i)) 1 1)
      (fun i => ((2 : ℝ) • S.β (τ + 3 + 2 * S.a) i)) fun i => Res.map (S.n i) (bil S i) := by
  obtain ⟨t1, t2⟩ := top_ge S
  have le' : (τ : ℝ) ≤ 3 * S.top := by exact_mod_cast le
  have xp i : (0 : ℝ) < S.x i := Nat.cast_pos.2 (S.x_pos i)
  have a φ := state_P S hδ φ τ
  have b φ := S.state_Lo hδ φ τ
  have t φ := S.state_β φ (τ + 3 + 2 * S.a)
  have sx : I.SizeLE (fun i => (S.x i : ℝ) ^ 2) (2 * S.a) := by simpa [sq, two_mul] using (S.size_x.mul S.size_x).sizeLE
  refine (HasAverages.averages (S := S) _ (state_inner S hδ _ τ)).out (Δ := fun i => δ i * Real.exp (-S.K * I.U i))
    (.of_over (fun i => mul_pos (hδ i) (Real.sqrt_pos.2 (xp i))) .one .one) ((t _).smul zero_le_two)
    ((S.light_β _ _).dil 2) ((window_large S).mono fun i h => ?_) ?_
  · have := hδ i
    rw [div_le_iff₀ (xp i)]
    calc _ ≤ δ i * √(S.x i) * (√(S.x i) * Real.exp (-S.K * I.U i)) := by gcongr
      _ = _ := by linear_combination δ i * Real.exp (-S.K * I.U i) * Real.mul_self_sqrt (xp i).le
  filter_upwards [adj δ τ hδ le, (load S hδ).pairing (a (W.generic I)).tame (b (W.generic I)).tame (light_P S hδ τ)
    (light_Lo S hδ τ)] with ω adj pr ov
  replace adj := adj ov
  set φ := W.fibre I ω fun i => δ i * Real.exp (-S.K * I.U i)
  have two {f} (h : φ.Mor (S.P δ τ) (S.β (τ + 3 + 2 * S.a)) f) (k : φ.Mor (S.Lo δ τ) (S.β (τ + 3 + 2 * S.a)) f) :
      φ.Mor (inner S δ τ) (fun i => ((2 : ℝ) • S.β (τ + 3 + 2 * S.a) i)) f := by
    exact (h.sum k (a φ) (t φ) (b φ) (t φ)
      (Fibre.isSum_add_of_pair (a φ).normed (b φ).normed (pr.trans (Fibre.pairing_of_self ..)).le)
      (Fibre.isSum_add_of_pair (t φ).normed (t φ).normed (by simp [Fibre.pairing_self, GaussianFoundations.Flag.pair_self]))).congr (.refl _)
      (.of_eq (by simp [flag_add_self_eq_two_smul]))
  have real (l) (c : I → ℤ) (h : I.SizeLE (fun i => c i) (2 * S.a)) : φ.Mor (inner S δ τ)
      (fun i => ((2 : ℝ) • S.β (τ + 3 + 2 * S.a) i)) fun i => (c i • AddMonoidHom.id _).comp (S.flags.yr l i) := by
    refine two ((S.mor_β φ h (by positivity) le_rfl (by linarith)).comp (morphism_realCoordinate S hδ φ τ.cast_nonneg (by linarith) l)
      (a φ) (S.state_β _ _) (t φ)) ((S.state_Z hδ φ _).along_mor (a φ).sample (.of_forall S.inl_split) (t φ)
      (Fibre.Mor.zero.of_eq (.of_forall fun i => Res.hom_ext fun y => ?_)))
    exact (smul_zero (A := Res ℤ_[2] ℤ_[2] (S.n i)) (c i)).symm
  refine ⟨fun l => (real l (fun i => -(S.x i : ℤ) ^ 2) (by simpa using sx.neg)).of_eq (.of_forall fun i => ?_), ?_⟩
  · simp only [← map_zsmul_id, Flags.yr, dir, ← Res.map_comp]
    congr 1
    refine LinearMap.ext fun y => ?_
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    simp [bil_tmul, unit, Pi.single_apply]
  let r i l : ℝ := S.M i * (W.char (ω i) / S.x i) * S.flat (S.F.π (S.X.g (ω i))) l
  let c l i : ℤ := round (S.M i * S.x i * (W.char (ω i) * S.flat (S.F.π (S.X.g (ω i))) l)) - (S.x i : ℤ) ^ 2 * round (r i l)
  refine ((two adj.1 adj.2).add (Fibre.Mor.finsetSum Finset.univ fun l _ => real l (c l) ?_)).of_eq (.of_forall fun i => ?_)
  · refine sx.of_le (.of_forall fun i => ?_)
    have e : S.M i * S.x i * (W.char (ω i) * S.flat (S.F.π (S.X.g (ω i))) l) = (S.x i : ℝ) ^ 2 * r i l := by
      have := xp i
      simp only [r]
      field_simp
    have h1 : (1 : ℝ) ≤ (S.x i : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (S.x_pos i))
    obtain ⟨p1, p2⟩ := abs_le.1 (abs_sub_round (r i l))
    obtain ⟨q1, q2⟩ := abs_le.1 (abs_sub_round ((S.x i : ℝ) ^ 2 * r i l))
    simp only [c, e, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · simp only [← map_zsmul_id, Flags.yr, dir, ← Res.map_comp, ← Res.map_sum, ← Res.map_add]
    congr 1
    refine LinearMap.ext fun y => ?_
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    simp [bil_tmul, form, vec, c, r, Colours.lab, sub_mul, Finset.mul_sum, mul_assoc, (m.small I).comm y.1]

variable [ElementFunctorNoiseTheory]

theorem composite (adj : S.Adjoint) (loc : S.X.Local S.K S.p) (hδ : ∀ i, 0 < δ i) {u : ℝ} (hu : 0 < u) {σ : ℕ}
    (le : σ ≤ S.top) : ∀ᶠ ω in I.nearly fun _ => W.above S.p, ∀ z : I → S.A,
    (W.fibre I ω 0).Mor (fun i => ((u : ℝ) • S.β σ i)) (S.P (fun i => u * δ i * √(S.x i)) (σ + 1 : ℕ))
      (fun i => S.dir S.rid i (z i)) →
    (let φ := W.fibre I ω (fun i => δ i * I.U i ^ 20);
      (φ.N fun i => ((u : ℝ) • S.β (σ + 7 : ℕ) i)).map (φ.hom fun i => S.dir S.rid i (z i)) ≤
        φ.N (S.P δ (σ + 8 : ℕ)) ⊔ φ.N (S.Lo δ (σ + 8 : ℕ))) →
    ∃ (ν : I → ℝ) (b : _), (∀ i, 0 < ν i) ∧ Tendsto ν I.𝒰 (𝓝 1) ∧ S.Keeps b ∧ (W.fibre I ω 0).Mor (fun i => ((u * u : ℝ) • S.β σ i))
      (fun i => ((2 : ℝ) • S.β ((σ + 14 : ℕ) + 3 + 2 * S.a) i)) fun i => Res.map (S.n i) <|
        .toSpanSingleton ℤ_[2] _ (bil S i (S.stride i (ν i)⁻¹ 1 (b i)⁻¹ (S.stride i (ν i) 1 (b i) (z i)) ⊗ₜ z i)) := by
  obtain ⟨t1, t2⟩ := top_ge S
  have le' : (σ : ℝ) ≤ S.top := by exact_mod_cast le
  have hs i : 0 < δ i * √(S.x i) := mul_pos (hδ i) (Real.sqrt_pos.2 (Nat.cast_pos.2 (S.x_pos i)))
  have sb (τ : ℕ) := (S.state_β (W.generic I) τ).smul hu.le
  have A (τ : ℕ) := HasAverages.averages S.rid (sb τ)
  have A' (τ : ℕ) := HasAverages.averages (S := S) (.refl _ _) (state_inner S hδ (W.generic I) τ)
  filter_upwards [HasAverages.loc (Δ := fun i => δ i * I.U i ^ 20) S.rid (.refl _ _) loc (sb (σ + 7))
    (state_inner S hδ _ (σ + 8 : ℕ)) ((S.light_β _ _).dil u)
    (((light_P S hδ _).light_add₂ (light_Lo S hδ _)).mono one_pos (.of_forall fun i => by
      have := I.U_pos i
      rw [one_mul, le_div_iff₀ (by positivity), mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (I.one_le i) (by norm_num)) (hδ i).le))
    hs (fun i => mul_pos (hδ i) (pow_pos (I.U_pos i) _)) (by
      simpa [Pi.div_def, mul_div_mul_left _ _ (hδ _).ne'] using
        S.size_x.sqrt.div ((Index.hasSize_U (I := I)).pow 20))] with ω h z m0 low
  have G := W.generic_finer (W.fibre I ω 0)
  obtain ⟨ν, b, ν1, tν, tb, m2⟩ := h (fun i => .toSpanSingleton _ _ (z i)) <| by
    have G := W.generic_finer (W.fibre I ω fun i => δ i * I.U i ^ 20)
    simp only [← dir_rid]
    exact ((G.state (sb _)).mor_iff (state_inner S hδ _ _)).2 fun y hy => sup_le (α := AddSubgroup _)
      (((state_P S hδ _ _).N_le_iff (state_inner S hδ _ _)).2 (G.mor (mor_inner S hδ _).1))
      (((S.state_Lo hδ _ _).N_le_iff (state_inner S hδ _ _)).2 (G.mor (mor_inner S hδ _).2)) (low ⟨y, hy, rfl⟩)
  have hb : S.Keeps b := .of_tendsto tb
  have f1 : S.Fit _ _ 1 1 := .of_over hs .one .one
  have νp i : 0 < ν i := one_pos.trans_le (ν1 i)
  have sν : I.HasSize ν 0 := ⟨.of_forall νp, (tν.log one_ne_zero).div_atTop I.tendsto⟩
  have fb : S.Fit (fun i => ν i * S.x i) (ν * fun i => δ i * √(S.x i)) 1 b :=
    ⟨⟨0 + S.a, by linarith, sν.mul S.size_x⟩, fun i => mul_pos (νp i) (hs i), .one, hb.over⟩
  have m0' := (m0.smul u).congr (Z := fun i => ((u * u : ℝ) • S.β σ i))
    (.of_eq (.of_forall fun i => (dil_mul hu.le hu.le _).symm))
    (G.same (by simpa only [P, mul_assoc] using ((averages_rid_beta S (σ + 1 : ℕ)).dil_eq f1 hu).symm :
      (W.generic I).Same (fun i => (u : ℝ) • S.P (fun i => u * δ i * √(S.x i)) (σ + 1 : ℕ) i)
        (S.avg S.rid (fun i => (u : ℝ) • S.β (σ + 1 : ℕ) i) (fun i => S.x i) (fun i => δ i * √(S.x i)) 1 1)))
  have m1 := G.mor <| (A (σ + 1)).stride (sb (σ + 7))
    (fun c hc => (S.mor_β _ hc (by positivity) (by push_cast; linarith) (by push_cast; linarith)).smul u)
    f1 .one hb (one_mul _).symm (one_mul _).symm νp tν (fun _ => rfl) (fun _ => rfl)
  have m3 := G.mor <| (A' (σ + 8)).stride (state_inner S hδ _ (σ + 14 : ℕ))
    (fun c hc => (mor_P S hδ _ hc (by norm_num) (by positivity) (by push_cast; linarith) (by push_cast; linarith)).sum
      (S.mor_Lo hδ _ hc (by positivity) (by push_cast; linarith) (by push_cast; linarith))
      (state_P S hδ _ (σ + 8 : ℕ)) (state_P S hδ _ (σ + 14 : ℕ)) (S.state_Lo hδ _ (σ + 8 : ℕ))
      (S.state_Lo hδ _ (σ + 14 : ℕ)) (Fibre.isSum_self _ _ _) (Fibre.isSum_self _ _ _))
    fb .one hb.inv (one_mul _).symm (mul_inv_cancel _).symm (ν := fun i => (ν i)⁻¹) (fun i => inv_pos.2 (νp i))
    (by simpa using tν.inv₀ one_ne_zero) (fun i => (inv_mul_cancel_left₀ (νp i).ne' _).symm)
    (fun i => (inv_mul_cancel_left₀ (νp i).ne' _).symm)
  have m4 := G.mor (mor_bil S adj hδ (τ := σ + 14) (by have := S.flags.le_top; simp only at this; omega))
  have s0 := (S.state_β (W.fibre I ω 0) σ).smul (mul_pos hu hu).le
  have s1 := G.state ((A (σ + 1)).state f1)
  have s2 := G.state ((A (σ + 7)).state fb)
  have s3 := G.state ((A' (σ + 8)).state fb)
  have s4 := G.state ((A' (σ + 14)).state f1)
  refine ⟨ν, b, νp, tν, hb, (m4.comp (m3.comp (m2.comp (m1.comp m0' s0 s1 s2) s0 s2 s3) s0 s3 s4) s0 s4
    ((S.state_β _ _).smul zero_le_two)).of_eq (.of_forall fun i => ?_)⟩
  simp only [dir_rid, conj_rid, ← Res.map_comp]
  congr 1
  ext
  simp

theorem sign (adj : S.Adjoint) (vec : S.HasVector) (tame : ¬S.X.Wild S.K S.p) (v : Spot) (hv : v.p = S.p) :
    S.flags.Sign v := by
  intro x q fix δ hδ
  rcases I.𝒰.em fun i => 0 ≤ q i with h | neg
  · exact .of_forall fun _ _ => h
  obtain ⟨t1, t2⟩ := top_ge S
  have t0 : 2 * S.a + 100 ≤ S.top := S.flags.le_top
  have loc : S.X.Local S.K S.p := ((S.cover.prime S.prime (S.F.ramified ▸ S.notMem)).resolve_left tame).1
  have all := eventually_countable_forall.2 fun u : ℕ =>
    composite S adj loc hδ (u := (u + 1 : ℝ)⁻¹) (by positivity) (σ := 2 * S.a + 2) (by omega)
  rw [← hv] at all
  filter_upwards [vec v x q hv fix (neg.mono fun i h => by omega),
    all.filter_mono (W.nearly_anchored_le_above (H := fun _ => m.V.G) (.of_forall fun _ => le_rfl) fun _ => v)]
    with ω vec all C
  obtain ⟨u, z, c, w, c0, sc, sw, fz, norm, mor⟩ := vec δ C
  have low (σ : ℕ) (h : 2 * S.a + 2 ≤ σ) (k : σ + 1 ≤ S.top) := C.low (j := Nat.pair u σ) (τ := σ + 1)
    (fun i => S.dir S.rid i (z i, fun l => (w i l : ℤ_[2]))) (Nat.succ_le_succ h) k
    (fz.mono fun i e y => by
      obtain ⟨y, rfl⟩ := Res.mk_surjective y
      rw [dir_rid]
      exact congrArg (Res.mk ℤ_[2] (S.n i)) (((m.V.conj _).map_smul y (z i)).trans (congrArg (y • ·) e)))
    (by simpa using mor σ k)
  obtain ⟨ν, b, νp, tν, hb, h⟩ := all u (fun i => (z i, fun l => (w i l : ℤ_[2])))
    (by simpa using (low _ le_rfl (by omega)).1 (u + 1)⁻¹ (by positivity))
    (by simpa only [Nat.unpair_pair] using (low (2 * S.a + 2 + 7) (by omega) (by omega)).2)
  let N i := S.stretched i (ν i)⁻¹ 1 (b i)⁻¹ * S.stretched i (ν i) 1 (b i)
  let Q i : ℤ := 2 * (S.M i : ℤ) ^ 6 * ((c i * (S.p : ℤ) ^ S.j₀ i) ^ 2 * q i)
  let B i : ℤ := Q i - (S.x i : ℤ) ^ 2 * ∑ l, (∑ l', N i l l' * w i l') * w i l
  let E i : ℝ := (S.x i : ℝ) ^ 2 *
    ∑ l, ∑ l', (N i l l' - (S.M i : ℝ) ^ 4 * (1 : Matrix (Fin S.k) (Fin S.k) ℝ) l l') * w i l' * w i l
  have split i : (B i : ℝ) + E i = Q i - (S.x i : ℝ) ^ 2 * ∑ l, (S.M i : ℝ) ^ 4 * w i l * w i l := by
    simp [B, E, sub_mul, Matrix.one_apply, Finset.sum_mul, mul_sub]
  have sx := (S.size_x.pow 2).sizeLE
  have sE : I.SizeLE E (17 + 2 * S.a) := by
    refine (sx.mul (.sum (a := 6 + 4 + 4) fun l _ => .sum fun l' _ => .mul (.mul ?_ (sw l')) (sw l))).mono
      (by push_cast; linarith)
    refine ((sizeLE_of_intSize S.size_sq).const_mul (3 * S.k)).of_le
      ((hb.and (abs_le_two_of_tendsto tν)).mono fun i ⟨k, k'⟩ => ?_)
    have r := S.stretched_mul i (νp i).ne' k' 1 (b i)⁻¹ 1 (b i) l l'
    rw [← S.F.map_mul _ k.1 (b i)⁻¹.1 (inv_mem k.1)] at r
    simpa [π_one, twoSidedMul_one] using r
  have sB : I.SizeLE (fun i => B i) (50 * S.top) := by
    simp only [eq_sub_of_add_eq (split _), Q]
    push_cast
    exact .sub (.sub ((((S.size_M.pow 6).sizeLE.const_mul 2).mul (((sc.mul S.size_pow.sizeLE).pow 2).mul
      fix.negligible)).mono (by push_cast; linarith))
      ((sx.mul (.sum fun l _ => ((S.size_M.pow 4).sizeLE.mul (sw l)).mul (sw l))).mono (by push_cast; linarith)))
      (sE.mono (by linarith))
  have small : I.SizeLE (fun i => B i) (17 + 2 * S.a) := by
    refine (S.sizeLE_of_mor sB (by positivity) two_pos (by positivity) (by push_cast; linarith) (by positivity)
      (by push_cast; linarith) (h.of_eq ?_)).mono (by push_cast; linarith)
    filter_upwards [norm, hb.over] with i e k
    rw [← map_zsmul_id, Res.map_eq_map, ← LinearMap.comp_apply (S.stride ..), stride, stride, turn_comp]
    intro y
    convert Submodule.smul_mem _ (y * 2 * (S.M i : ℤ_[2]) ^ 6) e using 1
    have : ((S.M i : ℤ) ^ 2 • LinearMap.mulLeftRight ℤ_[2] (m.V.ρ (1 : S.X.Γ).2, m.V.ρ (b i)⁻¹.2)) ∘ₗ
        ((S.M i : ℤ) ^ 2 • LinearMap.mulLeftRight ℤ_[2] (m.V.ρ (1 : S.X.Γ).2, m.V.ρ (b i).2)) =
        (S.M i : ℤ_[2]) ^ 4 • LinearMap.id := by
      rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← pow_add, ← Int.cast_smul_eq_zsmul ℤ_[2]]
      ext
      simp [m.V.map_one, mul_assoc, m.V.mul_inv k.2]
    rw [this]
    change (LinearMap.toSpanSingleton ℤ_[2] _ (bil S i (S.turn _ (N i) _ ⊗ₜ _))) y - _ = _
    rw [LinearMap.smul_apply]
    simp [bil_tmul, turn, B, Q, mulVec, dotProduct]
    ring
  filter_upwards [((S.size_M.pow 6).mul (S.size_pow.pow 2)).gt_of_sizeLE (small.add sE) (by push_cast; linarith), neg, c0]
    with i lt neg c0
  exfalso
  have q1 : (q i : ℝ) ≤ -1 := by exact_mod_cast (show q i ≤ -1 by omega)
  have c1 : (1 : ℝ) ≤ (c i : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs c0)
  have p0 : 0 ≤ (S.x i : ℝ) ^ 2 * ∑ l, (S.M i : ℝ) ^ 4 * w i l * w i l :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => by rw [mul_assoc, ← sq]; positivity)
  have p1 : (0 : ℝ) ≤ (S.M i : ℝ) ^ 6 * ((S.p : ℝ) ^ S.j₀ i) ^ 2 := by positivity
  have p2 := mul_le_mul_of_nonneg_left (show (c i : ℝ) ^ 2 * q i ≤ -1 by nlinarith) p1
  have := (abs_lt.1 lt).1
  simp only [split, Q] at this
  push_cast at this
  linarith

end ShtukaTheory.Positive.Setting.Digits
