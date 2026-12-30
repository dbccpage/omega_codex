import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Square.EigenvaluePlaces

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open Grand Grand.Place GaussianFoundations.Laurent QuaternionForms Filter Topology Diagonal
open GaussianFoundations GaussianFoundations.Galois
open Grand.Variety (late Consts)

variable {L : GaussianFoundations.Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {𝓖 : Setting L n} {𝔞 : ℝ → ℝ × ℝ → Set S.R} {D D' : ℝ × ℝ} {θ : ℝ}
  {K R : Type} [OpField K] [Consts K S.F] [CField R] (h : Facts S 𝓖 K)

theorem tensorPow_theta (fr : Frame) (k : ℕ) (D) : standardTensorPower fr k (S.theta D) = S.theta ((k : ℝ) • D) := by
  have p := isPow_tensorPower fr k (S.theta D)
  generalize standardTensorPower fr k (S.theta D) = c at p
  induction p with
  | zero => simp
  | succ _ _ _ e => simp [e, add_smul, theta_add]

include h

theorem Facts.exists_scene (f : IsFiltration S 𝔞) (D0 : 0 ≤ D) (j : InPower K S.F R late) {C k : ℕ} (z : k ≠ 0) (large : 1 ≤ S.G (S.Γ ((C : ℝ) • D + D')) ⊥) :
    ∃ T : Scene S.Amb S.G (fun i a => {s | Has 𝔞 i ((i + a : ℝ) • D) (j.hom s)}) (C * k), (∀ s, T.ρ s = act S (UltraPower.map late (S.root k) (j.hom s))) ∧
      (∀ r, S.G (T.W r) ⊥ = S.G (S.Γ ((r / k : ℝ) • D + D')) ⊥) ∧
      ∀ i r, T.X i r = ⨆ (c) (_ : Has 𝔞 (i / k) (((i + r) / k : ℝ) • D) c), (S.im (S.theta ((C : ℝ) • D)) D').map (act S c) := by
  obtain ⟨W, hW⟩ : ∃ W : ℝ → Submodule S.Λ S.Amb, ∀ r, W r = S.im (S.theta ((C - r) • D)) (r • D + D') := ⟨_, fun _ => rfl⟩
  let X (θ t : ℝ) := ⨆ (c) (_ : Has 𝔞 θ (t • D) c), (W 0).map (act S c)
  have w {θ a c r r'} (m : Has 𝔞 θ (a • D) c) (e : r + a = r') : (W r).map (act S c) ≤ W r' := by
    rw [hW, hW, ← e, add_smul, add_comm (r • D) (a • D), add_assoc]
    refine le_trans (le_of_eq ?_) (Submodule.map_mono (f := act S _) (im_le (f.le _ _ m)))
    rw [im_eq, im_eq, map_act, map_act, theta_mul, ← (commute_theta _ c).eq]
    congr 4; module
  have x {θ a c θ₁ θ₂ r r'} (m : Has 𝔞 θ (a • D) c) (e : θ + θ₁ = θ₂) (e' : a + r = r') : (X θ₁ r).map (act S c) ≤ X θ₂ r' := by
    simp only [X, Submodule.map_iSup, map_act, ← e, ← e', add_smul]
    exact iSup₂_le fun _ l => le_iSup₂_of_le _ (f.has_mul m l) le_rfl
  have top : W ((C * k : ℕ) / k) = S.Γ ((C : ℝ) • D + D') := by simp [hW, z, im_eq, Module.End.one_eq_id, -Module.toModuleEnd_apply]
  let J : InPower K S.F R late := ⟨(UltraPower.map late (S.root k)).comp j.hom, fun m => by
    obtain ⟨x, e⟩ := j.const m
    choose y q using fun i => h.root_const z (x i)
    exact ⟨y, (congrArg _ (funext q)).trans ((UltraPower.map_mk ..).symm.trans (congrArg (UltraPower.map late (S.root k)) e))⟩⟩
  refine ⟨⟨(act S).comp J.hom.toRingHom, fun r => W (r / k), fun i r => X (i / k) ((i + r) / k), fun i r => iSup₂_le fun c m => w m (by simp), fun {i a s} m => ?_,
    top ▸ S.finite _, top ▸ (one_pos.trans_le large).ne', fun α _ Y le stable => ?_⟩, fun _ => rfl, fun r => (congrArg (S.G · ⊥) (hW _)).trans (len_unit (isUnit_theta _) _),
    by simp [X, hW]⟩
  · have m : Has 𝔞 (i / k) (((i + a) / k : ℝ) • D) (J.hom s) := by simpa only [map_mul, h.root_theta z, smul_smul, inv_mul_eq_div] using! f.root z m
    exact ⟨fun r => w m (by push_cast; ring), fun _ _ => x m (by push_cast; ring) (by push_cast; ring)⟩
  rw [top] at le ⊢
  refine h.stages large R J α Y le fun P c => Submodule.map_le_iff_le_comap.1 (stable (act S _) ?_ ?_ P)
  all_goals have m := zero_smul ℝ D ▸ f.has_const h (h.mem_consts.2 ⟨c, rfl⟩)
  exacts [fun _ => w m (add_zero _), fun _ _ => x m (zero_add _) (zero_add _)]

theorem Facts.decides : Decides S 𝓖 := fun 𝔞 f D p₁ p₂ ⟨σ, mσ, uσ⟩ b mem u ex ε ε0 D' fr => by
  have D0 : 0 ≤ D := ⟨p₁.le, p₂.le⟩
  have mono {θ θ' t t' : ℝ} {s} (m : Has 𝔞 θ (t • D) s) (l : θ' ≤ θ) (l' : t ≤ t') := f.has_mono m l (smul_le_smul_of_nonneg_right l' D0)
  obtain ⟨R, _, j, b', eb, lift, dense, rules⟩ := ex.exists_rules h f p₁ p₂ mem
  have lim {a} (p : 0 < a) (b : ℝ) := tendsto_atTop_add_const_right _ b (tendsto_natCast_atTop_atTop.atTop_mul_const p)
  obtain ⟨C, long, q₁, q₂, large⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 + ε)).and <| ((lim p₁ D'.1).eventually_gt_atTop 0).and <|
    ((lim p₂ D'.2).eventually_gt_atTop 0).and (((tendsto_pow_atTop h.dim).comp ((lim p₁ D'.1).atTop_mul_atTop₀ (lim p₂ D'.2))).const_mul_atTop S.vol_pos |>.eventually_ge_atTop 1)).exists
  have vol : S.G (S.Γ ((C : ℝ) • D + D')) ⊥ = _ := S.len_eq q₁ q₂
  refine ENNReal.tendsto_nhds_zero.2 fun e e0 => by_contra fun bad => ?_
  obtain ⟨δ, δ0, small⟩ := ENNReal.exists_nnreal_pos_mul_lt (S.finite ((C : ℝ) • D + D')) e0.ne'
  obtain ⟨N, N0, big⟩ := ((eventually_gt_atTop 0).and ((lim ε0 0).eventually_ge_atTop 4)).exists
  choose k le bad using fun i => frequently_atTop.1 (not_eventually.1 bad) ((i + 1) * N)
  replace le (i) : i < k i / N := (Nat.le_div_iff_mul_le N0).2 (le i)
  have grow (i) : i < k i := (le i).trans_le (Nat.div_le_self ..)
  have k0 (i) : (0 : ℝ) < k i := Nat.cast_pos.2 (grow i).bot_lt
  have η (i) : 4 * (k i / N : ℕ) ≤ ε * k i := by
    have : ((k i / N : ℕ) * N : ℝ) ≤ k i := mod_cast Nat.div_mul_le_self ..
    nlinarith [(k i / N).cast_nonneg (α := ℝ)]
  choose T ρ W X using fun i => h.exists_scene f D0 j (grow i).ne_bot (vol ▸ ENNReal.one_le_ofReal.2 large)
  have top (i) : S.G ((T i).W (C * k i)) ⊥ = S.G (S.Γ ((C : ℝ) • D + D')) ⊥ := by rw [W, Nat.cast_mul, mul_div_cancel_right₀ _ (k0 i).ne']
  have unit {s' s D} (e : j.hom s' = S.theta D * s) (u : IsUnit s) : IsUnit s' := (SubAux.isUnit_map j.hom).1 (e ▸ (isUnit_theta _).mul u)
  obtain ⟨i, lt⟩ := rules.exists_lt (n := k) (η := (k · / N)) (C := 2 * C * N + 1)
    (M := fun _ => (⨆ c ∈ 𝔞 (1 - ε) ((1 + ε) • D), S.im c D').map (act S (S.theta ((C - (1 + ε)) • D))))
    ⟨fun m a => mono (zero_smul ℝ D ▸ f.has_const h (h.mem_consts.2 (j.const m))) (by simp) (by simp),
      fun x y => by simpa [← add_smul, add_add_add_comm] using f.has_mul x y, fun m => mono m (by simp) (by simp)⟩ dense
    ((lift _ (isFunction_of_mem (f.le _ _ mσ))).imp fun _ e => ⟨by simpa [e] using has_of_mem mσ, unit e uσ⟩) (unit eb u) (by simpa [eb] using has_of_mem (f.zero _ mem))
    (fun q s ⟨t, ⟨o, l⟩, m⟩ => by
      obtain ⟨k, z, big⟩ := ((eventually_gt_atTop 0).and ((lim (sub_pos.2 l) 0).eventually_ge_atTop 1)).exists
      exact ⟨k, ⌈k * t⌉₊, ⌈t⌉₊, _, z, by linarith [Nat.ceil_lt_add_one (a := k * t) (by positivity)], isPow_tensorPower default k s, mono m (by simp) (by simp [Nat.le_ceil]),
        mono (smul_smul (k : ℝ) t D ▸ f.has_pow h m ((isPow_tensorPower ..).map j.hom)) (by simp) (by simp [Nat.le_ceil])⟩)
    T (tendsto_atTop_mono (le · |>.le) tendsto_id)
    (fun i => ⟨(Nat.cast_le (α := ℝ)).1 (by push_cast; nlinarith [η i, k0 i, (k i / N).cast_nonneg (α := ℝ)]), by
      nlinarith [le i, Nat.mul_le_mul_left C (Nat.lt_div_mul_add (a := k i) N0).le, Nat.mul_le_mul_left (C * N) (le i), Nat.zero_le (C * N * i)]⟩)
    (fun a => by
      have c := ((tendsto_const_div_atTop_nhds_zero_nat (a : ℝ)).comp (tendsto_atTop_mono (grow · |>.le) tendsto_id)).const_sub (C : ℝ)
      have c₁ := (c.mul_const D.1).add_const D'.1
      have c₂ := (c.mul_const D.2).add_const D'.2
      rw [sub_zero] at c₁ c₂
      refine (div_self (one_pos.trans_le large).ne' ▸ (((c₁.mul c₂).pow S.d).const_mul S.vol).div_const _).congr' ?_
      filter_upwards [c₁.eventually_const_lt q₁, c₂.eventually_const_lt q₂, eventually_ge_atTop a] with i x y l
      have := S.vol_pos
      have C1 : 1 ≤ C := by exact_mod_cast show (1 : ℝ) ≤ C by linarith
      rw [top, vol, W, Nat.cast_sub (by nlinarith [grow i]), sub_div, Nat.cast_mul, mul_div_cancel_right₀ _ (k0 i).ne', ENNReal.toReal_div]
      exact congrArg₂ _ ((congrArg _ (S.len_eq x y)).trans (ENNReal.toReal_ofReal (by positivity))).symm (ENNReal.toReal_ofReal (by positivity)).symm)
    (fun i => isPow_tensorPower fr (k i) b') (fun i a r x y => X i a r ▸ iSup₂_le fun c m => by
      replace x : (k i : ℝ) ≤ a + 4 * (k i / N : ℕ) := mod_cast x
      replace y : (a + r : ℝ) ≤ k i + 3 * (k i / N : ℕ) := mod_cast y
      refine le_trans (le_of_eq ?_) (Submodule.map_mono (le_iSup₂ (f := fun c _ => S.im c D') _
        (mono m ((le_div_iff₀ (k0 i)).2 (by linarith [η i])) ((div_le_iff₀ (k0 i)).2 (by linarith [η i, (k i / N).cast_nonneg (α := ℝ)])))))
      rw [im_eq, im_eq, map_act, map_act, theta_mul, ← (commute_theta _ c).eq, ← add_smul, sub_add_cancel]) (NNReal.coe_pos.2 δ0)
  rw [top, ENNReal.ofReal_coe_nnreal] at lt
  refine bad i (le_trans ?_ (lt.trans small).le)
  rw [← S.G.map_eq ((Module.End.isUnit_iff _).1 ((isUnit_theta ((C - (1 + ε)) • D)).map (act S))).1, X]
  refine S.G.mono_left (le_trans (le_of_eq ?_) (Submodule.map_mono (le_iSup₂ 1 (by simpa using f.has_const h (one_mem _)))))
  simp only [im_eq, ρ, map_act]
  rw [show j.hom (standardTensorPower fr _ b') = standardTensorPower fr _ (j.hom b') from map_tensorPower fr j.hom.toNHom, eb, map_mul (standardTensorPower ..), tensorPow_theta, map_mul (UltraPower.map ..),
    h.root_theta (grow i).ne_bot, inv_smul_smul₀ (k0 i).ne', Square.term, one_mul, Nat.floor_natCast, one_mul, ← (commute_theta ((C : ℝ) • D) _).eq, theta_mul, theta_mul]
  congr 3
  exacts [congrArg _ (by module), (map_tensorPower fr (UltraPower.map late (S.root _)).toNHom).symm]

end FormsAsCovers.Blur.Skoda
