import Gln.GaussianModel.RankTwo.Planes.Polynomials.Jets
import Gln.GaussianModel.RankTwo.Planes.Matrices.Frame

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Polynomial Finset Topology
open GaussianFoundations.Motives (Qbar)
attribute [local irreducible] modByMonic divByMonic
variable {τ : Scale} {κ κ' : Type} [Finite κ] [Finite κ'] {R R' : (τ → Qbar) → Prop} {f m : τ → Qbar[X]} {Q : Width τ} {t v ε θ : ℝ} {a c c' : Qbar}
  {T : τ → Qbar[X] → Qbar[X]} {L L' : Lin} {k n : τ → ℕ}

theorem IsOper.mono [RingClosed R] [RingClosed R'] (h : IsOper R T) (l : ∀ x, R x → R' x) : IsOper R' T := .of_monomials h.1 fun _ s => (h.2 (.X_pow s)).mono l

theorem IsMonic.mono [RingClosed R] [RingClosed R'] (h : IsMonic R Q m t) (l : ∀ x, R x → R' x) : IsMonic R' Q m t := ⟨h.1, h.2.mono l, h.3.mono l, h.4⟩

namespace Acts
variable (𝒜 : Acts Q R L) (φ : Hom L L') [RingClosed R]

theorem map_oper : (𝒜.map φ).oper κ κ' T = φ.onMap (𝒜.oper κ κ' T) := 𝒜.map_op ..
theorem map_jet : (𝒜.map φ).jet κ c ε = φ.onMap (𝒜.jet κ c ε) := 𝒜.map_op ..
theorem map_polys : (𝒜.map φ).polys κ v = φ (𝒜.polys κ v) := by simp [polys, map_jet]
theorem map_multiples : (𝒜.map φ).multiples κ v m = φ (𝒜.multiples κ v m) := by simp [multiples, rem, map_polys, map_oper]
theorem map_kernel : (𝒜.map φ).kernel κ v c ε = φ (𝒜.kernel κ v c ε) := by simp [kernel, map_polys, map_jet]

end Acts

variable [World L] {W : AllFields τ L} {D V : L.Div}

instance [h : Fact (W.infty ⊓ V = 0)] : PolyClosed (W.Integral V) :=
  ⟨fun s k => AllFields.integral_of_isIntegral h.1 (.choose s k) (.of_forall fun _ => isIntegral_natCast _)⟩

theorem fact_infty_of_sum {S : Finset Nat.Primes} (z : 0 ≤ V) (l : V ≤ t • ∑ p ∈ S, W.splitting.div p) : Fact (W.infty ⊓ V = 0) := by
  refine ⟨le_antisymm (fun x => ?_) (le_inf W.infty_nonneg z)⟩
  change min (W.infty.1 x) (V.1 x) ≤ 0
  refine min_le_iff.2 (or_iff_not_imp_left.2 fun n => ?_)
  have e p : (W.splitting.div p).1 x = 0 := by
    have : min (W.infty.1 x) ((W.splitting.div p).1 x) = 0 := congrArg (·.1 x) (W.infty_inf_div p)
    grind
  simpa [e, -AllFields.splitting_div] using l x

theorem fact_infty {p} (z : 0 ≤ V) (l : V ≤ t • W.splitting.div p) : Fact (W.infty ⊓ V = 0) := fact_infty_of_sum (S := {p}) z (by rwa [sum_singleton])

theorem Powers.of_isIntegral [h : Fact (W.infty ⊓ V = 0)] (i : IsIntegral ℤ c) : Powers (W.Integral V) c :=
  fun _ s => AllFields.integral_of_isIntegral h.1 (.pow c s) (.of_forall fun _ => i.pow _)

theorem Powers.of_size (h : ∀ z, V.1 z ≠ 0 → (W.size c).1 z ≤ 0) : Powers (W.Integral V) c := fun _ s =>
  let ⟨_, r⟩ := s.exists_ratio
  (AllFields.SizeOn.pow c r).mono_on subset_rfl fun z m => mul_nonpos_of_nonneg_of_nonpos (ge_of_tendsto' r fun _ => by positivity) (h z m)

theorem Powers.of_abs {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) {𝔭} {y : K} (z : 0 ≤ V) (l : V ≤ t • (W.wide e).div (some 𝔭))
    (h : Spot.abs (some 𝔭) y ≤ 1) : Powers (W.Integral V) (e y) := fun n s => by
  simpa using AllFields.integral_of_abs (W := W) e (y := fun i => y ^ n i) (by simpa using .pow _ s) (S := {𝔭}) (d := fun _ => t) z (by simpa) (by
    simp only [mem_singleton, forall_eq]
    exact fun c p => .of_forall fun i => ((map_pow ..).trans_le (pow_le_one₀ (Spot.abs_nonneg (some 𝔭) y) h)).trans (Real.one_le_exp (by positivity)))

variable (W) in
def taylorSize (c : Qbar) : L.Div := (W.size c ⊔ 0) + Real.log 2 • W.infty

theorem taylorSize_nonneg : 0 ≤ taylorSize W c := add_nonneg le_sup_right fun z => mul_nonneg (by positivity) (W.infty_nonneg z)

theorem degree_taylorSize_le (c : ℚ) : ddeg (taylorSize W c) ≤ Real.log (max |c.num| c.den) + Real.log 2 := by simpa [taylorSize] using W.degree_size_rat_le c

theorem taylorSize_int (c : ℤ) : taylorSize W c ≤ (Real.log |c| + Real.log 2) • W.infty := by
  rw [add_smul]; exact add_le_add_left (sup_le (W.size_int_le c) fun z => mul_nonneg (by simpa using Real.log_intCast_nonneg c) (W.infty_nonneg z)) _

theorem Coeffs.X_add_C_pow {Z} (c : Qbar) (r : (Width.N τ).Ratio n t) (l : ∀ᶠ i in τ.𝒰, k i ≤ n i) :
    Coeffs (W.SizeOn Z (t • taylorSize W c)) fun i => (X + C c) ^ k i := fun j => by
  simp only [coeff_X_add_C_pow, taylorSize, smul_add, smul_smul]
  exact .mul (.pow_le c r (l.mono fun _ _ => by omega)) (.choose r l j)

theorem entries_operMatrix [SumClosed R] (h : ∀ j : τ → ℕ, (∀ᶠ i in τ.𝒰, j i < n i) → Coeffs R fun i => T i (X ^ j i)) : Entries R (operMatrix k n T) :=
  .of_nat (fun i u v => (T i (X ^ v)).coeff u) fun u v _ l => h v l u

namespace Frame
variable (F : Frame W Q)

theorem mor_mul (h : Coeffs (W.Size D) f) : (F.mul κ f).Mor 0 fun _ => D :=
  F.mor _ _ (entries_operMatrix fun j _ => (h.X_pow_mul j).congr (.of_forall fun _ => mul_comm ..))

theorem neutral_cut : Neutral.HasMap (F.cut κ v) :=
  F.neutral_op _ _ (entries_operMatrix fun j _ => by simpa using ((IsPoly.one (R := W.Size 0)).2.X_pow_mul j).cut (Q.len v))

theorem neutral_polys : Neutral (F.polys κ v) := F.neutral_cut.image Neutral.top

variable [Q.Linear]

theorem on_oper (h : IsOper Adm T) : (On F.sites).HasMap (F.oper κ κ' T) := F.on_op _ _ h.block
theorem on_jet : (On F.sites).HasMap (F.jet κ c ε) := F.on_oper (.jet (.adm c) _)
theorem on_polys : On F.sites (F.polys κ v) := F.on_jet.image (Class.top _)
theorem on_kernel : On F.sites (F.kernel κ v c ε) := Class.inf _ F.on_polys (F.on_jet.preimage (Class.bot _))
theorem bdl_hasMap_oper (h : IsOper Adm T) : Bdl.HasMap (F.oper κ κ' T) := F.bdl_hasMap_op _ _ h.block
theorem bdl_hasMap_jet : Bdl.HasMap (F.jet κ c ε) := F.bdl_hasMap_oper (.jet (.adm c) _)
theorem bdl_frame_kernel : Bdl (F.kernel κ v c ε) := Bdl.inf F.neutral_polys.1 (F.bdl_hasMap_jet.preimage Bdl.bot)

theorem rk_polys_inf {Y : L.Sub Unit} (o : On F.sitesᶜ Y) (z : 0 ≤ v) (l : v ≤ Nat.card κ) : rk (F.polys κ v ⊓ Y.pow κ) = v * rk Y := by
  rw [rk_inf_pow ⟨_, F.on_polys, o⟩, F.rk_polys z l]

theorem mor_oper (h : IsOper Adm T) (b : ∀ j : τ → ℕ, (∀ᶠ i in τ.𝒰, j i ≤ Q.len v i) → Coeffs (W.Size D) fun i => T i (X ^ j i)) :
    ((F.oper κ κ' T).comp (F.cut κ v)).Mor 0 fun _ => D := by
  rw [F.cut_eq]
  refine (F.mor _ _ (entries_operMatrix fun j _ => ?_)).congr fun x => (F.oper_rem_X_pow h _ x).symm
  obtain l | l := τ.𝒰.em fun i => j i < Q.len v i
  · exact (b j (l.mono fun _ => le_of_lt)).congr (l.mono fun i l => by rw [cut_eq_self (by simpa)])
  · exact Coeffs.zero.congr (l.mono fun i l => by rw [(modByMonic_eq_zero_iff_dvd (monic_X_pow _)).2 (pow_dvd_pow _ (not_lt.1 l)), (h.1 i).map_zero])

theorem mor_jet (c ε) (z : 0 ≤ v) : ((F.jet κ c ε).comp (F.cut κ v)).Mor 0 fun _ => (v * Q.scale) • taylorSize W c :=
  F.mor_oper (.jet (.adm c) _) fun _ l => by simpa only [taylor_X_pow] using (Coeffs.X_add_C_pow (W := W) c (Q.ratio_N (Q.ratio_len z)) l).cut (Q.len ε)

theorem ht_inf_preimage_jet {A B : L.Sub κ} (a : Bdl A) (b : Bdl B) (l : A ≤ F.polys κ v) (z : 0 ≤ v) (z' : 0 ≤ ε) :
    ht (A ⊓ (F.jet κ c ε).preimage B) ≤ ht A + ht B + ε * (v * Q.scale * ddeg (taylorSize W c)) := by
  have m := F.mor_jet (κ := κ) c ε z
  generalize k : (F.jet κ c ε).comp (F.cut κ v) = f at m
  have k x (h : x ∈ A) : f x = F.jet κ c ε x := by rw [← k, Lin.Map.comp_apply, F.mem_polys.1 (l h)]
  have e : A ⊓ f.preimage B = A ⊓ (F.jet κ c ε).preimage B := by ext x; simp +contextual [k]
  have d (D : L.Div) (X : L.Sub κ) : deg (fun _ => D) X = rk X * ddeg D - ht X := by simpa [deg, Degrees.vol_zero] using! Degrees.vol_add (fun _ => 0) D X
  have r : rk (f.image A) ≤ ε := (rk_mono (Lin.Map.image_le_iff.2 fun x h => by rw [Lin.Map.mem_preimage, k x h]; exact F.jet_mem_polys (.adm c) ε x)).trans
    ((F.rk_polys_eq_min (κ := κ) z').trans_le (min_le_left ..))
  have p := mul_nonneg (mul_nonneg z Q.scale_nonneg) (divisor_degree_nonneg (taylorSize_nonneg (W := W) (c := c)))
  have h := m.fibre a b
  simp only [Pi.zero_def, d, e, map_zero, map_smul, smul_eq_mul] at h
  replace r : rk (f.image A ⊔ B) ≤ ε + rk B := by linarith only [r, rk_sup_add_inf (f.image A) B, rk_nonneg (f.image A ⊓ B)]
  linarith only [h, ht_nonneg (Bdl.sup (m.bundle_image a) b), mul_le_mul_of_nonneg_right r p]

theorem ht_kernel_le (z : 0 ≤ v) (z' : 0 ≤ ε) : ht (F.kernel κ v c ε) ≤ ε * (v * Q.scale * ddeg (taylorSize W c)) :=
  (F.ht_inf_preimage_jet F.neutral_polys.1 Bdl.bot le_rfl z z').trans (by simp [F.neutral_polys.2])

variable [Reductions L]

omit [Q.Linear] in
theorem kills {d} (p : PosDiv V) (h : W.Vanishes V d) : (F.mod V).Kills d :=
  ⟨h.mono (neg_nonpos.2 p.1), (F.mod V).op_block.symm.trans (F.mod_eq_zero _ _ p (.scalar h))⟩

theorem kills_prime (p : Nat.Primes) (o : PosDiv V) (z : 0 ≤ θ) (l : V ≤ (θ * Q.scale * Real.log p) • W.splitting.div p) (h : Powers (W.Integral V) a) :
    (F.mod V).Kills fun i => ((p : ℕ) * a) ^ Q.len θ i :=
  F.kills o (by simpa only [mul_pow] using (AllFields.vanishes_prime_pow p (Q.ratio_N (Q.ratio_len z)) o.1 l).mul_right (h (Q.short_len θ)))

variable [Fact (W.infty ⊓ V = 0)]

theorem reduces_oper (h : IsOper (W.Integral V) T) : Reduction.Reduces (red V) (F.oper κ κ' T) ((F.mod V).oper κ κ' T) := F.reduces _ _ h.block

theorem red_oper (h : IsOper (W.Integral V) T) : red V (F.oper κ κ' T).graph = ((F.mod V).oper κ κ' T).graph := F.red_graph _ _ h.block

theorem redOn_oper (h : IsOper (W.Integral V) T) : (RedOn V F.sites).HasMap ((F.mod V).oper κ κ' T) := F.redOn_op _ _ h.block

theorem reduces_jet (p : Powers (W.Integral V) c) : Reduction.Reduces (red V) (F.jet κ c ε) ((F.mod V).jet κ c ε) := F.reduces_oper (.jet p _)

@[simp] theorem red_polys (z : 0 ≤ v) : red V (F.polys κ v) = (F.mod V).polys κ v := by
  refine (eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 ((F.reduces_jet .zero).mapsTo (X := ⊤)
    (fun x m => Lin.Map.mem_image.2 ⟨x, m, rfl⟩) x (by simp))) ?_).symm
  exact ((red V).rk_eq _).trans_le ((F.rk_polys_eq_min z).trans ((F.mod V).rk_polys_eq_min z).symm).le

theorem red_multiples (q : IsMonic (W.Integral V) Q m t) (l : t ≤ v) (l' : v ≤ Nat.card κ) : red V (F.multiples κ v m) = (F.mod V).multiples κ v m := by
  refine eq_of_le_of_rk_le (le_inf (((red V).mono inf_le_left).trans (F.red_polys (q.nonneg.trans l)).le) fun x h => ?_) ?_
  · simpa using! (F.reduces_oper q.rem).mapsTo (X := F.multiples κ v m) (fun x h => Lin.Map.mem_preimage.1 h.2) x h
  · rw [(red V).rk_eq, (F.mod V).rk_multiples q l l', F.rk_multiples (q.mono fun _ h => h.adm) l l']

theorem red_kernel (p : Powers (W.Integral V) c) (z : 0 ≤ ε) (l : ε ≤ v) (l' : v ≤ Nat.card κ) : red V (F.kernel κ v c ε) = (F.mod V).kernel κ v c ε := by
  rw [F.kernel_eq (.adm c) z, (F.mod V).kernel_eq p z, F.red_multiples (.root p z) l l']

theorem rk_mod_polys_inf {Y : (Red V).Sub Unit} (o : RedOn V F.sitesᶜ Y) (z : 0 ≤ v) (l : v ≤ Nat.card κ) : rk ((F.mod V).polys κ v ⊓ Y.pow κ) = v * rk Y := by
  have h := rk_tens_red o ((compl_compl F.sites).symm ▸ F.on_polys (κ := κ) (v := v))
  rw [F.rk_polys z l, F.red_polys z, mul_comm, ← rk_reindex (.punitProd κ)] at h
  convert h using 2; ext; simp [and_comm]

theorem distAt_kernel_le (o : PosDiv V) (p : Powers (W.Integral V) c) (p' : Powers (W.Integral V) c') (z : 0 ≤ ε) (z' : 0 ≤ θ) (l : ε ≤ v) (l' : v ≤ Nat.card κ)
    (k : (F.mod V).Kills fun i => (c' - c) ^ Q.len θ i) : distAt V (F.kernel κ v c ε) (F.kernel κ v c' ε) ≤ 2 * θ := by
  rw [distAt_eq o, F.red_kernel p z l l', F.red_kernel p' z l l']; exact Acts.dist_kernel_le _ p p' z z' l l' k

end Frame
end RankTwoForms.Planes
