import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Signs.TwistedSectionDimensions
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Flatness
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Odometer.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.TwistedLatticeDimensions

noncomputable section
namespace SteinbergRankThree.Bundles.Twist
open GaussianFoundations Maass RankTwoForms Half Lam Isogeny.Leading fwdDiff
open Isogeny (Tate LatticeDegree TwistData₂)
open scoped NNReal

variable [Datum] [Tate] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (τ : Twist K)
  {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureTheory.MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H] {L : Label K P Γ H}

private abbrev coordinate (k : Fin 2) : Character (Pt Empty (Fin 2)) (ProductGroup Empty (Fin 2)) := .y k

private def smooth (v : Fin 2 → ℕ) : LatticeDegree σ (Pt Empty (Fin 2)) (ProductGroup Empty (Fin 2)) (Tr Empty (Fin 2)) := ∑ k, v k • theta (coordinate k)

private theorem close (v : Fin 2 → ℕ) : ∃ δ, Close δ (smooth (σ := σ) v).weight fun i g z => ∏ k, ((coordinate k).line _).weight 1 i g z ^ v k := by
  have (k) (n : ℕ) : ∃ δ, Close δ ((coordinate k).weight (σ := σ) 1 ^ n) (((coordinate k).line (Tr Empty (Fin 2))).weight 1 ^ n) := by
    induction n with
    | zero => exact ⟨1, Akin.refl 1 1 one_pos⟩
    | succ _ h => exact ⟨_, h.choose_spec.mul ((coordinate k).close one_pos)⟩
  simp only [smooth, LatticeDegree.weight_sum, LatticeDegree.weight_nsmul, Fin.prod_univ_two]; exact ⟨_, (this 0 _).choose_spec.mul (this 1 _).choose_spec⟩

omit [Tate] in
private theorem latticeDim_close (F : Submodule (UnitBallSubring₆ K) L.Fun → Submodule (UnitBallSubring₆ K) L.Fun) (m : Monotone F) (d : ∀ t A, deep t (F A) = F (deep t A)) {j δ ρ θ}
    (h : Close δ ρ θ) : latticeDim (F (L.lat j ρ)) = latticeDim (F (L.lat j θ)) := by
  have {ρ θ} (h : Close δ ρ θ) : latticeDim (F (L.lat j ρ)) ≤ latticeDim (F (L.lat j θ)) := by
    rw [← latticeDim_map_add (mulPower K _ δ), LinearMap.ker_eq_bot.2 (mulPower_injective δ), inf_bot_eq, latticeDim_bot, add_zero]
    refine latticeDim_mono ((d ..).trans_le (m fun _ k => ?_))
    obtain ⟨_, l, _, n, rfl⟩ := mem_deep.1 k
    simpa [← mul_assoc, ← bulk_add] using L.smul_mem_lat (L.lat_close h n) l
  exact (this h).antisymm (this h.symm)

private theorem exists_plain : ∃ C > (0 : ℝ), ∀ v,
    (latticeDim ((Label.pi _ (τ.apart_square 1)).lat ((polar _ _).cocycle 1 * (smooth v).cocycle) ((polar _ _).weight 1 * (smooth v).weight))).toReal =
      C * ((v 0 + 1) * (v 1 + 1)) := by
  choose c p e using fun k => Torus.exists_rdim_sections_eq_mul ((τ.torus k).copy 1)
  refine ⟨_, mul_pos (p 0) (p 1), fun v => ?_⟩
  have j : (polar _ _).cocycle 1 * (smooth (σ := σ) v).cocycle = .pi fun c => (polarOf c).cocycle 1 ^ (Sum.elim Empty.elim v c + 1) := Cocycle.ext <| funext₃ fun _ _ _ => by
    simp only [pow_succ', Cocycle.pi_mul, ← Polarisation.cocycle_pi, Cocycle.mul_apply, smooth, LatticeDegree.cocycle_sum, LatticeDegree.cocycle_nsmul, Cocycle.pi_toFun,
      Cocycle.prod_apply, Cocycle.pow_apply, Fintype.prod_sum_type, Fintype.prod_empty, one_mul]; rfl
  have r k := e k ((v k + 1 : ℕ) * 1) (by positivity)
  simp only [Label.sections_congr (Torus.polarisation.cocycle_nat_mul _ _)] at r
  refine (congrArg _ (latticeDim_close id monotone_id (fun _ _ => rfl) ((Akin.refl _ 1 one_pos).mul (close v).choose_spec))).trans (?_ : realModuleDim₂ _ = _)
  rw [id, Label.span_lat, Label.T_eq_sections, j, Apart.realModuleDim_sections_pi, Fintype.prod_sum_type, Fintype.prod_empty, one_mul, Fin.prod_univ_two]
  · exact (congrArg₂ (· * ·) (r 0) (r 1)).trans (by push_cast; ring)
  · exact ((polar _ _).isMetric 1).mul (.prod fun k _ => (Line.isMetric _ 1).pow (v k))
  · simp only [smooth, LatticeDegree.cocycle_sum, LatticeDegree.cocycle_nsmul]
    exact ((polar _ _).keeps_weight 1).mul (.prod fun k _ => (((coordinate k).line _).keeps_weight 1).pow _)

private theorem hilbert_eq (r : τ.Regular) (n c) : τ.hilbert n c =
    (latticeDim ((τ.square 1).lat ((polar _ _).cocycle 1 * (smooth fun _ => n).cocycle) ((polar _ _).weight 1 * (smooth fun _ => n).weight) (.single () c))).toReal := by
  have : Nonsingular K (Label.pi _ (τ.apart_square 1)).Fun := .of_forms (Jets.jetAt _) fun _ h => Jets.Fun.ext h
  have l c : IsLat ((τ.square 1).lat ((polar _ _).cocycle 1 ^ (n + 1)) ((polar _ _).weight 1 ^ (n + 1)) c) := by
    induction c using degree_induction with
    | zero =>
      simp only [Setup.lat, Setup.twist_zero, Setup.solutions, ← LinearMap.ker_pi]
      exact (Label.isLat_lat _ ((((polar _ _).isGood one_pos).isNefApproximable_of_isGood.pow _).mul (Setup.isFair_cocycle_weight _ _))).inf_ker _
    | succ a c h =>
      rw [Setup.lat, Setup.twist_succ _ (r _).commute, ← Finset.sup_univ_eq_iSup, Finset.univ_fin2, Finset.sup_insert, Finset.sup_singleton]
      exact (h.map _).sup (h.map _)
  have j : (smooth (σ := σ) fun _ => n).cocycle = (polar _ _).cocycle 1 ^ n := by
    simp only [smooth, LatticeDegree.cocycle_sum, LatticeDegree.cocycle_nsmul, Finset.prod_pow, Polarisation.cocycle_pi, Cocycle.pi_eq_prod, Fintype.prod_sum_type,
      Fintype.prod_empty, one_mul]; rfl
  obtain ⟨δ, k⟩ := close (σ := σ) fun _ => n
  rw [show (fun i g z => ∏ k, ((coordinate k).line _).weight 1 i g z ^ n) = (polar Empty (Fin 2)).weight (σ := σ) (H := Tr Empty (Fin 2)) 1 ^ n from funext₃ fun _ _ _ => ?_] at k
  · rw [hilbert, squareLat, (l _).rlen_deep_eq_mul_rdim zero_le_one, one_mul, j, pow_succ', pow_succ']
    exact congrArg ENNReal.toReal (latticeDim_close ((τ.square 1).twist · _) (fun _ _ => Setup.twist_mono _) (fun _ _ => Setup.map_twist _ _ _ (U := fun _ => True) (by simp)
      (fun _ _ => (map_eq_zero_iff _ (mulPower_injective _)).1) (by simp [mulPower]) (by simp [mulPower])) (((Akin.refl _ 1 one_pos).mul k.symm).mul (Akin.refl _ 1 one_pos)))
  · simp only [Pi.pow_apply, Polarisation.weight, polar_ω, Fintype.prod_empty, one_mul, ← Finset.prod_pow]; rfl

private theorem slope {M : Type} [AddCommMonoid M] {d : M × (Unit →₀ ℕ) → ℝ} {x y} (A : ∀ c, IsAffine (fun a => d (a, c)) x) (B : ∀ c, IsAffine (fun a => d (a, c)) y)
    (p : IsAffine d (0, .single () 1)) (s : ∀ a, d (a + 2 • (x + y) + 2 • (x + y), .single () 1) - d (a, .single () 1) =
      2 * (d (a + 2 • (x + y) + 2 • (x + y), 0) - d (a + 2 • (x + y), 0))) : ∃ b, ∀ n c : ℕ,
    d (n • (x + y), .single () c) = d (n • (x + y), .single () 0) + c * (mixed [4 • x, 4 • y] (fun a => d (a, 0)) / 8 * n + b) := by
  obtain ⟨s₁, s₂⟩ := (A 0).segre (B 0) (A (.single () 1)) (B _) s 0
  have f {d : M → ℝ} {x} (h : IsAffine d x) : Δ_[4 • x] d = (4 : ℝ) • Δ_[x] d := funext fun a => sub_eq_of_eq_add' (h.line a 4)
  refine ⟨d (0, .single () 1) - d (0, 0), fun n c => ?_⟩
  have l := p.line (n • (x + y), 0) c
  have k c := (A c).plane (B c) 0 n
  simp only [zero_add] at k
  simp only [fwdDiff, Prod.smul_mk, Prod.mk_add_mk, nsmul_zero, add_zero, zero_add, Finsupp.smul_single, smul_eq_mul, mul_one] at l
  rw [l, Finsupp.single_zero, mixed, f (A 0), mixed_smul, mixed, f ((B 0).diff x), mixed, diff_comm, k, k, s₁, s₂, Pi.smul_apply, smul_eq_mul]; ring

private theorem degree {M : Type} [AddCommMonoid M] {D : TwistData₂ K (Unit × Fin 2) Unit} {y} {T : M → Submodule (UnitBallSubring₆ K) L.Fun} (θ : Fin 2 → M) (F : D.Fits L y T (θ ·.2)) {C : ℝ}
    (r : ∀ v : Fin 2 → ℕ, (latticeDim (T (∑ k, v k • θ k))).toReal = C * ((v 0 + 1) * (v 1 + 1))) : ∃ b, ∀ n c : ℕ,
    count D y T (θ ·.2) (∑ k, n • θ k, .single () c) = count D y T (θ ·.2) (∑ k, n • θ k, .single () 0) + c * (C / 2 * n + b) := by
  have u : θ (D.pencil ()).a.2 + θ (D.pencil ()).b.2 = θ 0 + θ 1 := by
    have : (D.pencil ()).a.2 ≠ (D.pencil ()).b.2 := fun e => (D.pencil ()).ne (Prod.ext rfl e)
    rw [← Finset.sum_pair this, Finset.eq_univ_of_card _ (Finset.card_pair this), Fin.sum_univ_two]
  have A k c := affine_net (F.twist_net (F.net ((), k)) (fun i => by
    convert TwistData₂.commutes_fine y F.avoid (y ((), k)) fun w => (Tate.point w).x i; fin_cases i <;> rfl) c) (twisted_ne_top F · c)
  obtain ⟨b, e⟩ := slope (d := count D y T (θ ·.2)) (x := θ 0) (y := θ 1) (A 0) (A 1) (affine_pencil F ())
    (by simpa only [zero_add] using count_segre F (i := ()) (c := 0) rfl (congrArg (2 • ·) u))
  rw [show mixed [4 • θ 0, 4 • θ 1] _ = _ from (count_halves F (l := [((), 0), ((), 1)]) (by decide) (by decide)).symm] at e
  have m : D.margin (θ ·.2) = ∑ k, 6 • θ k := by simp only [TwistData₂.margin, Fintype.sum_prod_type, Fintype.sum_unique, u, Fin.sum_univ_two]; module
  have s k : 2 • θ k = ∑ i, (if i = k then 2 else 0) • θ i := by simp
  simp only [List.map, mixed, fwdDiff, m, s, zero_add, ← Finset.sum_add_distrib, ← add_nsmul, r] at e
  exact ⟨b, fun n c => by rw [← Finset.smul_sum, Fin.sum_univ_two, e]; congr 4; norm_num; ring⟩

private theorem degree_setup {D : TwistData₂ K (Fin 2) Unit} (X : D.toTwist.Setup L Unit) {p j ρ} (g : IsGood p j ρ) (s : (Fin 2 → ℕ) → LatticeDegree σ P Γ H)
    (h : ∀ v, s v = ∑ k, v k • theta (X.y () k)) {C : ℝ} (r : ∀ v, (latticeDim (L.lat (j * (s v).cocycle) (ρ * (s v).weight))).toReal = C * ((v 0 + 1) * (v 1 + 1)))
    {d : ℕ → ℕ → ℝ} (e : ∀ n c, d n c = (latticeDim (X.lat (j * (s fun _ => n).cocycle) (ρ * (s fun _ => n).weight) (.single () c))).toReal) :
    ∃ b, ∀ n c, d n c = d n 0 + c * (C / 2 * n + b) := by
  simp only [e, h, TwistData₂.setup_lat] at r ⊢
  have F := TwistData₂.fits (fun b : Unit × Fin 2 => X.y () b.2) (TwistData₂.setup_avoid X) g
  have := degree (M := LatticeDegree σ P Γ H) (fun k => theta (X.y () k)) F r
  exact this

theorem _root_.SteinbergRankThree.Isogeny.TwistData₂.hasDegree (D : TwistData₂ K (Fin 2) Unit) : D.toTwist.HasDegree := let ⟨_, p, r⟩ := exists_plain D.toTwist
  ⟨_, half_pos p, degree_setup (D.toTwist.square 1) ((polar _ _).isGood one_pos) smooth (fun _ => rfl) r (hilbert_eq _ D.regular)⟩

end SteinbergRankThree.Bundles.Twist
