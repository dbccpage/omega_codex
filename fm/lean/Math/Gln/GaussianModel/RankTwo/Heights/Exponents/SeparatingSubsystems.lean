import Gln.GaussianModel.RankTwo.Heights.Exponents.NeutralLattices
import Gln.GaussianModel.RankTwo.Heights.Exponents.PlaneLatticeDependence
import Gln.GaussianModel.RankTwo.Heights.Sizes.Defs
import Gln.GaussianModel.RankTwo.Points.Separation.Main
import Gln.GaussianModel.RankTwo.Points.Skew.GenericFibres

noncomputable section
namespace RankTwoForms.Heights.Exponents
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Points Stable Planes

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {V : Set Lattices.Lat} {θ ε : ℝ}

theorem abs_excMod_sub_le {K : Lin} [Tensor K] [ValuedField K] (p : 0 < θ) (X A Y B : K.Sub Unit) : |excMod θ X A - excMod θ Y B| ≤ dist X Y + dist A B := by
  rw [abs_sub_le_iff, dist_eq_excess_add_excess, dist_eq_excess_add_excess]
  constructor <;> linarith [excMod_le_add X A Y B p, excMod_le_add Y B X A p, exc_nonneg X Y, exc_nonneg Y X, exc_nonneg A B, exc_nonneg B A]

@[local fun_prop] theorem bdd_excMod {K : Lin} [Tensor K] [ValuedField K] {P : Type} (X) (A : P → K.Sub Unit) : Bdd fun z => excMod θ X (A z) :=
  (Bdd.of_mem fun _ => ⟨len_nonneg .., len_mono_right (lat X) (le_sup_right (b := ball θ))⟩).div_const θ

theorem seeded_of_separates {k} (m : Fin k → Member) (J) (p : 0 < θ)
    (sep : (𝓛.Q.w fun z => |2 ^ k * excMod θ (𝓛.emb 0 (j J)) (prodKer S m (𝓛.Q.value z)) - V.indicator 1 (𝓛.Q.plane z)|) < ε)
    (scale : ∀ (m : Fin k → Member) J, ∀ t > (0 : ℝ), ∀ᶠ z in 𝓛.Q.w.ae, excMod (t * θ) (𝓛.emb 0 (j ((Symmetry.act S (.of t t)).const J)))
      (prodKer S (m · * .of t t) (𝓛.Q.value z)) = excMod θ (𝓛.emb 0 (j J)) (prodKer S m (𝓛.Q.value z))) (u) : ∃ G ∈ 𝓝 u, 𝓛.Seeded V ε G := by
  have bdd : Bdd (V.indicator 1) := (Bdd.const 1).indicator V
  let err X (A : 𝓛.Q.P → 𝓛.K.Sub Unit) θ := 𝓛.Q.w fun z => |2 ^ k * excMod θ X (A z) - V.indicator 1 (𝓛.Q.plane z)|
  have lip {θ} (p : 0 < θ) (X A Y B) : err X A θ ≤ 2 ^ k * (dist X Y + 𝓛.Q.w fun z => dist (A z) (B z)) + err Y B θ :=
    (𝓛.Q.w.mono (g := fun z => 2 ^ k * (dist X Y + dist (A z) (B z)) + |2 ^ k * excMod θ Y (B z) - V.indicator 1 (𝓛.Q.plane z)|) fun z =>
      (abs_sub_le ..).trans (add_le_add_left (by grw [← mul_sub, abs_mul, abs_excMod_sub_le p]; simp) _)).trans (by simp [err])
  have act (a) {X : Ω.Sub Unit} (c : S.const X) : (Symmetry.act S a).const (S.const.toLin X) = S.const.toLin (S.act a X) :=
    S.const.incl.eq_iff.1 (by simp [c, S.const_act a c])
  obtain ⟨X, C, near, const, cost⟩ := 𝓛.dense (S.act (ratio u)⁻¹ (S.const.incl J)) _ (div_pos (half_pos (sub_pos.2 sep)) (pow_pos two_pos k))
  have c := S.const_act (ratio u)⁻¹ (S.const.incl_mem J)
  replace const := const c
  have values (m : Fin k → Member) (v) : 𝓛.Values v (prodKer S m fun m => fn S j (S.member m)) fun z => prodKer S (m · * ratio v) (𝓛.Q.value z) :=
    Huge.Values.finsetSup (fun _ => (Huge.Values.member _).perm _) _
  refine ⟨{v | err (𝓛.emb v (j (S.const.toLin X))) (fun z => prodKer S (m · * (ratio u)⁻¹ * ratio v) (𝓛.Q.value z)) θ < ε}, ?_,
    Finset.univ.val.map (m · * (ratio u)⁻¹ * .of θ⁻¹ θ⁻¹), C / θ, fun t pos => ?_⟩
  · have t := 𝓛.tendsto_dist (map_prodKer S (fn S j) .. ▸ fn_mem S j _) (values (m · * (ratio u)⁻¹)) u
    simp only [inv_mul_cancel_right] at t
    refine (Tendsto.eventually_lt_const ?_ ((((((𝓛.continuous_emb _).tendsto u).dist tendsto_const_nhds).add t).const_mul _).add_const _)).mono
      fun v => (lip p _ _ (𝓛.emb 0 (j J)) _).trans_lt
    have e : 𝓛.emb 0 (j J) = 𝓛.emb u (j (S.const.toLin (S.act (ratio u)⁻¹ (S.const.incl J)))) := by rw [𝓛.emb_act u c]; simp
    nth_rw 1 [e]
    rw [Emb.dist_eq, Emb.dist_eq, S.const.toLin.dist_eq const c, add_zero]
    grw [near, mul_div_cancel₀ _ (by positivity)]; linarith
  have q := div_pos pos p
  have comm (a : Member) (v) : a * .of (t / θ) (t / θ) * ratio v = a * ratio v * .of (t / θ) (t / θ) := by
    ext : 1 <;> simp [ratio, funext_iff, mul_right_comm]
  rw [Multiset.card_map, Finset.card_val, Finset.card_fin]
  refine ⟨prodKer S (m · * (ratio u)⁻¹ * .of (t / θ) (t / θ)) fun m => fn S j (S.member m), j (S.const.toLin (S.act (.of (t / θ) (t / θ)) X)), ?_,
    fun i => ?_, fun v good B b => (lip pos _ B (𝓛.emb v (j (S.const.toLin (S.act (.of (t / θ) (t / θ)) X))))
      fun z => prodKer S (m · * (ratio u)⁻¹ * .of (t / θ) (t / θ) * ratio v) (𝓛.Q.value z)).trans (le_trans (le_of_eq ?_) good.out.le)⟩
  · have : Member.of θ⁻¹ θ⁻¹ * .of t t = .of (t / θ) (t / θ) := by
      ext : 1 <;> simp [funext_iff, ← Leg.real_mul, p, pos, inv_mul_eq_div]
    rw [sys_prodKer S _ (x := fun m => fn S j (S.member m)) fun m => (fn S j).toPoint.on (S.on_member m)]
    simp only [Heights.prod, Multiset.map_map, Function.comp_def, mul_assoc, this]; rfl
  · have := cost i (.of (t / θ) (t / θ)) rfl
    rw [SitedFieldEmbedding.comp_apply, S.toFun_const (S.const_act _ const), map_const] at this
    exact this.mono (by fin_cases i <;> simp [Member.sizeIn, Member.skew, q, mul_comm_div])
  rw [mean_dist b (values _ v)]
  simp only [dist_self, add_zero, mul_zero, zero_add, comm, err]
  refine 𝓛.Q.w.congr_ae ((scale (m · * (ratio u)⁻¹ * ratio v) (S.const.toLin (S.act (ratio v) X)) _ q).mono fun z h => ?_) ?_ ?_
  any_goals fun_prop
  rw [div_mul_cancel₀ _ p.ne', act _ (S.const_act _ const)] at h
  have := comm 1 v; simp only [one_mul] at this
  simp only [𝓛.emb_act v const, 𝓛.emb_act v (S.const_act _ const), ← h, ← S.act.mul_apply, this]

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  {Y : Coordinate W} {R : S.Realises Y} {𝒢 : Ground Q R j} {F : Far W} (𝒜 : 𝒢.AtPrime F) {γ} (g : (F.sample R ((𝒜.emb 0).comp j)).IsGeneric γ)

theorem even_huge [Grid.HasModels F] (h : F.FiniteDegrees R ((𝒜.emb 0).comp j)) : (𝒜.huge g).Even := fun u A B b Γ θ p ε e => by
  obtain ⟨x, -, near⟩ := b.points ε e
  obtain ⟨φ, m, d, zero⟩ := (even_formula h (x.g · |>.1) (fun a => (x.g a).2 * ratio u) ((Fun.const F.K).invOn x.K)
    (show lat (K := F.K) Γ ≲ ball θ by within)).isPlanar.const_mul θ⁻¹
  simp only [inv_mul_eq_div, sup_comm (ball θ), ← excMod.eq_1] at zero
  have b := (((bdd_excMod (θ := θ) (K := F.K) Γ fun z => ((Fun.const F.K).invOn x.K).relImage
    (blockOf (F.value Y.toRules z) (x.g · |>.1) fun a => (x.g a).2 * ratio u)).sub (d.comp F.plane)).abs)
  refine ⟨φ, m, d, (F.w.mono_ae (near.mono fun z l => (abs_sub_le ..).trans (add_le_add_left ((abs_excMod_sub_le p ..).trans ?_) _))
    ((bdd_excMod ..).sub (d.comp _)).abs ((Bdd.const ε).add b)).trans (by simp [zero])⟩
  exact (add_le_add (dist_self _).le l.le).trans (zero_add _).le

variable {f : SitedFieldEmbedding S.const.lin F.K}

theorem ae_scale (symm : ∀ e : PointExpr S.const.lin (Unit ⊕ Unit) 1, F.Symmetric Y.toRules f e) (p : 0 < θ) {k} (m : Fin k → Member) (J t) (q : 0 < t) :
    ∀ᶠ z in F.w.ae, excMod (t * θ) (f ((Symmetry.act S (.of t t)).const J)) (prodKer S (m · * .of t t) (F.value Y.toRules z)) =
      excMod θ (f J) (prodKer S m (F.value Y.toRules z)) := by
  have h := (symm ((PointExpr.const J).prod ⟨Fin k, fun i => (place S i, 0, m i), relOfMat (sumMat _), trivial⟩)).scale
  rw [← show (F.w.pow 1).map (· 0) = F.w from Weight.ext fun f => F.w.pow_eval f (0 : Fin 1), Weight.ae_map, eventually_map]
  refine h.mono fun z h => SameReducedTests.excMod_eq ?_ p
  have h := h t q
  simp only [PointExpr.value_prod, PointExpr.value_const] at h
  simpa [PointExpr.value_eq, prodKer_eq, blockOf] using h

theorem hasSeeds [Grid.HasModels F] (eq : 𝓛.toHuge = 𝒜.huge g) (degrees : F.FiniteDegrees R ((𝒜.emb 0).comp j))
    (sep : F.SeparatesDeep Y.toRules ((𝒜.emb 0).comp j))
    (symm : ∀ e : PointExpr S.const.lin (Unit ⊕ Unit) 1, F.Symmetric Y.toRules ((𝒜.emb 0).comp j) e) : 𝓛.HasSeeds := by
  refine ⟨eq ▸ even_huge 𝒜 g degrees, fun {V ε} meas e => ?_⟩
  obtain ⟨k, m, J, θ, p, h⟩ := sep meas e
  obtain ⟨𝒮, ℋ⟩ := 𝓛; obtain rfl : ℋ = _ := eq
  exact seeded_of_separates m J p h (ae_scale symm p)

end RankTwoForms.Heights.Exponents
