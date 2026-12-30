import Gln.GaussianModel.RankTwo.Multipliers.Balls.Gauss.PointwiseVariation
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.VanishingAtCentre

namespace RankTwoForms.Origin₃
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass

variable {K L : Ground} {M : Lin} [Tensor M]

theorem exists_sys_top (O : Origin₃ K) (s) : ∃ A, K.S.V.field A ∧ rk A < 1 ∧ sys ⊤ A = O.prod s := by
  obtain ⟨N, A, e⟩ := (O.prod s).exists_rep
  obtain rfl : N = ⊤ := eq_of_le_of_rk_le le_top (by simpa [size_prod] using (congrArg Sys.size e).ge)
  obtain ⟨-, a, p⟩ := Sys.over_sys.1 (e ▸ (O.fixed_prod s).isOver)
  exact ⟨A, a, by simpa [exc] using p, e⟩

theorem exists_layers (O : Origin₃ K) (z : Centre K L) (ψ : Spot L.S.V.const L.S.V.field M) {B : Ball} {n : ℕ} (p : 1 ≤ B.radius * n) (h : ψ.share (O.ham z B n) ≤ B.radius) :
    ∃ Λ : ψ.Layers, Λ.length ≤ 3 * B.radius * n ∧ ∀ m ∈ B.members, (z.layered Λ).motion (O.member m) ≤ 3 * B.radius := by
  have pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; norm_num at p)
  have ceil := Nat.ceil_lt_add_one (zero_le_one.trans p)
  obtain ⟨A, a, r, e⟩ := O.exists_sys_top B.members
  obtain ⟨Λ, len, small⟩ := z.exists_layers ψ a r pos ⌈B.radius * n⌉₊
  refine ⟨Λ, by simp [len]; linarith, fun m mem => ?_⟩
  rw [e] at small
  replace small := small.trans (add_le_add ((div_le_iff₀ (a := 2 * B.radius) (by positivity)).2 (by linarith)) h)
  obtain ⟨s, q⟩ := Multiset.exists_cons_of_mem mem
  have single : O.prod {m} = sys ⊤ (O.member m) := O.prod_singleton m
  generalize O.member m = Y at single ⊢
  have y := (Sys.over_sys.1 (single ▸ (O.fixed_prod _).isOver)).2.1
  obtain ⟨A', a', r', e'⟩ := O.exists_sys_top s
  obtain ⟨g, U, u, u'⟩ := exists_indep Y A'
  rw [q, ← Multiset.singleton_add, prod_add, single, ← e', ← sys_perm g ⊤ A', sys_mul (by simp) u (by simp) u'] at e
  obtain ⟨f, -, e⟩ := sys_eq_iff.1 e
  have i := On.indep_compl u u'
  have := (z.layered Λ).motion_factor y (K.S.V.field.perm_mem g a') i
  have rank := i.rk_sup
  simp only [← e, Layered.motion_perm _ a, Emb.rk_eq] at this rank
  rw [div_le_iff₀ (sub_pos.2 r), rank] at small
  refine le_of_mul_le_mul_right ?_ (sub_pos.2 r')
  linarith [mul_nonneg (mul_pos B.pos (sub_pos.2 r')).le (rk_nonneg Y)]

theorem eventually_share_gauss (O : Origin₃ K) {Y : (Fun K.k).Sub Unit} {ε : ℝ} (y : K.S.V.field Y) (e : 0 < ε) : ∀ᶠ B : Ball in atTop,
    ∀ {L : Ground} (z : Centre K L) {M : Lin} [Tensor M] (ψ : Spot L.S.V.const L.S.V.field M) (n : ℕ), 1 ≤ B.radius * n → ψ.share (O.ham z B n) ≤ B.radius →
      ∀ d ≥ n ^ 2, ∀ ρ ≥ 1, ∀ G, IsGauss K.S.V.const (.ind Y) d ρ G → ψ.share (z.vanishing (sys ⊤ G)) ≤ ε := by
  obtain ⟨γ, rfl⟩ : ∃ γ, 36 * γ = ε := ⟨ε / 36, by ring⟩
  replace e : 0 < γ := by linarith
  have radius {δ} (p : 0 < δ) (s) : ∀ᶠ B : Ball in atTop, s ≤ B.members ∧ B.radius ≤ δ := eventually_ge_atTop (⟨s, δ, p⟩ : Ball)
  let l := atTop.bind fun B : Ball => 𝓟 {p : Layered K.S.V.const K.S.V.field | ∀ m ∈ B.members, p.motion (O.member m) ≤ 3 * B.radius}
  have calm : Layered.vanishingVariationField l Y := O.field_le_of_members (Layered.le_slowVariation_class l K.S.V.le) (fun m =>
    ⟨(O.subsheaf_member m).1,
      tendsto_order.2 ⟨fun _ n => .of_forall fun p => n.trans_le (p.motion_nonneg _), fun δ p => eventually_bind.2 <|
        (radius (δ := δ / 4) (by positivity) {m}).mono fun B b _ h => (h m (by simpa using b.1)).trans_lt (by linarith)⟩⟩) y
  filter_upwards [eventually_bind.1 (calm.2.eventually_le_const (pow_pos e 2)), radius e 0] with B calm ⟨_, β⟩ L z M _ ψ n p h d l ρ r G g
  obtain ⟨Λ, len, small⟩ := O.exists_layers z ψ p h
  have big : B.radius * n ≤ γ * √d := by gcongr; exact Real.le_sqrt_of_sq_le (mod_cast l)
  have pos : 0 < √d := pos_of_mul_pos_right (by linarith) e.le
  obtain ⟨s, o, key⟩ := (z.layered Λ).exists_drift_le K.S.V.le y g (by linarith) ⌈γ * √d⌉₊
  have rank : rk (perm s G) ≤ 11 / 12 := by simpa using g.rk_ind_le (by simpa using pos) r
  rw [← sys_perm s, Lax.map_top, z.share_eq_drift Λ (K.S.V.field.perm_mem s (g.mem_ind (by linarith) (fun _ h => K.S.V.le h) (K.S.V.field.perm_mem · y))) (by linarith) o,
    div_le_iff₀ (by linarith)]
  have nonneg : 0 ≤ (z.layered Λ).drift (perm s G) := exc_nonneg ..
  generalize (z.layered Λ).drift (perm s G) = E at key nonneg
  have ceil := Nat.le_ceil (γ * √d)
  have := le_of_mul_le_mul_left (c := γ * √d) (key.trans <| calc
    _ ≤ d * γ ^ 2 := by gcongr; exact calm small
    _ = γ * √d * (γ * √d) := by rw [← sq, mul_pow, Real.sq_sqrt d.cast_nonneg, mul_comm]
    _ ≤ _ := by gcongr) (by linarith)
  have : E * ρ ≤ 3 * γ := le_of_mul_le_mul_right (by linarith [Nat.ceil_lt_add_one (mul_pos e pos).le]) pos
  nlinarith

end RankTwoForms.Origin₃
