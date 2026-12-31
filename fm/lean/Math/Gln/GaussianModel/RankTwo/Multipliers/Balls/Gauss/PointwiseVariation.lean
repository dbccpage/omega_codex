import Gln.GaussianModel.RankTwo.Multipliers.Balls.Centre
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Gauss.Drift

namespace RankTwoForms.Origin
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass

variable {K L : Ground} {M : Lin} [Tensor M]

theorem field_le_of_members (O : Origin K) {F : SubField (Fun K.k)} (c : K.S.V.const ≤ F) (m : ∀ m, F (O.emb (O.G.member m))) : K.S.V.field ≤ F := by
  obtain ⟨e, q⟩ := O.change
  have : ⊤ ≤ F.preimage O.emb := O.G.generate ▸ SubField.adjoin_le.2 ⟨fun _ _ X x => c (by simpa [q, emb] using e.const ⟨X, x, rfl⟩), m⟩
  refine e.generate c ?_
  rintro ι _ _ ⟨X, -, rfl⟩
  simpa [q, emb] using this (X := X) trivial

noncomputable abbrev _root_.RankTwoForms.Centre.layered (z : Centre K L) {ψ : Spot L.S.V.const L.S.V.field M} (Λ : ψ.Layers) : Layered K.S.V.const K.S.V.field where
  layers := Λ
  centre := ((Fun.const L.k).toPartialFieldEmb ⊤).comp z.value fun _ _ _ _ => trivial
  moving := (Fun.map z.emb).toPartialFieldEmb _
  const _ := by rw [L.S.const_eq]; exact SitedFieldEmbedding.range_self ..
  field y := by obtain ⟨e, q⟩ := z.change; exact q ▸ e.field y
  eq y := by
    rw [K.S.const_eq] at y
    obtain ⟨X, -, rfl⟩ := y
    exact (congrArg (Fun.const L.k ·) (z.value_const X)).trans (by simp)

theorem _root_.RankTwoForms.Centre.share_eq_drift (z : Centre K L) {ψ : Spot L.S.V.const L.S.V.field M} (Λ : ψ.Layers) {A} (a : K.S.V.field A) (r : rk A < 1) (o : On Λ.sitesᶜ A) :
    ψ.share (z.vanishing (sys ⊤ A)) = (z.layered Λ).drift A / (1 - rk A) := by
  have x := z.over_vanishing (X := sys ⊤ A) (by simpa [exc, a, K.S.V.const.top])
  have o : On ψ.sitesᶜ A := On.mono o (by simpa using Λ.subset)
  rw [z.vanishing_sys (Class.top _) a, top_inf_eq] at x ⊢
  rw [ψ.share_subsys x (by simpa using z.value.toPPoint.on a o) (by simp) (by simpa)]
  simp [Layered.drift, exc]

theorem _root_.RankTwoForms.Centre.exists_layers (z : Centre K L) (ψ : Spot L.S.V.const L.S.V.field M) {A} (a : K.S.V.field A) (r : rk A < 1) {n} (p : 0 < n) (m : ℕ) :
    ∃ Λ : ψ.Layers, Λ.length = m + 1 ∧ (z.layered Λ).motion A / (1 - rk A) ≤ m / n + ψ.share ((z.vanishing (sys ⊤ A)).hamming n m) := by
  obtain ⟨T, ct, o⟩ := exists_on A
  obtain ⟨g, c, d⟩ := exists_copies ℕ Set.countable_empty ct ψ.countable (Set.empty_disjoint _)
  have x := z.over_vanishing (X := sys ⊤ A) (by simpa [exc, a, K.S.V.const.top])
  rw [z.vanishing_sys (Class.top _) a, top_inf_eq] at x ⊢
  obtain ⟨kc, -, -, fa, -⟩ := over_subsystemClassMk.1 x
  have oc : On T (Fun.const L.k (z.value A)) := by simpa using z.value.toPPoint.on a o
  have oa := (Fun.map z.emb).on o
  obtain ⟨Λ, i, len, dis, h⟩ := ψ.exists_layers (m := m) c.pairwise d (fun _ => ct.image _) (fun i => L.S.V.le (L.S.V.const.perm_mem (g i) kc))
    (fun i => L.S.V.field.perm_mem (g i) fa) (fun _ => On.image oc _) (fun _ => On.image oa _) (by simpa) p
  replace x := x.hamming n m
  rw [SubsystemClass.hamming_eq c oc (by simp) oa] at x ⊢
  refine ⟨Λ, len, ?_⟩
  rw [ψ.share_subsys x (Class.inf _ (by simp) (Class.atLeast _ fun i _ => On.compl (On.image oc _) (d i))) (by simp) (Class.finsetSup _ fun i _ => On.compl (On.image oa _) (d i)),
    Layered.motion_eq _ a (On.compl (On.image o _) dis)]
  have k (i) := L.S.V.const.perm_mem (g i) kc
  rw [← (sorted_rel (fun X b => L.S.V.const X ∧ ψ.base X = b) (X := fun i => perm (g i) (Fun.const L.k (z.value A))) ⟨Class.top _, by simp⟩ ⟨Class.bot _, by simp⟩
    (fun a b => ⟨Class.sup _ a.1 b.1, by rw [ψ.base.map_sup a.1 b.1, a.2, b.2]⟩) (fun a b => ⟨Class.inf _ a.1 b.1, by rw [ψ.base.map_inf a.1 b.1, a.2, b.2]⟩)
    (fun i _ => ⟨k i, (ψ.const (k i) (On.compl (On.image oc _) (d i))).symm⟩) m).2, sorted_eq_atLeast ((c.indep oc oc).set_pairwise _)] at h
  simpa [Layered.layerVariation, z.value.map_perm _ a, exc] using h

theorem exists_sys_top (O : Origin K) (s) : ∃ A, K.S.V.field A ∧ rk A < 1 ∧ sys ⊤ A = O.prod s := by
  have : (O.G.prod s).size = 1 := by induction s using Multiset.induction <;> simp_all [Members.prod, Members.sys]
  obtain ⟨N, A, e⟩ := (O.prod s).exists_rep
  obtain rfl : N = ⊤ := eq_of_le_of_rk_le le_top (by simpa [prod, this] using (congrArg Sys.size e).ge)
  obtain ⟨-, a, p⟩ := Sys.over_sys.1 (e ▸ (O.fixed_prod s).isOver)
  exact ⟨A, a, by simpa [exc] using p, e⟩

theorem exists_layers (O : Origin K) (z : Centre K L) (ψ : Spot L.S.V.const L.S.V.field M) {B : Ball} {n : ℕ} (p : 1 ≤ B.radius * n) (h : ψ.share (O.ham z B n) ≤ B.radius) :
    ∃ Λ : ψ.Layers, Λ.length ≤ 3 * B.radius * n ∧ ∀ m ∈ B.members, (z.layered Λ).motion (O.emb (O.G.member m)) ≤ 3 * B.radius := by
  have pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; norm_num at p)
  have ceil := Nat.ceil_lt_add_one (zero_le_one.trans p)
  obtain ⟨A, a, r, e⟩ := O.exists_sys_top B.members
  obtain ⟨Λ, len, small⟩ := z.exists_layers ψ a r pos ⌈B.radius * n⌉₊
  refine ⟨Λ, by simp [len]; linarith, fun m mem => ?_⟩
  rw [e] at small
  replace small := small.trans (add_le_add ((div_le_iff₀ (a := 2 * B.radius) (by positivity)).2 (by linarith)) h)
  obtain ⟨s, q⟩ := Multiset.exists_cons_of_mem mem
  have single : O.prod {m} = sys ⊤ (O.emb (O.G.member m)) := by simp [prod, Members.prod, Members.sys]
  generalize O.emb (O.G.member m) = Y at single ⊢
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

theorem eventually_share_gauss (O : Origin K) {Y : (Fun K.k).Sub Unit} {ε : ℝ} (y : K.S.V.field Y) (e : 0 < ε) : ∀ᶠ B : Ball in atTop,
    ∀ {L : Ground} (z : Centre K L) {M : Lin} [Tensor M] (ψ : Spot L.S.V.const L.S.V.field M) (n : ℕ), 1 ≤ B.radius * n → ψ.share (O.ham z B n) ≤ B.radius →
      ∀ d ≥ n ^ 2, ∀ ρ ≥ 1, ∀ G, IsGauss K.S.V.const (.ind Y) d ρ G → ψ.share (z.vanishing (sys ⊤ G)) ≤ ε := by
  obtain ⟨γ, rfl⟩ : ∃ γ, 36 * γ = ε := ⟨ε / 36, by ring⟩
  replace e : 0 < γ := by linarith
  have radius {δ} (p : 0 < δ) (s) : ∀ᶠ B : Ball in atTop, s ≤ B.members ∧ B.radius ≤ δ := eventually_ge_atTop (⟨s, δ, p⟩ : Ball)
  let l := atTop.bind fun B : Ball => 𝓟 {p : Layered K.S.V.const K.S.V.field | ∀ m ∈ B.members, p.motion (O.emb (O.G.member m)) ≤ 3 * B.radius}
  have calm : Layered.vanishingVariationField l Y := O.field_le_of_members (Layered.le_slowVariation_class l K.S.V.le) (fun m =>
    ⟨by obtain ⟨e, q⟩ := O.change; simpa [q, emb] using e.field ⟨O.G.member m, trivial, rfl⟩,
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

end RankTwoForms.Origin
