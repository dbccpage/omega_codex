import Gln.GaussianModel.SteinbergRankThree.Frobenius.LocalAction
import Gln.GaussianModel.SteinbergRankThree.Frobenius.LocalInequality.Main

namespace SteinbergRankThree.Frobenius
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Unif
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} (𝒞 : 𝓕.Classes)

structure Reduction (x : Prime W) (ε : ℝ) where
  M : Type
  [monoid : CommMonoid M]
  [action : MulDistribMulAction x.unif.group M]
  𝒦 : Calculus x.unif M (C := Cone 𝒞.V.Cl) 𝒞.H
  plain : LocalActionSystems 𝒞 x →* M
  plain_smul (g : x.unif.group) (X) : plain (g • X) = g • plain X
  cls_plain (X) : 𝒦.cls (plain X) = 𝒞.V.cls X.1
  act_eq (g) : 𝒦.act g = 𝒞.act (x.pair g)⁻¹
  ρ : M → ℝ
  radius : 𝒦.IsRadius ρ
  congruence (X Y) : ρ (X * x.unif.S • plain Y) = ρ (X * plain Y)
  upper {X} {ξ : 𝒞.V.Cl} : Stable x.unif.K X → 𝒦.cls X = ξ → ρ X ≤ (1 + ε) * √((ξ + (ε * ρ X) • 𝒞.H) ⬝ (ξ + (ε * ρ X) • 𝒞.H))

attribute [instance] Reduction.monoid Reduction.action

def HasReductions (l : Filter (Prime W)) : Prop := ∀ ε > (0 : ℝ), ∀ X : Fin 4 → Sys 𝓕.Fn, (∀ j, 𝒞.Good (X j)) →
  ∃ n > 0, ∃ P, 𝒞.Good P ∧ 𝒞.V.cls P ≤ (ε * (n : ℕ)) • 𝒞.H ∧ ∀ᶠ x in l, ∃ R : Reduction 𝒞 x ε,
    ∀ j (Y : LocalActionSystems 𝒞 x), Y.1 = X j ^ n * P → n * (√(𝒞.V.cls (X j) ⬝ 𝒞.V.cls (X j)) - ε) ≤ R.ρ (R.plain Y)

def Terms (x : Prime W) (v : Fin 4 → 𝒞.V.Cl) : Prop := ∃ (y : _) (T : Fin 4 → Multiset x.unif.group),
  (∀ (A : Type) [AddCommMonoid A] (F : _ → A), Fixes x.unif.K F →
    (∀ j, Fixes x.unif.K (op (T j) F)) ∧ op (T 0) F + U (U (op (T 2) F)) = U (op (T 1) F) + U (U (U (op (T 3) F)))) ∧
  𝒞.Bounded y ∧ (∀ k ∈ x.unif.K, 𝒞.act (x.pair k)⁻¹ y = y) ∧ ∀ j, (-x.p ^ 2 : ℝ) ^ j.1 • ((T j).map fun g => 𝒞.act (x.pair g)⁻¹ y).sum = v j

def rays : Set 𝒞.V.Cl := {ξ | ∃ X, 𝒞.Good X ∧ ∃ t ≥ (0 : ℝ), t • 𝒞.V.cls X = ξ}

variable {𝒞} {l : Filter (Prime W)} {X T : Sys 𝓕.Fn} {ξ ζ : 𝒞.V.Cl} {t : ℝ}

theorem mem_rays (h : 𝒞.Good X) (p : 0 ≤ t) : t • 𝒞.V.cls X ∈ rays 𝒞 := ⟨X, h, t, p, rfl⟩

theorem smul_mem_rays (h : ξ ∈ closure (rays 𝒞)) (p : 0 ≤ t) : t • ξ ∈ closure (rays 𝒞) :=
  map_mem_closure (continuous_const_smul t) h fun _ ⟨X, x, s, q, e⟩ => ⟨X, x, t * s, by positivity, by rw [mul_smul, e]⟩

theorem add_mem_rays (a : ξ ∈ closure (rays 𝒞)) (b : ζ ∈ closure (rays 𝒞)) : ξ + ζ ∈ closure (rays 𝒞) := by
  rw [← closure_closure]
  refine map_mem_closure₂ continuous_add a b ?_
  rintro _ ⟨X, x, s, p, rfl⟩ _ ⟨Y, y, t, q, rfl⟩
  refine mem_closure_of_tendsto (((tendsto_nat_ceil_mul_div_atTop p).smul_const _).add ((tendsto_nat_ceil_mul_div_atTop q).smul_const _)) ?_
  filter_upwards [eventually_ge_atTop 0] with n n0
  refine ⟨_, 𝒞.good.mul_mem (𝒞.good.pow_mem x ⌈s * n⌉₊) (𝒞.good.pow_mem y ⌈t * n⌉₊), n⁻¹, by positivity, ?_⟩
  rw [Variety.cls_mul (x.finite.pow _) (y.finite.pow _), Variety.cls_pow x.finite, Variety.cls_pow y.finite]; module

theorem eventually_level (large : Tendsto Prime.p l atTop) {n : ℕ} (n0 : n ≠ 0) : ∀ᶠ x in l, ∀ k ∈ x.unif.K, x.s.gl k ∈ level n := by
  filter_upwards [large.eventually_gt_atTop n] with x big
  have a (k) (m : k ∈ x.unif.K) : (x.s.gl k).1 - 1 ∈ Addr.lattice n := by
    obtain ⟨g, e : _ = k.1⟩ := m
    rw [Split.val_gl, add_sub_cancel_left, x.integral, ← e, Padic.norm_natCast_eq_one_iff.2 (Nat.coprime_of_lt_prime n0 big x.prime.out)]
    intro i j
    refine le_of_eq_of_le (congrArg _ ?_) ((g.1 - 1) i j).2
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]; split <;> rfl
  exact fun k m => ⟨a k m, by simpa using a _ (inv_mem m)⟩

theorem eventually_stable (large : Tendsto Prime.p l atTop) (h : 𝒞.Good X) : ∀ᶠ x in l, Stable (M := LocalActionSystems 𝒞 x) x.unif.K ⟨X, h⟩ := by
  obtain ⟨n, n0, f⟩ := exists_move_eq h
  filter_upwards [eventually_level large n0] with x a k m
  refine Subtype.ext (show 𝓕.move _ X = X from ?_)
  rw [x.pair_of_mem m, ← map_inv]
  exact f _ (inv_mem (show (x.toG m).1 ∈ level n from x.val_toG m ▸ a k m))

theorem Reduction.sum_le {x : Prime W} {ε : ℝ} (R : Reduction 𝒞 x ε) (e0 : 0 ≤ ε) {e : 𝒞.V.Cl} (c : InForwardCone e) (unit : e ⬝ e = 1)
    {γ : ℝ} (γ0 : 0 ≤ γ) (small : (1 + ε) * (1 + (1 + γ) * ε * (e ⬝ 𝒞.H)) ≤ 1 + γ) {v} (terms : Terms 𝒞 x v)
    {X : Fin 4 → LocalActionSystems 𝒞 x} {T : LocalActionSystems 𝒞 x} {s : Fin 4 → ℝ} (f : ∀ j, Stable x.unif.K (X j)) (t : Stable x.unif.K T) (pos : ∀ j, 0 ≤ s j)
    (le : ∀ j, InForwardCone (𝒞.H + v j - s j • 𝒞.V.cls (X j).1)) :
    ∑ j, s j * (R.ρ (R.plain (X j * T)) - (1 + γ) * (e ⬝ 𝒞.V.cls T.1)) ≤ 4 * ((1 + γ) * (e ⬝ 𝒞.H)) := by
  obtain ⟨y, H, hecke, bounded, fixed, eq⟩ := terms
  have plain {X} (h : Stable x.unif.K X) : Stable x.unif.K (R.plain X) := fun k m => by rw [← R.plain_smul, h k m]
  have up {X} (h : Stable x.unif.K X) (ξ : 𝒞.V.Cl) (q : R.𝒦.cls X = ξ) (n : InForwardCone ξ) : R.ρ X ≤ (1 + γ) * (e ⬝ ξ) := by
    have p := R.radius.nonneg X
    have a := c.sqrt_mul_le (n.add ((inForwardCone_of_timelike 𝒞.timelike).smul (mul_nonneg e0 p)))
    have b := R.upper h q
    rw [unit, Real.sqrt_one, one_mul] at a; grw [a, dot_add, dot_smul] at b
    exact le_of_mul_le_mul_left (a := 1 + ε) (by nlinarith) (by positivity)
  let ℓ : Cone 𝒞.V.Cl →L[ℝ] ℝ := ((1 + γ) • form e : 𝒞.V.Cl →L[ℝ] ℝ)
  obtain ⟨τ, radius, upper, lower⟩ := R.radius.exists_test (.powers (R.plain T))
    (by rintro _ ⟨n, rfl⟩; exact ⟨(plain t).pow n, fun X => by simpa only [map_pow] using R.congruence X (T ^ n)⟩) ℓ fun X h =>
      up h _ rfl ((Cone.nonneg_iff (E := 𝒞.V.Cl)).1 (R.𝒦.nonneg X))
  have acts (H) : R.𝒦.acts H y = (H.map fun g => 𝒞.act (x.pair g)⁻¹ y).sum := by
    induction H using Multiset.induction with
    | empty => rfl
    | cons g H ih => rw [Multiset.map_cons, Multiset.sum_cons, ← ih, ← R.act_eq]; exact R.𝒦.acts_cons g y
  refine le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (pos j)) (CalculusWithRadius.sum_le ⟨R.𝒦, τ, radius⟩ ℓ upper hecke (y := y)
    (fun k m => R.act_eq k ▸ fixed k m) (closure_mono (X := 𝒞.V.Cl) ?_ bounded.2) (fun j => plain (f j)) pos fun j => ?_)
  · have := lower (R.plain (X j)) _ (Submonoid.mem_powers _)
    rwa [R.cls_plain, ← map_mul] at this
  · rintro _ ⟨X, h, t, p, c, rfl⟩
    exact ⟨R.plain ⟨X, h⟩, t, p, c, congrArg (fun a : 𝒞.V.Cl => t • a - c • 𝒞.H) (R.cls_plain _)⟩
  · have := le j
    rwa [← eq, ← acts, ← R.cls_plain] at this

variable (h : HasReductions 𝒞 l) (large : Tendsto Prime.p l atTop)
include h large

theorem HasReductions.sum_le {X : Fin 4 → Sys 𝓕.Fn} {s : Fin 4 → ℝ} (good : ∀ j, 𝒞.Good (X j)) (pos : ∀ j, 0 ≤ s j)
    (often : ∃ᶠ x in l, ∃ v, Terms 𝒞 x v ∧ ∀ j, InForwardCone (𝒞.H + v j - s j • 𝒞.V.cls (X j))) (g : 𝒞.Good T) (big : Timelike (𝒞.V.cls T)) :
    𝒞.V.cls T ⬝ (∑ j, s j • 𝒞.V.cls (X j)) ≤ 4 * (𝒞.V.cls T ⬝ 𝒞.H) := by
  obtain ⟨a, a0, e, unit, eq⟩ : ∃ a > (0 : ℝ), ∃ e, e ⬝ e = 1 ∧ 𝒞.V.cls T = a • e := by
    have := Real.sqrt_pos.2 big.1
    exact ⟨_, this, _, by simp only [smul_dot, dot_smul]; field_simp; exact (Real.sq_sqrt big.1.le).symm, (smul_inv_smul₀ this.ne' _).symm⟩
  have c : InForwardCone e := inForwardCone_iff_axis.2 ⟨by simp [unit], nonneg_of_mul_nonneg_right (by simpa only [eq, dot_smul] using big.2.le) a0⟩
  simp only [eq, smul_dot]; rw [mul_left_comm, dot_sum]; gcongr a * ?_
  simp only [dot_smul]
  suffices k : ∀ γ > (0 : ℝ), ∑ j, s j * (e ⬝ 𝒞.V.cls (X j) - γ) ≤ 4 * (e ⬝ 𝒞.H) from le_of_tendsto (x := 𝓝[>] (0 : ℝ))
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono k)
  intro γ γ0
  obtain ⟨N, far⟩ := (eventually_all.2 fun j => (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos a0 γ0)).eventually_ge_atTop ((e ⬝ 𝒞.V.cls (X j) - γ) ^ 2)).exists
  suffices k : ∀ ε > (0 : ℝ), ∑ j, s j * (N * a + (e ⬝ 𝒞.V.cls (X j) - γ) - ε - (1 + ε) * (N * a + ε * (e ⬝ 𝒞.H))) - 4 * ε * (e ⬝ 𝒞.H) ≤ 4 * (e ⬝ 𝒞.H) from
    le_of_tendsto (x := 𝓝[>] (0 : ℝ)) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono k)
  intro ε ε0
  obtain ⟨δ, tiny, δ0, δε⟩ := ((((Continuous.tendsto' (f := fun δ => (1 + δ) * (1 + (1 + ε) * δ * (e ⬝ 𝒞.H))) (by fun_prop) 0 1 (by simp)).mono_left
    nhdsWithin_le_nhds).eventually_le_const (lt_add_of_pos_right 1 ε0)).and (Ioc_mem_nhdsGT ε0)).exists
  obtain ⟨n, n0, P, p, small, ev⟩ := h δ δ0 _ fun j => 𝒞.good.mul_mem (good j) (𝒞.good.pow_mem g N)
  have n0 : (0 : ℝ) < n := mod_cast n0
  obtain ⟨x, ⟨v, terms, le⟩, ⟨R, low⟩, fX, fT, fP⟩ := (often.and_eventually (ev.and ((eventually_all.2 fun j => eventually_stable large (good j)).and
    ((eventually_stable large g).and (eventually_stable large p))))).exists
  have key := R.sum_le δ0.le c unit ε0.le tiny terms (s := fun j => s j / n) (fun j => (fX j).pow n) (((fT.pow N).pow n).mul fP) (fun j => div_nonneg (pos j) n0.le)
    fun j => show InForwardCone (_ - _ • 𝒞.V.cls (X j ^ n)) by rw [Variety.cls_pow (good j).finite, smul_smul, div_mul_cancel₀ _ n0.ne']; exact le j
  refine sub_le_iff_le_add.2 (le_trans (Finset.sum_le_sum fun j _ => ?_) (key.trans_eq (by ring)))
  have root : N * a + (e ⬝ 𝒞.V.cls (X j) - γ) ≤ √(𝒞.V.cls (X j * T ^ N) ⬝ 𝒞.V.cls (X j * T ^ N)) := Real.le_sqrt_of_sq_le <| by
    simp only [Variety.cls_mul (good j).finite (g.finite.pow N), Variety.cls_pow g.finite, eq, add_dot, dot_add, smul_dot, dot_smul, unit, dot_comm _ e]
    nlinarith [far j, Variety.cls_dot_nonneg (V := 𝒞.V) (X j) (X j), sq_nonneg (e ⬝ 𝒞.V.cls (X j) - γ)]
  have cost : e ⬝ 𝒞.V.cls ((T ^ N) ^ n * P) ≤ n * (N * a + ε * (e ⬝ 𝒞.H)) := by
    have := c.dot_nonneg (inForwardCone_of_timelike 𝒞.timelike)
    grw [← δε]
    have := small T
    simp only [Variety.cls_mul ((g.finite.pow N).pow n) p.finite, Variety.cls_pow (g.finite.pow N), Variety.cls_pow g.finite, eq, dot_add, dot_smul, unit, dot_comm _ e] at this ⊢
    nlinarith
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((le_div_iff₀' n0).2 (le_trans ?_ (sub_le_sub (low j _ ?_) (mul_le_mul_of_nonneg_left cost (by positivity))))) (pos j)
  · grw [← root, δε]; exact le_of_eq (by ring)
  · rw [mul_pow, mul_assoc]; rfl

theorem HasReductions.sum_eq_zero {z : Fin 4 → 𝒞.V.Cl} (bounded : ∀ j, 𝒞.Bounded (z j)) (neg : 𝒞.Bounded (-∑ j, z j))
    (often : ∀ c > (0 : ℝ), ∀ V ∈ 𝓝 (c • z), ∃ᶠ x in l, ∃ v, Terms 𝒞 x v ∧ v ∈ V) : ∑ j, z j = 0 := by
  have tH {γ : ℝ} (p : 0 < γ) {a : 𝒞.V.Cl} (t : Timelike a) : Timelike (γ • a) := by have := t.1; have := t.2; constructor <;> simp only [smul_dot, dot_smul] <;> positivity
  have test {T} (g : 𝒞.Good T) (big : Timelike (𝒞.V.cls T)) : 𝒞.V.cls T ⬝ (∑ j, z j) ≤ 0 := by
    suffices k : ∀ γ > (0 : ℝ), 𝒞.V.cls T ⬝ (∑ j, z j) ≤ 8 * γ * (𝒞.V.cls T ⬝ 𝒞.H) from ge_of_tendsto (x := 𝓝[>] (0 : ℝ))
      ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono k)
    intro γ γ0
    have each (j) : ∀ᶠ c : ℝ in atTop, ∃ ξ ∈ rays 𝒞, Timelike (c • (𝒞.H - ξ) + z j) ∧ Timelike ((2 * γ) • 𝒞.H - (c • (𝒞.H - ξ) + z j)) := by
      have o : IsOpen {a : 𝒞.V.Cl | Timelike a} := isOpen_iff_mem_nhds.2 fun _ => eventually_timelike
      have o := o.inter (o.preimage (continuous_sub_left ((2 * γ) • 𝒞.H)))
      obtain ⟨_, m, X, l, t, p, b, rfl⟩ := mem_closure_iff.1 (bounded j).2 _ (o.preimage (continuous_sub_left (γ • 𝒞.H + z j)))
        (by simpa [two_mul, add_smul] using tH γ0 𝒞.timelike)
      filter_upwards [eventually_ge_atTop (b + γ), eventually_gt_atTop 0] with c q c0
      exact (mem_closure_iff.1 (smul_mem_rays (add_mem_rays (subset_closure (mem_rays l p)) (smul_mem_rays 𝒞.nef (sub_nonneg.2 q))) (inv_pos.2 c0).le) _
        (o.preimage (f := fun ξ => c • (𝒞.H - ξ) + z j) (by fun_prop)) (by
          rw [Set.mem_preimage] at m ⊢; convert m using 1; rw [smul_sub, smul_inv_smul₀ c0.ne']; module)).imp fun _ h => h.symm
    obtain ⟨c, c0, k⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 each)).exists
    choose ξ m a b using k
    choose X good s pos eq using m
    have key := h.sum_le large good pos (often c⁻¹ (by positivity) _ (eventually_all.2 fun j =>
      ((Continuous.tendsto' (f := fun v : Fin 4 → _ => 𝒞.H + v j - s j • 𝒞.V.cls (X j)) (by fun_prop) _ _ (by simp [eq, c0.ne']; abel)).eventually
        (eventually_timelike (tH (inv_pos.2 c0) (a j)))).mono fun _ => inForwardCone_of_timelike)) g big
    have b (j) := (inForwardCone_of_timelike big).dot_nonneg (inForwardCone_of_timelike (b j))
    simp only [eq, Fin.sum_univ_four, dot_add, dot_sub, dot_smul] at key b ⊢
    nlinarith [b 0, b 1, b 2, b 3]
  have deg : 𝒞.H ⬝ (∑ j, z j) = 0 := by simpa using neg.1
  have ray {ξ} (m : ξ ∈ rays 𝒞) : ξ ⬝ (∑ j, z j) ≤ 0 := by
    by_contra! p
    have c : InForwardCone ξ := by
      obtain ⟨X, -, t, q, rfl⟩ := m
      exact (inForwardCone_cls X).smul q
    obtain ⟨_, ⟨a, b⟩, X, g, t, q, rfl⟩ := mem_closure_iff_nhds.1 (add_mem_rays (subset_closure m) 𝒞.nef) _
      ((eventually_timelike (c.timelike_add 𝒞.timelike)).and ((Continuous.tendsto (f := (· ⬝ ∑ j, z j)) (by fun_prop) _).eventually_const_lt (u := 0) (by simpa [deg])))
    obtain rfl | q := q.eq_or_lt
    · simp at b
    rw [smul_dot] at b; nlinarith [test g (by simpa [q.ne'] using tH (inv_pos.2 q) a)]
  have sq : (-∑ j, z j) ⬝ (∑ j, z j) ≤ 0 := closure_minimal (t := {a | a ⬝ (∑ j, z j) ≤ 0})
    (by rintro _ ⟨X, l, t, p, c, rfl⟩; simpa [deg] using ray (mem_rays l p)) (isClosed_le (by fun_prop) continuous_const) neg.2
  obtain ⟨C, p, le⟩ := 𝒞.timelike.exists_norm_le
  have := le (∑ j, z j)
  rw [deg] at this; rw [neg_dot, neg_nonpos] at sq
  exact norm_eq_zero.1 (sq_nonpos_iff _ |>.1 (this.trans (mul_nonpos_of_nonneg_of_nonpos p.le (by nlinarith [𝒞.timelike.1]))))

end
end SteinbergRankThree.Frobenius
