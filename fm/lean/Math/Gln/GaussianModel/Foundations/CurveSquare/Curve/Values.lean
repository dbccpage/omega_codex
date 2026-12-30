import Gln.GaussianModel.Foundations.CurveSquare.Curve.Square
import Gln.GaussianModel.Foundations.CurveSquare.Curve.RegularSections

noncomputable section
namespace GaussianFoundations.Rules
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} {A B N X : L.Sub Unit}
  {J J' : L.Place → ℝ} {φ : Z → ℝ} {ε : ℝ}

theorem excMod_le_exc_sections_add_h1 (σ : Sections c.C c.A) (d : σ.Dom (sheaf B)) (b : Bdl B) (x : c.C X) (o : On σ.sitesᶜ X) (r : c.Regular J) (k : ℕ) :
    excMod J B X ≤ exc (σ.Γ k (sheaf B)) ((σ.van k J).left Unit ⊔ X.right _) + h1 ⊥ B (k - ∫ v, J v) := by
  have t (F : L.Sheaf Unit) (a : ℝ) : Tendsto (fun n : ℕ => H1 ⊥ F (n - a)) atTop (𝓝 0) :=
    (tendsto_H1 bot_le).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  rw [← sub_nonpos, excMod_eq r.integrable r.nonneg b (c.C.bundle_of_constant x)]
  refine ge_of_tendsto (by simpa using (t (sheaf B ⊔ sheaf X) (∫ v, J v)).add (t (sheaf B ⊓ sheaf X) 0)) ((eventually_ge_atTop k).mono fun n l => ?_)
  have d' := σ.dom_const x o
  have h₁ := σ.vanLaws.lenMod_le (Class.sup _ d d') r n
  have h₂ := σ.excess_sections_sup_le (k := n) d d'
  have h₃ := σ.vanLaws.excess_le_lenMod d' r n
  have h₄ := (σ.vanLaws.excess_le_lenMod d r n).trans (σ.vanLaws.lenMod_le_T d r k.cast_nonneg (Nat.cast_le.2 l))
  have h₅ : exc (σ.Γw n k (sheaf B)) ((σ.van n J).left Unit ⊔ σ.Γ n (sheaf X)) ≤ exc (σ.Γ k (sheaf B)) ((σ.van k J).left Unit ⊔ σ.Γ k (sheaf X)) := by
    refine (excess_mono₃ (σ.map_widen l).ge ?_).trans (excess_map_le₃ ..)
    rw [Lin.Sub.map_sup, σ.map_widen l, ← σ.vanLaws.comap_widen l]
    exact sup_le_sup (map_le_iff.2 fun x h => by simpa using h) σ.Γw_le
  simp only [σ.Γ_const _ x o, lenMod_sheaf r.nonneg (c.C.bundle_of_constant x), H1_bot_sheaf b, Sections.Γw] at h₂ h₃ h₄ h₅
  generalize σ.Γ n (sheaf B ⊔ sheaf X) = U, σ.Γ n (sheaf B) = G, (σ.van n J).left Unit = V, X.right (Fin n) = R, (σ.T n k).left Unit = T at *
  have h₆ := Super.excess_submodular₃ G (G ⊓ T ⊔ R) V
  have h₇ := excess_mono₃ (by order : G ⊓ T ≤ G ⊓ (G ⊓ T ⊔ R)) (le_refl V)
  have h₈ : exc (G ⊓ T ⊔ R) V = exc (G ⊓ T) (V ⊔ R) + exc R V := by simp [exc, sup_assoc, sup_comm R]
  rw [← sup_assoc, sup_inf_self] at h₆; linarith [excess_triangle₄ U (G ⊔ R) V]

namespace Frame
variable (f : Frame c)

def van (J : L.Place → ℝ) : L.Sub Unit := pack f.Φ (c.σ.van f.k J)

theorem off_van (J) : On f.Sᶜ (c.σ.van f.k J) := f.off (c.σ.vanLaws.on ..)

theorem mul_exc_sections_inf_pack (b : f.Good B) (o : On f.sitesᶜ X) {U V} (u : On f.Sᶜ U) (v : On f.Sᶜ V) :
    f.k * exc (f.Γ B ⊓ pack f.Φ U) (X ⊔ pack f.Φ V) = exc (c.σ.Γ f.k (sheaf B) ⊓ U.left Unit) (V.left Unit ⊔ X.right _) := by
  have := f.off_Γ (f.dom_sheaf b); have := On.mono o f.sub_S
  rw [← f.mul_exc_put_put (by in_class) (by in_class), place_inf₂, f.place_sup (by in_class) (by in_class), place_left_eq_pack, place_left_eq_pack, f.place_right_eq_self o, f.Γ_eq b le_rfl rfl,
    sup_comm, sec]

theorem mul_exc_le_excMod (b : f.Good B) (x : c.C X) (o : On f.sitesᶜ X) (r : c.Regular J) (r' : c.Regular J') :
    f.k * exc (f.Γ B ⊓ f.van J) (X ⊔ f.van (J + J')) ≤ excMod J' B X := by
  rw [van, van, f.mul_exc_sections_inf_pack b o (f.off_van _) (f.off_van _), excMod_eq r'.integrable r'.nonneg b.2 (c.C.bundle_of_constant x)]
  simpa using c.σ.vanLaws.layer (f.dom (f.dom_sheaf b)) x (On.mono o f.sub_σ) r (c.C.regularLaws.add r r') (r'.nonneg.mono fun _ => le_add_of_nonneg_right) f.k

variable [MovingDivisors c] [Graphs c]

def K (φ : Z → ℝ) : L.Sub Unit := pack f.Φ (c.K f.k φ)

omit [RegularDivisors L] in
theorem val_K : ∀ᶠ y : c.Point in c.generic, ∀ φ, IsProfile φ → y.Dom (f.K φ) ∧ y (f.K φ) = f.van (y.graph φ) := by
  filter_upwards [Curve.fine, c.eventually_dom (c.alg_of_const f.const)] with y h d φ p
  have := h.dom_K p f.k
  exact ⟨Class.pack _ d this, by simp (disch := in_class) only [K, van, pack, PHom.map_map, PHom.map_inf, PHom.map_comap, h.apply_K p, y.map_const f.const]⟩

theorem alg_K (φ) : c.Alg (f.K φ) := Class.pack _ (c.alg_of_const f.const) (c.alg_K _ _)

theorem tr_K (p : IsProfile φ) (u) : c.tr u (f.K φ) = f.K (Z.shift u φ) := by
  have := c.alg_of_const f.const; have := c.alg_K f.k φ
  simp (disch := in_class) only [K, pack, PHom.map_map, PHom.map_inf, PHom.map_comap, c.K_shift p, c.tr_const f.const]

omit [RegularDivisors L] in
theorem good_peak (r : c.Reg A) (o : On f.sitesᶜ A) (w : ℝ) : f.Good (peak A w) :=
  ⟨⟨(Constants.closed_regular _).mem_of_tendsto (tendsto_smoothing A w) (.of_forall fun _ => HasManyDisjointDivisors.smoothing (hasManyDisjointDivisors_sheaves c) Constants.ample_regular.1
    (Class.hasSteps_stepClosure _) (fun _ => Constants.exists_regular_subbundle_near c.bdl r) _ _), on_peak o w⟩, subbundle_peak ..⟩

theorem values (a : c.Alg A) (o : On f.sitesᶜ A) (hε : 0 < ε) : ∃ δ > 0, ∀ α, Thin δ 1 α → exc (f.Γ A) (f.K α ⊔ A) ≤ ε * mass α := by
  refine (still c a (mul_pos f.pos hε)).imp fun δ h => ⟨h.1, fun α thin => ?_⟩
  have n : c.C (f.Γ A) := Class.pack _ f.const (Class.reindex _ (c.σ.const_Γ ..))
  obtain ⟨y, h, k, fine, d, d'⟩ := ((h.2 α thin).and <| f.val_K.and <| Curve.fine.and <| (c.eventually_dom a).and (c.eventually_dom (c.alg_of_const n))).exists
  replace k := k α thin.1
  obtain ⟨B, ⟨b, l⟩, e⟩ := f.exists_Γ A
  have r := fine.regular thin.1
  have := (f.mul_exc_le_excMod b (y.const A) (y.on o) c.C.regularLaws.zero r).trans (excMod_mono r.integrable r.nonneg l le_rfl)
  rw [van, Sections.van_zero, f.packing.packs.pack_top, inf_top_eq, zero_add, f.Γ_eq b le_rfl rfl, ← e, sup_comm] at this
  rw [← y.emb.exc_apply_apply d' (Class.sup _ k.1 d), y.emb.map_sup k.1 d, k.2, y.map_const n]
  exact le_of_mul_le_mul_left (this.trans (by simpa [mul_assoc] using h 1)) f.pos

theorem rk_le_of_values (a : c.Alg A) (b : Bdl A) (o : On f.sitesᶜ A) (n : c.C N)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ α, Thin δ 1 α → exc N (f.K α ⊔ A) ≤ ε * mass α) : f.k * rk N ≤ h0 ⊥ A f.k := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have k := f.pos
  obtain ⟨p, price⟩ := exists_hp_le A f.k (half_pos hη)
  obtain ⟨θ, hθ, final⟩ := exists_pos_mul_lt (half_pos hη) (|p| + 2 * f.k)
  obtain ⟨D, hD, big⟩ : ∃ D > 0, f.k + ht A + 2 * θ ≤ D * θ := ⟨_, by have := ht_nonneg b; positivity, (div_mul_cancel₀ _ hθ.ne').ge⟩
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt hθ (D + 1)
  obtain ⟨δ₁, p₁, h₁⟩ := h ε hε
  obtain ⟨δ₂, p₂, h₂⟩ := still c a hε
  obtain ⟨δ₃, p₃, h₃⟩ := Thin.mass_le Z one_pos
  obtain ⟨α, thin, μ⟩ := exists_thin (Z := Z) (lt_min (lt_min p₁ p₂) (lt_min p₃ one_pos))
  replace h₁ := h₁ α (thin.mono (by simp)); replace h₃ := h₃ 1 α (thin.mono (by simp))
  obtain ⟨m, m₁, m₂⟩ : ∃ m : ℕ, D ≤ m * mass α ∧ m * (ε * mass α) ≤ θ := ⟨⌈D / mass α⌉₊, (div_le_iff₀ μ).1 (Nat.le_ceil _), by
    nlinarith [(lt_div_iff₀ μ).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (div_pos hD μ).le))]⟩
  obtain ⟨y, near, val, fine, da, dn⟩ := ((h₂ α (thin.mono (by simp))).and <| f.val_K.and <| Curve.fine.and <| (c.eventually_dom a).and
    (c.eventually_dom (c.alg_of_const n))).exists
  obtain ⟨u, -, far⟩ := exists_spread (Z := Z) (p := fun _ => True) (.of_forall fun _ => trivial)
  have r u := fine.regular (thin.1.shift u)
  have one u : ∃ F, f.Dom F ∧ exc N (f.sec F) ≤ 2 * (ε * mass α) ∧ lenOver (y.graph (Z.shift u α)) F A ≤ 2 * (ε * mass α) := by
    obtain ⟨I, dom, t, off⟩ := Vanishing.exists_dom c.σ (r u) (c.σ.countable.union f.countable)
    have lim : Tendsto (fun j => f.sec (I j)) atTop (𝓝 (f.put _)) :=
      ((continuous_pack.comp (continuous_comap _)).tendsto _).comp (c.σ.vanLaws.tendsto dom t f.k)
    obtain ⟨j, j₁, j₂⟩ := ((Metric.tendsto_nhds.1 lim _ (mul_pos hε μ)).and (t.lenMod.eventually_le_const (mul_pos hε μ))).exists
    have o' := y.on (c.on_tr u o)
    have d₁ : f.Dom (sheaf (y (c.tr u A))) := Constants.sheavesOff_sheaf (Constants.regular_const (y.const _)) o'
    have d₂ : f.Dom (I j) := ⟨(dom j).1, off j⟩
    have d := f.Dom.sup d₁ d₂
    refine ⟨_, d, ?_, ?_⟩
    · replace val := val _ (thin.1.shift u)
      rw [← (c.tr u).exc_apply_apply (c.alg_of_const n) (Class.sup _ (f.alg_K α) a), (c.tr u).map_sup (f.alg_K α) a, c.tr_const n, f.tr_K thin.1,
        ← y.emb.exc_apply_apply dn (Class.sup _ val.1 (y.dom_tr u da)), y.emb.map_sup val.1 (y.dom_tr u da), y.map_const n, val.2] at h₁
      rw [place_left_eq_pack, dist_comm] at j₁
      grw [← sup_le (f.sec_mono d₂ d le_sup_right) (f.sec_mono d₁ d le_sup_left), f.sec_const (y.const _) o', two_mul]
      exact (excess_triangle₄ ..).trans (add_le_add h₁ ((excess_sup_right_le ..).trans ((excess_le_dist₂ ..).trans j₁.le)))
    · grw [lenOver_sup_le (r u).integrable, lenOver_comm (r u).nonneg (y.isBundle_point_apply _) b (by rw [y.emb.rk_eq (y.dom_tr _ da), c.rk_tr]),
        lenOver_eq (r u).integrable (r u).nonneg b (y.isBundle_point_apply _), near, j₂, two_mul]
  choose F dom e₁ e₂ using one
  have all (m : ℕ) : ∃ G, f.Dom G ∧ exc N (f.sec G) ≤ 2 * (m * (ε * mass α)) ∧ ∀ j < m, G ≤ F (u j) := by
    induction m with
    | zero => exact ⟨sheaf ⊤, by simp, by rw [f.sec_const (by simp) (by simp)]; simp [excess_eq_zero₂.2 le_top], by simp⟩
    | succ m ih =>
      obtain ⟨G, d, e, l⟩ := ih
      refine ⟨_, f.Dom.inf d (dom (u m)), ?_, Nat.forall_lt_succ_right.2 ⟨fun j h => inf_le_of_left_le (l j h), inf_le_right⟩⟩
      grw [f.sec_inf d (dom _), excess_inf_le₂, e, e₁]; push_cast; linarith
  obtain ⟨G, d, e, l⟩ := all m
  suffices H0 ⊥ G f.k ≤ hp p A f.k + |p| * θ by nlinarith [f.rk_sec d, rk_le_rk_add_excess N (f.sec G)]
  refine H0_le bot_le fun H _ le => ?_
  rw [height_bot, Lax.map_bot, rk_bot]
  obtain low | low := le_total (f.k : ℝ) (height H)
  · nlinarith [rk_le_one (sat H), h0_le_hp p A f.k, h0_bot_nonneg A f.k, abs_nonneg p]
  have := le_trans (Finset.card_nsmul_le_sum _ _ (mass α * exc (sat H) A - 2 * (ε * mass α)) fun j h => by
      grw [fine.integral_graph (thin.1.shift _).2.1, integral_shift, lenOver_mono (r _).integrable (le.trans (l j (Finset.mem_range.1 h))), e₂]; rfl)
    (sum_integral_mul_excess_le_height (scattered c y (thin.mono (by simp)).3 far) (fun _ => (r _).integrable) (fun _ => (r _).nonneg) (.range m) H b)
  rw [Finset.card_range, nsmul_eq_mul] at this
  have : exc (sat H) A ≤ θ := le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right m₁ (exc_nonneg (sat H) A)]) hD
  linarith [le_hp (isBundle_sat H) p A f.k, ht_sat_le H, mul_le_mul_of_nonneg_left this (abs_nonneg p)]

end Frame
end GaussianFoundations.Rules
