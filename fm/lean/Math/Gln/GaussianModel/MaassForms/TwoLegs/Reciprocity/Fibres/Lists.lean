import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.GenericTranslates

noncomputable section
namespace Maass.Legs.ReciprocityClassField.Fibres
open GaussianFoundations Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory Rules GaussianFoundations.Flow

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {A : L.Sub Unit} {ε : ℝ}

theorem H0_le_of_lenOver {J : ℕ → L.Place → ℝ} (d : Scattered J) (i : ∀ j, Integrable (J j)) (p : ∀ j, 0 ≤ᵐ[volume] J j) (s : Finset ℕ) (b : Bdl A)
    (G : L.Sheaf Unit) (w : ℝ) : H0 ⊥ G w ≤ h0 ⊥ A w + h0 A ⊤ (w - ∑ j ∈ s, ∫ v, J j v) + ∑ j ∈ s, lenOver (J j) G A := by
  refine H0_le bot_le fun H _ le => ?_
  have zeros : ∑ j ∈ s, ((∫ v, J j v) * exc (sat H) A - lenOver (J j) H A) ≤ height (H ⊔ sheaf A) - ht (sat (H ⊔ sheaf A)) := by
    refine (s.sum_congr rfl fun j _ => ?_).trans_le (sum_lenOver_le d i p s _ ⊥)
    simp [lenOver, lenMod_sheaf (p j), b, Bdl.sup (isBundle_sat H) b, exc]; ring
  have low := ht_sat_le (H ⊓ sheaf A)
  rw [Hom.map_inf, sat_sheaf b] at low
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Hom.map_sup, sat_sheaf b, exc] at zeros
  rw [height_bot, Lax.map_bot, rk_bot]
  linarith [height_sup_add_inf H (sheaf A), height_sheaf b, le_h0_bot (Bdl.inf (isBundle_sat H) b) inf_le_right w, congr(w * $(rk_sup_add_inf (sat H) A)),
    le_h0' (Bdl.sup (isBundle_sat H) b) le_sup_right le_top (w - ∑ j ∈ s, ∫ v, J j v), s.sum_le_sum fun j _ => lenOver_mono (i j) le A]

variable (f : Rules.Frame c)

def listed (A : L.Sub Unit) (β : Z → ℝ) (u : ℕ → Z) (n : ℕ) : L.Sub Unit := (Finset.range n).inf fun i => f.K (Z.shift (u i) β) ⊔ c.tr (u i) A

variable (a : c.Alg A) (o : On f.sitesᶜ A)
include a o

theorem excess_sections_listed_le (e : 0 < ε) : ∃ δ > 0, ∀ β, Thin δ 1 β → ∀ u n, exc (f.Γ A) (listed f A β u n) ≤ n * (ε * mass β) := by
  refine (f.values a o e).imp fun δ h => ⟨h.1, fun β thin u n => ?_⟩
  have const : c.C (f.Γ A) := f.factor.const_Γ A
  refine ((excess_mono₃ (Finset.le_inf fun _ _ => le_rfl) le_rfl).trans (exc_finsetInf_le_sum₂ ..)).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (h.2 β thin).trans_eq' ?_).trans (by simp))
  rw [← (c.tr (u i)).exc_apply_apply (c.alg_of_const const) (Class.sup _ (f.alg_K β) a), (c.tr _).map_sup (f.alg_K β) a, c.tr_const const, f.tr_K thin.1]

theorem rk_listed (b : Bdl A) (e : 0 < ε) : ∃ δ > 0, ∀ β, Thin δ 1 β → ∀ u, (Pairwise fun i j => 2 < dist (u i) (u j)) → ∀ n : ℕ,
    f.k * rk (listed f A β u n) ≤ h0 ⊥ A f.k + h0 A ⊤ (f.k - n * mass β) + n * (ε * mass β) := by
  obtain ⟨δ, p, h⟩ := still c a e
  refine ⟨_, lt_min p one_pos, fun β thin u far n => le_of_forall_pos_le_add fun θ pos => ?_⟩
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt pos ((f.k + 1) * n : ℝ)
  have alg : c.Alg (listed f A β u n) := Class.finsetInf _ fun _ _ => Class.sup _ (f.alg_K _) (c.alg_tr _ a)
  obtain ⟨y, near, val, fine, da, dn⟩ := ((h β (thin.mono (by simp))).and <| f.val_K.and <| Curve.fine.and <| (c.eventually_dom a).and (c.eventually_dom alg)).exists
  have r u := fine.regular (thin.1.shift u)
  have one u : ∃ F, f.Dom F ∧ exc (y (f.K (Z.shift u β) ⊔ c.tr u A)) (f.sec F) ≤ η ∧ lenOver (y.graph (Z.shift u β)) F A ≤ ε * mass β + η := by
    obtain ⟨I, dom, t, off⟩ := Vanishing.exists_dom c.σ (r u) (c.σ.countable.union f.countable)
    have lim : Tendsto (fun j => f.sec (I j)) atTop (𝓝 (f.put _)) := ((continuous_pack.comp (continuous_comap _)).tendsto _).comp (c.σ.vanLaws.tendsto dom t f.k)
    obtain ⟨j, j₁, j₂⟩ := ((Metric.tendsto_nhds.1 lim _ q).and (t.lenMod.eventually_le_const q)).exists
    have o' := y.on (c.on_tr u o)
    have d₁ : f.Dom (sheaf (y (c.tr u A))) := Constants.sheavesOff_sheaf (Constants.regular_const (y.const _)) o'
    have d₂ : f.Dom (I j) := ⟨(dom j).1, off j⟩
    have d := f.Dom.sup d₁ d₂
    refine ⟨_, d, ?_, ?_⟩
    · replace val := val _ (thin.1.shift u)
      rw [Frame.place_left_eq_pack, dist_comm] at j₁
      grw [y.emb.map_sup val.1 (y.dom_tr u da), val.2, ← sup_le (f.sec_mono d₂ d le_sup_right) (f.sec_mono d₁ d le_sup_left), f.sec_const (y.const _) o']
      exact (excess_sup_right_le ..).trans ((excess_le_dist₂ ..).trans j₁.le)
    · grw [lenOver_sup_le (r u).integrable, lenOver_comm (r u).nonneg (y.isBundle_point_apply _) b (by rw [y.emb.rk_eq (y.dom_tr _ da), c.rk_tr]),
        lenOver_eq (r u).integrable (r u).nonneg b (y.isBundle_point_apply _), near, j₂]
  choose F dom e₁ e₂ using one
  have all m (l : m ≤ n) : ∃ G, f.Dom G ∧ exc (y (listed f A β u n)) (f.sec G) ≤ m * η ∧ ∀ j < m, G ≤ F (u j) := by
    induction m with
    | zero => exact ⟨sheaf ⊤, by simp, by rw [f.sec_const (by simp) (by simp)]; simp [excess_eq_zero₂.2 le_top], by simp⟩
    | succ m ih =>
      obtain ⟨G, d, e, le⟩ := ih (by omega)
      refine ⟨_, f.Dom.inf d (dom (u m)), ?_, Nat.forall_lt_succ_right.2 ⟨fun j h => inf_le_of_left_le (le j h), inf_le_right⟩⟩
      have := (excess_mono₃ (y.emb.mono dn (Class.sup _ (val _ (thin.1.shift _)).1 (y.dom_tr _ da)) (Finset.inf_le (Finset.mem_range.2 l))) le_rfl).trans (e₁ (u m))
      grw [f.sec_inf d (dom _), excess_inf_le₂, e]; push_cast; linarith
  obtain ⟨G, d, close, le⟩ := all n le_rfl
  have H := H0_le_of_lenOver (scattered c y (thin.mono (min_le_right ..)).3 far) (fun _ => (r _).integrable) (fun _ => (r _).nonneg) (.range n) b G f.k
  have len := Finset.sum_le_card_nsmul _ _ _ fun j m => (lenOver_mono (r (u j)).integrable (le j (Finset.mem_range.1 m)) A).trans (e₂ _)
  simp only [fun u => (fine.integral_graph (thin.1.shift u).2.1).trans (mass_shift u), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at H len
  rw [← y.emb.rk_eq dn]
  nlinarith [f.rk_sec d, rk_le_rk_add_excess (y (listed f A β u n)) (f.sec G), f.pos]

theorem dist_listed (b : Bdl A) (e : 0 < ε) : ∃ δ > 0, ∀ β, Thin δ 1 β → 0 < mass β → ∀ u, (Pairwise fun i j => 2 < dist (u i) (u j)) →
    ∃ n, dist (f.Γ A) (listed f A β u n) < ε := by
  have k := f.pos
  obtain ⟨B, pos, big⟩ := ((eventually_gt_atTop 0).and (eventually_forall_ge_atTop.2 (((tendsto_h0 (Y' := A) ⟨b, Bdl.top, le_top⟩).comp
    (tendsto_atBot_add_const_left _ (f.k : ℝ) tendsto_neg_atTop_atBot)).eventually_le_const (mul_pos k (half_pos e))))).exists
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (half_pos e) (3 * (B + 1))
  obtain ⟨δ₁, p₁, h₁⟩ := excess_sections_listed_le f a o q
  obtain ⟨δ₂, p₂, h₂⟩ := rk_listed f a o b (mul_pos k q)
  obtain ⟨δ₃, p₃, h₃⟩ := Thin.mass_le Z one_pos
  refine ⟨_, lt_min p₁ (lt_min p₂ p₃), fun β thin μ u far => ?_⟩
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, B ≤ n * mass β ∧ n * mass β ≤ B + 1 := ⟨⌈B / mass β⌉₊, (div_le_iff₀ μ).1 (Nat.le_ceil _), by
    linarith [(lt_div_iff₀ μ).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (div_pos pos μ).le)), h₃ 1 β (thin.mono (by simp))]⟩
  have : rk (listed f A β u n) ≤ rk (f.Γ A) + ε / 2 + n * (η * mass β) := le_of_mul_le_mul_left (by
    linarith [h₂ β (thin.mono (by simp)) u far n, show h0 A ⊤ (f.k - n * mass β) ≤ _ from big _ lo,
      show f.k * rk (f.Γ A) = h0 ⊥ A f.k from f.factor.rk_Γ A ⟨c.reg_of_alg a, o⟩]) k
  exact ⟨n, by rw [dist_eq_two_mul_excess]; nlinarith [h₁ β (thin.mono (by simp)) u n]⟩

end Maass.Legs.ReciprocityClassField.Fibres
