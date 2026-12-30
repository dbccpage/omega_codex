import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.CurveMultiples
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.CompleteSystemModule
import Gln.GaussianModel.RankTwo.Heights.Frames.Links.NearlyAgreeingLattices
import Gln.GaussianModel.RankTwo.Heights.Poles.Defs
import Gln.GaussianModel.RankTwo.Heights.Exponents.Defs

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Limit

namespace Limit
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} [w.IsMean] {X Y : Space K P} {g N B : K.Sub Unit} {h ζ : ℝ}

theorem len_of_expProb {e} (l : g ≤ N) (m : e ∈ Set.Icc (-h) h) (p : 0 ≤ ζ) :
    letI c := exc N B * (ζ + 2 * h * (1 - (expProb (lat N ⊔ sub B) (lat g) (e + ζ) - expProb (lat N ⊔ sub B) (lat g) (e - ζ))))
    len (lat g) (twist e (lat N) ⊔ sub B) ≤ c ∧ len (twist e (lat N)) (lat g ⊔ twist (h + e) (lat N) ⊔ sub B) ≤ c := by
  have h0 : 0 ≤ h := by linarith [m.1, m.2]
  have r0 := exc_nonneg N B
  have a := mul_nonneg (mul_nonneg r0 h0) (expProb_nonneg (lat N ⊔ sub B) (lat g) (e - ζ))
  have b := mul_le_of_le_one_right (mul_nonneg r0 h0) (expProb_le_one (lat N ⊔ sub B) (lat g) (e + ζ))
  constructor
  · have i := intervalIntegral.integral_mono_on (show -(h + ζ) ≤ e - ζ by linarith [m.1]) ((monotone_expProb (lat N ⊔ sub B) (lat g)).intervalIntegrable (μ := MeasureTheory.volume))
      intervalIntegrable_const fun _ t => monotone_expProb _ _ t.2
    have x := (len_twist_eq_intervalIntegral ((le_sup_of_le_left (lat_mono l)).trans (le_twist _ (neg_nonpos.2 (add_nonneg h0 p)))) (by linarith [m.1])).trans_le (mul_le_mul_of_nonneg_left i (fibreRank_nonneg _))
    have y := len_target_le_add (lat g) (lat N) B (e - ζ) e (lat_mono l).within
    simp [p] at x y
    linarith [mul_le_mul_of_nonneg_left (excess_mono₃ l (le_refl B)) p, mul_le_mul_of_nonneg_right m.2 (mul_nonneg r0 (expProb_nonneg (lat N ⊔ sub B) (lat g) (e - ζ)))]
  · have k := Nearly.of_gens (twist (ζ + e) (lat N ⊔ sub B)) (lat g)
    rw [gens_twist_eq, ← twist_twist, lat_sup_sub, add_comm] at k
    refine ((((k.of_twist_left p).of_le_left ((twist e).mono le_sup_left)).trans_le (sup_le_sup le_sup_left (by simp))).lenLe (θ := h) (r := exc N B) le_rfl
      (by rw [twist_twist]; order) ?_).le.trans (by linarith)
    simpa [twist_zero] using (((Nearly.nearly_zero_excess N B).of_le_left (twist_le_sub.2 (lat_le_sub N))).trans_le le_sup_right).gens_le

theorem embeds_mul {e : P → ℝ} (x : X.Valid) (y : Y.Valid) (d : Disjoint X.sites Y.sites) (o : On Y.sites g) (l : g ≤ Y.source) (r : rk g = Y.rank) (m : ∀ z, e z ∈ Set.Icc (-h) h)
    (p : 0 ≤ ζ) (h0 : 0 ≤ h) (k : 1 - ζ ≤ w fun z => expProb (Y.lat ⊔ sub (Y.kernel z)) (lat g) (e z + ζ) - expProb (Y.lat ⊔ sub (Y.kernel z)) (lat g) (e z - ζ)) :
    Embeds w (X * .const Y.sites g) (X * Y) e h (X.rank * Y.rank * (ζ + 2 * h * ζ)) := by
  have be := Bdd.of_mem m
  have bd (t : P → ℝ) : Bdd fun z => expProb (Y.lat ⊔ sub (Y.kernel z)) (lat g) (t z) := .of_mem fun _ => ⟨expProb_nonneg .., expProb_le_one ..⟩
  have mean {f} (b : Bdd f) (c : ∀ z, f z ≤ X.rank * (exc Y.source (Y.kernel z) * (ζ + 2 * h * (1 -
      (expProb (Y.lat ⊔ sub (Y.kernel z)) (lat g) (e z + ζ) - expProb (Y.lat ⊔ sub (Y.kernel z)) (lat g) (e z - ζ)))))) : w f ≤ X.rank * Y.rank * (ζ + 2 * h * ζ) := by
    simp only [y.rank_eq, ← mul_assoc] at c
    have := bd (e · + ζ); have := bd (e · - ζ); have := x.rank_pos; have := y.rank_pos
    refine (w.mono c).trans ?_
    rw [w.const_mul, w.map_add, w.const_mul, w.map_sub]; simp only [w.const, Weight.IsMean.mass_eq, one_mul]; gcongr; linarith
  have og := On.compl o d; have oY := On.compl y.source_on d
  have e₁ := x.lat_mul_lat (N := .const Y.sites g) og; have e₂ := x.lat_mul_lat oY
  have i := lat_mono l
  refine ⟨inf_le_inf_left _ l, by simp, by simp [r], m, mean (bdd_len _ _ (.vanish be (lat_mono (inf_le_inf_left _ l)).within)) fun z => ?_, mean (bdd_len_twist ..) fun z => ?_⟩
  · rw [Space.vanish, vanish, e₁, e₂, ← mul_twist]
    exact (x.len_lat_mul z (within_twist_iff.2 i.within) (by simpa) (by simpa) (On.compl (y.kernel_on z) d)).trans_le (mul_le_mul_of_nonneg_left (len_of_expProb l (m z) p).1 x.rank_pos.le)
  · rw [Space.vanish, vanish, e₁, e₂, ← mul_twist, ← mul_twist, ← sup_assoc, ← mul_sup_eq ⟨_, x.lies, by simpa⟩ ⟨_, x.lies, by simpa⟩]
    exact (x.len_lat_mul z (by within) (by simpa) (Class.sup _ (by simpa) (by simpa)) (On.compl (y.kernel_on z) d)).trans_le
      (mul_le_mul_of_nonneg_left (len_of_expProb l (m z) p).2 x.rank_pos.le)

end Limit

namespace Legs
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {T U : Set Site} {N B : E.Sub Unit} {A : (Fun E).Sub Unit} {ρ κ μ μ' c c' η L : ℝ}

theorem Presents.exists_relations (h : 𝓛.Presents N B A ρ κ μ c η) (l : B ≤ N) (κ0 : 0 < κ) (μ₁ : 1 ≤ μ) :
    ∃ R ≤ N, (∀ T, On T N → On T A → On T R) ∧ exc N R ≤ (μ + η) * κ * ρ ∧ exc (Fun.const E R) A ≤ 2 * η * ρ := by
  have m := isMinimiser (A := A) (const_mem S j N) (show 0 ≤ 2 * μ * κ by positivity)
  obtain ⟨R, -, e⟩ := (surface_const S j).le m.mem
  have a := h.le_hull.trans (rawHull_le (by positivity) (const_mem S j R))
  have b := m.eq ▸ h.hull_le
  rw [← e] at m b
  rw [Emb.excess_hom_eq] at a b
  have := mul_le_mul_of_nonneg_right μ₁ (mul_nonneg κ0.le (exc_nonneg (Fun.const E R) A))
  exact ⟨R, by simpa using m.le, fun T n a => (Fun.const E).on_iff.1 (e ▸ on_minimiser m.nonneg ((Fun.const E).on n) a),
    by linarith [mul_nonneg κ0.le (exc_nonneg (Fun.const E R) A)], le_of_mul_le_mul_left (by linarith [excess_mono₃ l (le_refl R)]) κ0⟩

theorem Presents.full {R} (h : 𝓛.Presents N B A ρ κ μ c η) (l : B ≤ N) (e : exc (Fun.const E N) A = ρ) (κ0 : 0 < κ) (hμ : μ ∈ Set.Icc 1 L) (η0 : 0 < η)
    (a : exc N R ≤ (μ + η) * κ * ρ) (b : exc (Fun.const E R) A ≤ 5 * η * ρ) :
    𝓛.Likely η fun u => ∀ X, 𝓛.Copy u N A X → Full 𝓛.Q.w X (𝓛.emb u B) (𝓛.emb u R) η (μ * κ) (5 * L * (η * κ * ρ)) := h.balanced.mono fun u k X x => by
  have r := x.rank.trans e
  have ρ0 := r ▸ x.valid.rank_pos
  have μ0 := one_pos.trans_le hμ.1
  have p : 0 < η * κ * ρ := by positivity
  have := mul_le_mul_of_nonneg_right hμ.1 p.le; have := mul_le_mul_of_nonneg_right hμ.2 p.le
  refine ⟨x.valid, η0, by positivity, x.source ▸ (𝓛.emb u).mono l, (le_div_iff₀' η0).1 (le_trans (by rw [r]; linarith) (x.source ▸ k _ x.values)), ?_, ?_⟩
  · rw [x.source, Emb.excess_hom_eq, r]; linarith
  · rw [x.values.share_emb Huge.w_mem]; linarith [mul_le_mul_of_nonneg_left b (mul_pos μ0 κ0).le]

theorem exists_divisor (σ : 𝓛.Section) (h : 𝓛.Presents (N ⊓ σ.g) (B ⊓ σ.g) A ρ κ μ c' η) (h' : 𝓛.Presents (N ⊓ σ.N) (B ⊓ σ.N) (A ⊔ σ.A) ρ κ μ' c η) (n : 𝓛.neutral B) (l : B ≤ N)
    (e : exc (Fun.const E (N ⊓ σ.g)) A = ρ) (e' : exc (Fun.const E (N ⊓ σ.N)) (A ⊔ σ.A) = ρ) (cT : T.Countable) (cU : U.Countable) (dU : Disjoint T U)
    (oB : On U B) (oN : On U σ.N) (og : On U σ.g) (oA : On U (A ⊔ σ.A)) (κ0 : 0 < κ) (hμ : μ ∈ Set.Icc 1 L) (hμ' : μ' ∈ Set.Icc 1 L) (η0 : 0 < η) :
    ∃ D, 𝓛.family.IsBoundedRelationImage (c * κ * ρ) Tᶜ D ∧ (∀ u, D u ≤ sub (𝓛.emb u (N ⊓ σ.g))) ∧
      𝓛.Likely (η + η) fun u => ∀ X Y, 𝓛.Copy u N A X → 𝓛.Copy u σ.N σ.A Y → Disjoint X.sites Y.sites → On Y.sites σ.g → On X.sites A →
        letI X := X * .const Y.sites (𝓛.emb u σ.g)
        ∀ {f t H d Λ ζ D₀}, σ.HasExponent 𝓛.toHuge u f ζ → (∀ x, t - f x ∈ Set.Icc 0 H) → t ∈ Set.Icc 1 H →
          Deep 𝓛.Q.w (X.vanish fun z => t - f (𝓛.Q.plane z)) Λ (8 * (κ * ρ)) X.lat D₀ →
          D₀ ≤ X.lat → X.lat ≲ D₀ → 0 ≤ ζ ∧ Λ * H * ζ ≤ κ → d ∈ Set.Icc η 1 → L * κ ≤ Λ → Λ * H * η ≤ κ →
          ∃ R ≤ X.source, On X.sites R ∧ 𝓛.γ.share X.kernel R ≤ 2 * η * X.rank ∧
            Nearly (2 * d) (144 * (κ * ρ / d)) (twist t (D u)) (D₀ ⊔ sub R) ∧ Nearly (2 * d) (144 * (κ * ρ / d)) D₀ (twist t (D u) ⊔ sub R) := by
  have ρ0 := e ▸ exc_nonneg ..
  have ηρ := mul_nonneg η0.le ρ0
  obtain ⟨Q, lQ, oQ, cQ, q₁, q₂⟩ : ∃ Q ≤ B ⊓ σ.N, On Tᶜ Q ∧ 𝓛.BothSizesLeCost (c * κ * ρ) Q ∧ exc (B ⊓ σ.N) Q ≤ (μ' + η) * κ * ρ ∧ exc (Fun.const E Q) (A ⊔ σ.A) ≤ η * ρ := by
    obtain ⟨Q, l, c, q⟩ := h'.relations
    obtain ⟨g, W, f, -, -, d, o⟩ := exists_perm_fresh cU cT Q
    rw [← On.fixed (Class.inf _ oB oN) f, ← On.fixed oA f]
    exact ⟨_, (perm g).mono l, On.compl o (dU.union_right d), c.perm g, by rwa [SitedFieldEmbedding.map_perm, Emb.excess_hom_eq, Emb.excess_hom_eq]⟩
  obtain ⟨R, lR, oR, r₁, r₂⟩ := h.exists_relations (inf_le_inf_right _ l) κ0 hμ.1
  obtain ⟨R', -, -, s₁, s₂⟩ := h'.exists_relations (inf_le_inf_right _ l) κ0 hμ'.1
  replace s₂ : exc (Fun.const E (R' ⊔ Q ⊔ R)) (A ⊔ σ.A) ≤ 5 * η * ρ := by
    simp only [Hom.map_sup]; grw [excess_sup_le₂, excess_sup_le₂]; linarith [excess_mono₃ (le_refl (Fun.const E R)) (le_sup_left (a := A) (b := σ.A))]
  refine ⟨_, ((𝓛.family.relationLattice_sub_emb (.neutral (𝓛.neutral.inf n σ.neutral)) (On.compl (Class.inf _ oB og) dU)).inf
    ((𝓛.family.relationLattice_lat_emb (.neutral (𝓛.neutral.inf n σ.source)) (On.compl (Class.inf _ oB oN) dU)).sup (𝓛.family.relationLattice_sub_emb cQ oQ))).mono (by simp) le_rfl,
    fun u => inf_le_of_left_le (sub.mono ((𝓛.emb u).mono (inf_le_inf_right _ l))), ((h.full (inf_le_inf_right _ l) e κ0 hμ η0 r₁ (by linarith)).and
      (h'.full (inf_le_inf_right _ l) e' κ0 hμ' η0 ((excess_mono₃ le_rfl (le_sup_of_le_left le_sup_left)).trans s₁) s₂)).mono ?_⟩
  intro u ⟨f₁, f₂⟩ X Y x y dXY og oA f t H d Λ ζ D₀ ex mem ht deep lD wD hζ hd lΛ small
  have H₁ := ht.1.trans ht.2
  have rg : rk (𝓛.emb u σ.g) = Y.rank := by rw [y.rank, Emb.rk_eq, σ.rank]
  have x₁ : 𝓛.Copy u (N ⊓ σ.g) A (X * .const Y.sites (𝓛.emb u σ.g)) :=
    sup_bot_eq A ▸ x.mul ⟨(Space.isConst_const y.valid.countable ((𝓛.emb u).on og) (rg ▸ y.valid.rank_pos)).1, rfl, .bot⟩ dXY
  have x₂ := x.mul y dXY
  have rank : X.rank * Y.rank = ρ := x₂.rank.trans e'
  have d0 := η0.trans_le hd.1
  have L₁ := hμ.1.trans hμ.2
  have Λ0 : 0 < Λ := lΛ.trans_lt' (by positivity)
  have κρ := mul_nonneg κ0.le ρ0
  replace small := mul_le_mul_of_nonneg_right small ρ0
  have k := (embeds_mul x.valid y.valid dXY ((𝓛.emb u).on og) (y.source ▸ (𝓛.emb u).mono σ.le) rg (h := H) (e := fun z => f (𝓛.Q.plane z)) (fun z => by have := mem (𝓛.Q.plane z); constructor <;> linarith [this.1, this.2, ht.1, ht.2]) hζ.1 (by positivity)
    (by rw [Space.lat, y.source]; exact ex _ y.values)).divide (Q := 𝓛.emb u Q) (fun _ => mem _) ht.2 (f₁ _ x₁) (f₂ _ x₂) hd.1 deep lD wD ((𝓛.emb u).mono (inf_le_inf_left _ σ.le)) ((𝓛.emb u).mono le_sup_right)
    (le_inf ((𝓛.emb u).mono lQ) ((𝓛.emb u).mono (le_sup_of_le_left le_sup_right)))
    (by rw [Emb.excess_hom_eq, Space.mul_rank, rank]; linarith [mul_le_mul_of_nonneg_right L₁ (mul_nonneg η0.le κρ), mul_nonneg η0.le κρ]) (hd.2.trans ht.1) (by grw [hμ.2, lΛ]) (by grw [hμ'.2, lΛ])
    (by rw [rank]; linarith [mul_le_mul_of_nonneg_right hζ.2 ρ0, mul_le_mul_of_nonneg_right H₁ (mul_nonneg Λ0.le (mul_nonneg hζ.1 ρ0))])
    (by rw [x₂.values.share_emb Huge.w_mem]; grw [s₂]; linarith)
    (by linarith [mul_le_mul_of_nonneg_right lΛ (mul_nonneg (zero_le_one.trans H₁) ηρ)])
  rw [mul_div_assoc] at k
  exact ⟨𝓛.emb u R, x₁.source ▸ (𝓛.emb u).mono lR, (𝓛.emb u).on (oR _ ((𝓛.emb u).on_iff.1 (x₁.source ▸ x₁.valid.source_on)) (On.inl oA)),
    by rwa [x₁.values.share_emb Huge.γ_mem, x₁.rank, e], k.1.mono le_rfl (by linarith [div_nonneg κρ d0.le]), k.2.mono⟩

end Legs
end RankTwoForms.Heights
