import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.MixedLengths
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Filtration

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Square
open QuaternionForms hiding red ulim len
open scoped ENNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {A : Set (Label n)} {θ δ a t t₀ t₁ μ ε : ℝ} {D : ℝ × ℝ} {B F : Finset S.R}

namespace Fibre
variable (K : Fibre S) {X Y : Submodule K.Λ K.Amb} {𝔞 : ℝ × ℝ → Set S.R}

variable {K}

theorem IsFlat.transfer (flat : K.IsFlat) {D' : ℝ × ℝ} {c : ℝ} (f : ↑F ⊆ (S.sec D : Set S.R)) (b : ↑B ⊆ (S.sec D' : Set S.R)) (sub : ∀ D, 𝔞 D ⊆ S.sec D)
    (h : K.G (K.mul F (K.mul B (K.Γ (t - (D + D').1)))) (K.span 𝔞 t) < .ofReal c) : ∃ E : Finset ((ℝ × ℝ) × S.R), (∀ e ∈ E, e.2 ∈ 𝔞 e.1) ∧
      ∀ᶠ t' : ℝ in atTop, S.G (⨆ f ∈ F, ⨆ x ∈ B, S.im (f * x) ((t, t') - (D + D'))) (⨆ e ∈ E, S.im e.2 ((t, t') - e.1)) ≤ .ofReal (c * t' ^ S.d) := by
  classical
  obtain ⟨E, small⟩ := K.exists_finset (Y := ⊥) (Z := fun e : {e : (ℝ × ℝ) × S.R // e.2 ∈ 𝔞 e.1} => (K.Γ (t - e.1.1.1)).map (K.act e.1.2)) (K.span_le sub t)
    (K.G.eq_zero (le_sup_of_le_left (iSup_le fun D => iSup₂_le fun f m => le_iSup_of_le ⟨(D, f), m⟩ le_rfl))) (tsub_pos_of_lt h)
  have mem : ∀ e ∈ E.image Subtype.val, e.2 ∈ 𝔞 e.1 := Finset.forall_mem_image.2 fun e _ => e.2
  have lim := flat.tendsto (X := F.biUnion fun f => B.image fun x => (D + D', f * x)) t (by
    simp only [Finset.mem_biUnion, Finset.mem_image]; rintro _ ⟨_, x, _, y, rfl⟩; exact S.mul_mem (f x) (b y)) fun e m => sub _ (mem e m)
  refine ⟨_, mem, ((lim.eventually_lt_const (u := c) (ENNReal.toReal_lt_of_lt_ofReal ?_)).and (eventually_gt_atTop 0)).mono fun t' ⟨l, p⟩ => ?_⟩
  · simpa only [Finset.iSup_biUnion, Finset.iSup_finset_image, mul, Submodule.map_iSup, ← map_mul, sup_bot_eq, Finset.mem_coe]
      using (K.G.triangle ..).trans_lt (lt_tsub_iff_left.1 small)
  · refine (ENNReal.le_ofReal_iff_toReal_le (Square.ne_top (iSup₂_le fun _ x => iSup₂_le fun _ y => im_le (S.mul_mem (f x) (b y)) _))
      (mul_nonneg (ENNReal.ofReal_pos.1 h.pos).le (by positivity))).2 ?_
    simpa only [Finset.iSup_biUnion, Finset.iSup_finset_image, Finset.mem_coe] using (div_le_iff₀ (by positivity)).1 l.le

namespace Large
variable (h : K.Large A μ t₀ t₁) (swaps : S.HasSwaps)
include h

include swaps

theorem lower (sub : ↑B ⊆ (S.sec D : Set S.R)) (slight : S.IsSlight A δ ε B) (one : δ ≤ 1) (apart : ∀ f ∈ F, ∀ x ∈ B, f ⫫ x) (l : t₀ ≤ t)  (p : 0 ≤ a)
    {E₀ : ℝ × ℝ} (low : E₀.1 < t) {η} (pos : 0 < η) : ∃ E ≥ E₀, E.1 < t ∧ ∃ B' : Finset S.R, ↑B' ⊆ (S.sec E : Set S.R) ∧ S.IsSlight A δ ε B' ∧
      (∀ f ∈ F, ∀ x ∈ B', f ⫫ x) ∧ K.G (K.mul B (K.Γ (a + t - D.1))) ((K.mul B' (K.Γ (t - E.1))).map (K.act (S.theta (a, 0))) ⊔ K.ideal A (a + t)) ≤ η := by
  classical
  obtain ⟨b, poly, near, row⟩ := slight
  obtain ⟨_, -, lt₀, onto⟩ := h.onto
  let 𝔟 (E) := {z | z ∈ S.sec E ∧ ∃ q ∈ S.poly, S.Nearly A δ 0 (z - b * q)}
  obtain ⟨E, lt, small⟩ := h.flat.exists_degree (𝔞 := 𝔟) (fun _ _ => And.left) (fun _ _ z ⟨m, q, p, k⟩ s x =>
    ⟨S.mul_mem m x, _, S.poly.mul_mem p (S.poly_mem x), by simpa only [sub_mul, mul_assoc] using k.mul_right (S.poly_mem x)⟩) t (ENNReal.half_pos pos.ne')
  replace small := small (E ⊔ E₀) le_sup_left (max_lt lt low)
  refine ⟨E ⊔ E₀, le_sup_right, max_lt lt low, ?_⟩
  generalize E ⊔ E₀ = E at small
  obtain ⟨B', fin⟩ := K.exists_finset (Y := ⊥) (Z := fun z : 𝔟 E => (K.Γ (t - E.1)).map (K.act z)) (K.mul_le (F := 𝔟 E) (fun _ => And.left) (t - E.1))
    (K.G.eq_zero (le_sup_of_le_left iSup_subtype'.le)) (ENNReal.half_pos pos.ne')
  have main : K.G (K.mul B (K.Γ (a + t - D.1))) ((⨆ z ∈ B', (K.Γ (t - E.1)).map (K.act z)).map (K.act (S.theta (a, 0))) ⊔ K.ideal A (a + t)) ≤ 0 + (η + 0) := by
    refine (K.G.triangle _ ((K.span 𝔟 t).map (K.act (S.theta (a, 0))) ⊔ K.ideal A (a + t)) _).trans (add_le_add (le_of_eq ?_) ((K.G.sup_sup ..).trans (add_le_add
      ((K.G.map_le ..).trans (by simpa using (K.G.triangle ..).trans (add_le_add small.le fin.le))) (by simp))))
    refine K.G.iSup_eq_zero.2 fun x => K.G.iSup_eq_zero.2 fun m => 
      K.G.zero_trans (h.flat.lower_of_onto (fun _ => le_rfl) onto (sub m) (lt₀.trans_le l) p) (K.G.eq_zero (sup_le_sup_right (Submodule.map_mono ?_) _))
    obtain ⟨q, pq, k⟩ := row x m
    exact K.span_mono (𝔟 := 𝔟) fun _ _ z ⟨m, r, pr, j⟩ => ⟨m, _, S.poly.mul_mem pq pr, by simpa [sub_mul, mul_assoc] using (j.mono one le_rfl).add (k.mul_right pr)⟩
  obtain ⟨γ, fix, fresh⟩ := Apart.exists_copy (x := fun x : B => x.1) (z := fun f : F => f.1)
    (pi_apart.2 fun x => .symm (pi_apart.2 fun f => apart _ f.2 _ x.2)) fun z : B' => z.1.1
  obtain ⟨c, mc, c', mc', inv, swap⟩ := swaps γ (B ∪ B'.image Subtype.val)
  have same (t) : (K.Γ t).map (K.act c) = K.Γ t := le_antisymm (by simpa using K.map_le mc t) fun ξ m =>
    ⟨c' • ξ, by simpa using K.smul_mem mc' m, by simp [← mul_smul, inv]⟩
  have move {z} (m : z ∈ B ∪ B'.image Subtype.val) (t) : ((K.Γ t).map (K.act z)).map (K.act c) = (K.Γ t).map (K.act (γ • z)) := by rw [← map_mul, swap z m, map_mul, same]
  refine ⟨B'.image (γ • ·.1), Finset.forall_mem_image.2 fun z _ => S.copy_mem γ z.2.1, ⟨_, Pair.copy_poly γ poly, near.copy γ, Finset.forall_mem_image.2 fun ⟨z, _, q, p, k⟩ _ =>
    ⟨_, Pair.copy_poly γ p, by simpa only [smul_sub, smul_mul'] using k.copy γ⟩⟩,
    fun f m => Finset.forall_mem_image.2 fun z k => (fresh.apply ⟨z, k⟩).symm.apply ⟨f, m⟩, (K.G.mono ?_ ?_).trans ((K.G.map_le (K.act c) ..).trans (main.trans (by simp)))⟩
  · exact iSup₂_le fun x m => (Submodule.map_mono (K.le_mul m)).trans' (by rw [move (Finset.mem_union_left _ m), show γ • x = x from congrFun fix ⟨x, m⟩])
  · rw [Submodule.map_sup, ← map_mul, ← (theta_comm ..).eq, map_mul]
    refine sup_le_sup (Submodule.map_mono ?_) (by simpa using K.map_ideal (A := A) mc (a + t))
    simp only [Submodule.map_iSup]
    exact iSup₂_le fun z m => (move (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)) _).trans_le (K.le_mul (Finset.mem_image_of_mem (γ • ·.1) m))

theorem reduced : ∃ T₀ : ℝ, ∀ ε > (0 : ℝ), ∃ ε' > 0, ∀ T ≥ T₀, ∀ δ > (0 : ℝ), ∀ θ ≥ (0 : ℝ), θ + δ ≤ 1 → ∀ (D : ℝ × ℝ) (B F : Finset S.R), ↑B ⊆ (S.sec D : Set S.R) →
    S.IsSlight A δ ε' B → ↑F ⊆ S.eqns A θ (θ • (t₁, T)) → (∀ f ∈ F, ∀ x ∈ B, f ⫫ x) → ∀ a ≥ (0 : ℝ), K.G (K.mul F (K.mul B (K.Γ (a + 2 * t₁ - (θ • (t₁, T) + D).1))))
      ((K.mul (S.eqns A θ (θ • (t₁, T))) (K.span (S.eqns A δ) (2 * t₁ - θ * t₁))).map (K.act (S.theta (a, 0))) ⊔ K.ideal A (a + 2 * t₁)) ≤ .ofReal (ε * δ) := by
  have q := h.pos₁
  obtain ⟨C, pC, lip⟩ := h.lipschitz
  refine (eventually_atTop.1 (lip.and ((h.near one_pos).and h.nonzero))).imp fun T₀ large ε p => ?_
  obtain ⟨w, pw, half, small⟩ : ∃ w > (0 : ℝ), w < 1 / 2 ∧ (K.len (K.Γ (2 * t₁)) * (2 * C + 1) + 1) * w < ε :=
    ((eventually_lt_nhds one_half_pos).and ((Continuous.tendsto (by fun_prop) 0).eventually_lt_const (by simpa))).exists_gt
  refine ⟨_, Real.exp_pos (-(2 / w) - 1), fun T lT δ pδ θ pθ one D B F sub slight gens apart a pa => ?_⟩
  obtain ⟨lip, near, ne⟩ := large T lT
  have pδ' : 0 < (1 - w) * δ := mul_pos (by linarith) pδ
  have pwδ := mul_pos pw pδ
  have lim := h.tendsto_both (θ := θ) (D := θ • (t₁, T)) (t := 2 * t₁) pδ (by dsimp; nlinarith)
  have lim' := h.tendsto_both (θ := θ) (D := θ • (t₁, T)) (t := 2 * t₁) pδ' (by dsimp; nlinarith)
  replace lip := lip θ pθ _ pδ'.le (by linarith) (2 * w * δ) ⟨by positivity, by nlinarith⟩
  rw [show 1 / 2 * (2 * w * δ) + (1 - w) * δ = δ by ring] at lip
  replace lip := le_of_tendsto (lim'.sub lim) ((eventually_ge_atTop T).mono lip)
  obtain ⟨T', close, le⟩ := ((lim.eventually_const_le (sub_lt_self _ pwδ)).and (eventually_ge_atTop T)).exists
  obtain ⟨E, big, lt, B', sub', ⟨b, poly, nearly, row⟩, apart', low⟩ := h.lower swaps (t := 2 * t₁ - θ * t₁) (E₀ := δ • (t₁, T')) sub slight (by linarith) apart
    (by nlinarith [h.le]) pa (by dsimp; nlinarith) (ENNReal.div_pos (ENNReal.ofReal_pos.2 pwδ).ne' (ENNReal.natCast_ne_top F.card))
  have key := h.volumes.bogomolov (t := 2 * t₁) (δ := δ) pθ pδ' (by linarith) (by dsimp; linarith) gens sub' apart' fun _ _ =>
    nearly_combos pw pδ poly nearly fun x m => m.elim (row x) fun m => ⟨0, zero_mem _, by simpa using m.2⟩
  have x₁ := K.len_mono (K.both_le (A := A) (θ := θ) (D := θ • (t₁, T)) (δ := δ) (t := 2 * t₁)) (K.mul_zero (h.flat.part big lt) _)
  have x₂ := K.len_mono (K.both_le (A := A) (θ := θ) (D := θ • (t₁, T)) (δ := δ) (t := 2 * t₁)) (K.mul_zero (h.flat.part (D := δ • (t₁, T)) (big.trans' (by gcongr)) lt) _)
  have x₃ := K.len_mono (Z := K.both A θ (θ • (t₁, T)) ((1 - w) * δ) E (2 * t₁)) (K.eqns_le (K.span_le (𝔞 := S.eqns A ((1 - w) * δ)) (fun _ _ => And.left) _))
    (K.G.eq_zero (K.mul_mono le_rfl (le_iSup_of_le E le_rfl)))
  have x₄ : 1 ≤ K.len (K.both A θ (θ • (t₁, T)) δ E (2 * t₁)) := le_trans (by
    linarith [near (θ + δ) ⟨by positivity, one⟩, h.big, mul_le_of_le_one_right (h.eq ▸ ENNReal.toReal_nonneg : 0 ≤ μ) (pow_le_one₀ (n := S.d) (by positivity) one)])
    ((h.volumes.self ne pθ pδ.le (by dsimp; nlinarith)).ge.trans x₂)
  have pV := K.len_nonneg (X := K.Γ (2 * t₁))
  replace key := ((le_mul_of_one_le_right ENNReal.toReal_nonneg x₄).trans key).trans (mul_le_mul_of_nonneg_left (c := (2 * C + 1) * (w * δ)) (by linarith [close.trans x₁]) pV)
  rw [← ENNReal.le_ofReal_iff_toReal_le (K.ne_top ((K.mul_mono le_rfl (K.mul_le sub' _)).trans (K.mul_le (fun _ m => (gens m).1) _))) (by positivity)] at key
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (show w * δ + K.len (K.Γ (2 * t₁)) * ((2 * C + 1) * (w * δ)) ≤ _ by nlinarith))
  rw [ENNReal.ofReal_add pwδ.le (by positivity)]
  refine (K.G.triangle _ ((K.mul F (K.mul B' (K.Γ (2 * t₁ - θ * t₁ - E.1)))).map (K.act (S.theta (a, 0))) ⊔ K.ideal A (a + 2 * t₁)) _).trans (add_le_add ?_ ?_)
  · rw [show a + 2 * t₁ - (θ • (t₁, T) + D).1 = a + (2 * t₁ - θ * t₁) - D.1 by dsimp; ring]
    refine (K.G.mono_left (Finset.sup_eq_iSup F _).ge).trans ((K.G.finsetSup_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun f m =>
      (K.G.anti_right ?_).trans ((K.G.map_le ..).trans low)).trans ((nsmul_eq_mul ..).trans_le ENNReal.mul_div_le)))
    rw [Submodule.map_sup, ← map_mul, ← (theta_comm ..).eq, map_mul]
    exact sup_le_sup (Submodule.map_mono (K.le_mul m)) ((K.map_ideal (gens m).1 _).trans_eq (by congr 1; dsimp; ring))
  · refine (K.G.sup_sup ..).trans (by rw [K.G.self, add_zero]; exact (K.G.map_le ..).trans ((K.G.anti_right (K.mul_mono le_rfl (le_iSup_of_le E le_rfl))).trans key))

theorem isReduced : S.IsReduced A t₁ := eventually_atTop.2 <| (h.reduced swaps).imp fun _ k T lT ε p => (k _ (half_pos p)).imp fun _ k =>
    ⟨k.1, fun δ pδ θ pθ one D B F sub slight gens apart t l => by
  obtain ⟨a, pa, rfl⟩ : ∃ a ≥ 0, a + 2 * t₁ = t := ⟨_, sub_nonneg.2 l, sub_add_cancel ..⟩
  refine h.flat.transfer (𝔞 := S.steps A θ δ (t₁, T)) (fun _ m => (gens m).1) sub (by rintro E _ (m | ⟨f, x, g, y, rfl⟩); exacts [m.1, by simpa using S.mul_mem x.1 y.1]) <|
    ((K.G.anti_right (sup_le ((Submodule.map_mono ?_).trans (K.theta_span pa _)) (K.span_mono fun _ _ => Set.subset_union_left))).trans
      (k.2 T lT δ pδ θ pθ one D B F sub slight gens apart a pa)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith))
  conv_lhs => simp only [span, mul, Submodule.map_iSup, ← map_mul]
  exact iSup₂_le fun f x => iSup_le fun E => iSup₂_le fun g y => K.le_span (D := θ • (t₁, T) + E) (.inr ⟨f, x, g, by rwa [add_sub_cancel_left], rfl⟩) (by dsimp; ring)⟩

theorem layersAt : S.LayersAt A t₁ := fun ε p => by
  classical
  have q := h.pos₁
  obtain ⟨T₀, k⟩ := h.reduced swaps
  refine (k (ε / 3) (by positivity)).imp fun _ k => ⟨k.1, ?_⟩
  filter_upwards [eventually_ge_atTop T₀, h.mixed (ε := ε / 3) (by positivity)] with T lT mixed δ pδ θ pθ one D B F sub slight gens apart t l
  obtain ⟨a, pa, rfl⟩ : ∃ a ≥ 0, a + 2 * t₁ = t := ⟨_, sub_nonneg.2 l, sub_add_cancel ..⟩
  have le := K.eqns_le (A := A) (θ := θ) (D := θ • (t₁, T)) (t := 2 * t₁) (K.span_le (𝔞 := S.eqns A δ) (fun _ _ => And.left) _)
  replace mixed := le_of_tendsto ((h.tendsto_both pδ (by dsimp; nlinarith)).sub_const _) ((eventually_ge_atTop T).mono (mixed θ pθ δ pδ one))
  rw [← K.len_sub (Z := K.both ..) le (K.G.eq_zero (K.mul_mono le_rfl (le_iSup_of_le _ le_rfl))), ← ENNReal.le_ofReal_iff_toReal_le (K.ne_top le) (by positivity)] at mixed
  let 𝔞 (E) := S.eqns A 1 E ∪ {f | E = (θ + δ) • (t₁, T) ∧ f ∈ S.eqns A (θ + δ) ((θ + δ) • (t₁, T))}
  have part : K.both A θ (θ • (t₁, T)) δ (δ • (t₁, T)) (2 * t₁) ≤ K.span 𝔞 (2 * t₁) :=
    K.both_le_part.trans (add_smul θ δ (t₁, T) ▸ le_iSup_of_le ((θ + δ) • (t₁, T)) (K.mul_mono (fun _ m => .inr ⟨rfl, m⟩) le_rfl))
  obtain ⟨E, mem, small⟩ := h.flat.transfer (𝔞 := 𝔞) (c := ε * δ) (t := a + 2 * t₁) (fun _ m => (gens m).1) sub (by rintro E _ (m | ⟨rfl, m⟩) <;> exact m.1) <|
    ((K.G.triangle ..).trans (add_le_add (k.2 T lT δ pδ θ pθ one D B F sub slight gens apart a pa) ((K.G.sup_le_add ..).trans (add_le_add
      ((K.G.anti_right ((Submodule.map_mono part).trans (K.theta_span pa _))).trans ((K.G.map_le ..).trans mixed))
        (K.G.eq_zero (K.span_mono fun _ _ => Set.subset_union_left)).le)))).trans_lt <| by
      rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_lt_ofReal_iff (by positivity)]; nlinarith
  refine ⟨{f ∈ E.image Prod.snd | f ∈ S.eqns A (θ + δ) ((θ + δ) • (t₁, T))}, {e ∈ E | e.2 ∈ S.eqns A 1 e.1}, fun _ m => (Finset.mem_filter.1 m).2,
    fun _ m => (Finset.mem_filter.1 m).2, small.mono fun _ => le_trans (S.G.anti_right (iSup₂_le fun e m => ?_))⟩
  obtain x | ⟨d, x⟩ := mem e m
  · exact le_sup_of_le_right (le_iSup₂_of_le e (Finset.mem_filter.2 ⟨m, x⟩) le_rfl)
  · exact le_sup_of_le_left (le_iSup₂_of_le e.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ m, x⟩) (by rw [d]))

end Large

theorem eventually_large (flat : K.IsFlat) (volumes : K.HasVolumes A) (trade : S.HasDegreeHalving A) (dim : S.d ≠ 0) : ∀ᶠ t₁ in atTop, ∃ μ t₀, K.Large A μ t₀ t₁ := by
  obtain ⟨t₀, pos, onto⟩ := flat.exists_onto trade
  filter_upwards [eventually_ge_atTop (t₀ + 2 + 1),
    (((tendsto_pow_atTop dim).comp (tendsto_id.const_mul_atTop two_pos)).const_mul_atTop S.vol_pos).eventually_ge_atTop (K.len (K.Γ (t₀ + 2)) + 2)] with t₁ le big
  have h : K.Large A _ (t₀ + 2) t₁ := ⟨flat, volumes, dim, by positivity, le, ⟨t₀, pos, by simp, onto⟩, fun _ => flat.colength volumes dim onto pos, rfl,
    big.trans' (add_le_add_left (ENNReal.toReal_mono (K.ne_top le_rfl) (K.G.anti_right bot_le)) _)⟩
  exact ⟨_, _, h⟩

end Fibre
end FormsAsCovers.Blur.Diagonal
