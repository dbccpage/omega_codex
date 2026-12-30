import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.GraphCongruences
import Gln.GaussianModel.SteinbergForms.Sheets.CircleGenericPoint

noncomputable section
namespace SteinbergForms.Sheets.Zeros
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Lin.Sub
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Roots)
open SteinbergForms.Local (IsLine limTest)
open SteinbergForms.Sheets.Lines (evalAt)
open SteinbergForms.Theta (Config)
open Fintype (card)

theorem eventually_fast {Q : ℕ → ℕ → ℝ → Prop} (h : ∀ n, ∀ᶠ k in atTop, ∀ᶠ D in atTop, Q n k D) : ∀ᶠ D : ℕ → ℝ in atTop, ∀ n, ∀ᶠ k in atTop, Q n k (D k) := by
  choose D H using fun k => eventually_atTop.1 ((Finset.range k).eventually_all.2 fun n _ =>
    eventually_all.2 fun h : ∀ᶠ D in atTop, Q n k D => h)
  filter_upwards [eventually_ge_atTop D] with E l n
  filter_upwards [h n, eventually_gt_atTop n] with k h o using H k _ (l k) n (by simpa) h

variable [SteinbergRankThree.Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [Tensor Ω] [ValuedField Ω] {θ ε : ℝ}

omit [SteinbergRankThree.Datum] in
theorem eventually_excMod {ι : Type} [Finite ι] {d : SitedFieldEmbedding K Ω} (s : IsScalingEmbedding d 1) (m : Mat ι Unit) (Y X : K.Sub ι) (p : 0 < ε) : ∀ᶠ θ in atTop, ∀ X',
    excMod θ ((d Y ⊓ X').map m) (d ((Y ⊓ X).map m)) ≤ excMod θ X' (d X) + (rk (Y ⊓ ker m ⊓ X) - rk (d (Y ⊓ ker m) ⊓ X')) + ε := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_excMod_atTop Y X).eventually_const_lt (sub_lt_self _ (half_pos p)),
    (tendsto_test_atTop m (Y ⊓ X)).eventually_const_lt (sub_lt_self _ (half_pos p))] with θ q a b X'
  have h₁ := excMod_swap (d ((Y ⊓ X).map m)) ((d Y ⊓ X').map m) q
  have h₂ := excMod_map_le m (d (Y ⊓ X)) (d Y ⊓ X') q
  have h₃ := excMod_swap (d (Y ⊓ X)) (d Y ⊓ X') q
  have h₄ := excMod_inf_le (d Y ⊓ X') (d Y) (d X) q
  have h₅ := excMod_triangle (d Y ⊓ X') X' (d X) q
  rw [← Hom.map_map, s.test_eq _ _ q, mul_one] at h₂
  rw [← Hom.map_inf, s.excMod_eq _ _ q, mul_one, excMod_of_le (inf_le_left : _ ≤ d Y), d.excess_hom_eq] at h₄
  rw [excMod_of_le (inf_le_right : _ ≤ X')] at h₅
  rw [d.rk_eq] at h₁ h₂ h₃
  rw [inf_right_comm, show d (Y ⊓ ker m) ⊓ X' = d Y ⊓ X' ⊓ ker m by simp [inf_right_comm]]
  linarith [rk_exact m (Y ⊓ X), rk_exact m (d Y ⊓ X')]

variable [AdicField σ K] {J : Type} [Fintype J] {𝒦 : Ultrafilter ℕ} {P : Power K 𝒦} {F : Fibre P} {s : ℝ} {C : Config P.V.K J} {c : ℕ → Config K J}

theorem test_le_add_marks {S} (a : Local.Problem σ J S) (y) (Y Y' : J → K.Sub Unit) (p : 0 < θ) :
    Local.test (a.mat y) Y θ ≤ Local.test (a.mat y) Y' θ + ∑ j, excMod θ (Y' j) (Y j) := by
  obtain ⟨R, f⟩ := Local.Lengths.fits a.Col (Sum.elim Y Y')
  rw [Local.test, Local.test, Local.Lengths.length_chart (Y := Y) ⟨f.one, (f.off <| .inl ·)⟩, Local.Lengths.length_chart (Y := Y') ⟨f.one, (f.off <| .inr ·)⟩]
  exact opLength_le_add Local.Lengths.norm_ops _ _ p

variable (F C c) in
def _root_.SteinbergForms.Sheets.Fibre.Above : Prop := ∃ R i a f, IsLine (σ := σ) (J := J) K R i a f ∧ R ∈ Set.Ico ((ℓ : ℝ) ^ (-4⁻¹ : ℝ)) 1 ∧
  (∀ᶠ D in atTop, ∀ C', Local.IsLimit P.V (along a D F) C' → C'.Below C 0) ∧
  ∃ h > 0, ∃ d, ∀ᶠ n in atTop, ∀ u : ℚ_[ℓ], ‖u - ℓ ^ n‖ ≤ (ℓ : ℝ)⁻¹ ^ (n + d) → (c n).Below (Local.config K ((f u h).mat ())) 0

variable (F C c) in
def _root_.SteinbergForms.Sheets.Fibre.Under : Prop := ∃ R i a f, IsLine (σ := σ) (J := J) K R i a f ∧ R ∈ Set.Ico ((ℓ : ℝ) ^ (-4⁻¹ : ℝ)) 1 ∧
  (∀ᶠ D in atTop, ∀ C', Local.IsLimit P.V (along a D F) C' → C.Below C' 0) ∧ ∃ h > 0, ∀ᶠ n in atTop, (Local.config K ((f (ℓ ^ n) (-h)).mat ())).Below (c n) 0

theorem eventually_count_lt (above : F.Above C c) {Z} {Y : ℕ → J → K.Sub Unit} (tracks : ∀ j, ∀ ε > 0, Tracks F (Z j) (Y · j) ε) (l : C.count Z < s) :
    ∀ᶠ n in atTop, (c n).count (Y n) < s := by
  obtain ⟨R, i, a, f, line, wide, lim, h, ph, d, far⟩ := above
  by_contra no
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt (sub_pos.2 l) (2 * card J + 2)
  choose α β _ _ H near tracks using (tracks · δ pδ)
  obtain ⟨b, ⟨graph, tracks⟩, pb⟩ := (((line.near_graphs ph pδ d).and (eventually_all.2 tracks)).and self_mem_nhdsWithin).exists
  let ρ := ∑ j, (rk (toMap ((H j).map F.value).toCols₂).range + δ) + (1 - s + 2 * δ)
  have Q (n : ℕ) : ∀ᶠ k in atTop, ∀ᶠ D in atTop, ∀ T, (∀ Θ ≤ D, HarnackProperty (4⁻¹ / ℓ ^ k) (discOf half k) Θ T) → (∀ y, ‖y‖ ≤ half → ∀ m, ∀ θ > 0,
      T θ (level k y) ≤ Local.test ((a k D).mat y) (Y m) θ + ∑ j, markLen ((H j).map (evalAt k (level k y))) (Y m j) θ / θ) →
      ∀ z ∈ discOf half k, T (n + 1) z ≤ ρ + 1 / (n + 1) := by
    obtain ⟨ε, pε, lε, le⟩ := exists_slack (lt_add_of_pos_right ρ (Nat.one_div_pos_of_nat (n := n)))
    obtain ⟨S, deep, zero⟩ := exists_graphs d (δ := 4⁻¹) (by simp) pb n.cast_add_one_pos pε lε pos_half
      ((not_eventually.1 no).and_eventually (far.and (graph.and (eventually_all.2 tracks))))
    choose bad far graph tracks using deep
    filter_upwards [zero, eventually_level_onto pos_half (half_lt.trans (wide.1.trans_lt wide.2)), S.eventually_all.2 graph,
      S.eventually_all.2 fun j m => eventually_all.2 (tracks j m), S.eventually_all.2 fun j _ => eventually_ge_atTop j] with k zero onto graph tracks big
    obtain ⟨Θ, zero, graph, pΘ⟩ := (zero.and ((S.eventually_all.2 graph).and (eventually_gt_atTop 0))).exists
    filter_upwards [S.eventually_all.2 graph, eventually_ge_atTop Θ] with D graph o T har bound z mz
    refine (zero T ρ (har Θ o) (fun j m u n v pr z mz d => ?_) z mz).trans le
    obtain ⟨y, l, rfl⟩ := onto z mz
    obtain ⟨w, -, n, H⟩ := graph j m u n v pr y (l.trans (half_lt.le.trans wide.1)) d
    dsimp only [ρ]
    linarith [not_lt.1 (bad j m), bound y l j Θ pΘ, H (Y j), far j m w n (Y j), Finset.sum_le_sum (s := .univ) fun x _ => tracks j m x ⟨big j m, pΘ, pr, half_subset mz, d⟩]
  obtain ⟨D, below, Q⟩ := (lim.and (eventually_fast Q)).exists
  obtain ⟨C', lim⟩ := Local.exists_isLimit P.V (along a D F)
  obtain ⟨Y', S, cS, o, e, count⟩ := exists_lim_family (a := a) P fun j => markSub ((H j).map F.value)
  obtain ⟨S', cS', o'⟩ := GaussianFoundations.exists_on_family fun p : ℕ × J => Y p.1 p.2
  obtain ⟨T, mono, har, iff⟩ := exists_tests_limTest_le_iff (𝒦 := 𝒦) line wide D H (cS.union cS')
  have le := (iff F Y' (fun m j => On.mono (o m j) Set.subset_union_left) e ρ).2 fun θ p s l => eventually_uiter.2 <| by
    obtain ⟨n, a, b⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop θ).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (sub_pos.2 l))).exists
    filter_upwards [P.free har, P.free (Q n), F.eventually_half] with k har Q mem
    refine .of_forall fun j => ?_
    have m := one_smul ℚ_[ℓ] (F.pt _) ▸ mem (k, j) 1 norm_one
    linarith [mono k _ m θ p (n + 1) (by linarith), Q _ har.1 (fun y l m => har.2 y l _ fun j => On.mono (o' (m, j)) Set.subset_union_right) _ m]
  have u := (C.dist_count_le _ Z).trans (Finset.sum_le_card_nsmul _ _ _ fun j _ => near j)
  simp only [count lim, ρ, Finset.sum_add_distrib, Finset.sum_const, Real.dist_eq, abs_le, nsmul_eq_mul, Finset.card_univ] at le u
  linarith [below C' lim fun j => markSub ((H j).map F.value)]

theorem eventually_lt_count (under : F.Under C c) {L : Lin} [World L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {e φ} (x : Sheet (K := K) N e φ 𝒦)
    {ι : J → Type} [∀ j, Finite (ι j)] (m : ∀ j, Mat (ι j) Unit) (Y : ∀ j, K.Sub (ι j)) {X : ∀ j, L.Sub (ι j)} (mem : ∀ j, N.field (X j))
    (l : s < C.count fun j => (P.diag (Y j) ⊓ x.leg F (X j)).map (m j)) :
    ∀ᶠ n in atTop, s < (c n).count fun j => (Y j ⊓ e (N.act (φ ^ n) (X j))).map (m j) := by
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt (sub_pos.2 l) (3 * card J + 3)
  obtain ⟨R, i, a, f, line, wide, lim, h, ph, far⟩ := under
  filter_upwards [far, eventually_ge_atTop i, eventually_graph_le pos_half,
    eventually_all.2 fun j => (x.type F (Y j ⊓ ker (m j)) (mem j)).eventually_lt_const (lt_add_of_pos_right _ pδ)] with n far big inner type
  have nu : ‖(ℓ : ℚ_[ℓ]) ^ n‖ = (ℓ : ℝ)⁻¹ ^ n := by rw [norm_pow, Padic.norm_p]
  have le {i} (h : i ≤ n) := nu.trans_le (pow_le_pow_of_le_one (by simp) (Nat.cast_inv_le_one _) h)
  set W := fun j => (Y j ⊓ e (N.act (φ ^ n) (X j))).map (m j)
  obtain ⟨_, ⟨θ', pθ', η, pη, near⟩, deep⟩ := ((line.near h ph _ (NeZero.ne _) (le big) ((inner _ nu).trans_lt (half_lt.trans_le wide.1)) δ pδ).and
    ((Local.tendsto_test ((f (ℓ ^ n) (-h)).mat ()) W).eventually_const_lt (sub_lt_self _ pδ))).exists
  let P' := Power.plain K P.free
  obtain ⟨θ, lθ, cong⟩ := ((eventually_ge_atTop θ').and (eventually_all.2 fun j =>
    eventually_excMod (P'.V.isScalingEmbedding₂ one_pos) (m j) (Y j) (e (N.act (φ ^ n) (X j))) pδ)).exists
  have pθ := pθ'.trans_le lθ
  choose b pb close using fun j => x.near (N.act.mem (φ ^ n) (mem j)) δ pδ
  obtain ⟨M, close, wide', tiny⟩ := (tendsto_natCast_atTop_atTop.eventually <| (eventually_all.2 close).and <|
    (eventually_all.2 fun j => (tendsto_id.const_mul_atTop (pb j)).eventually_ge_atTop θ).and <| ((tendsto_rpow_atBot_of_base_gt_one _ Bop.one_lt).comp
      (tendsto_neg_atTop_atBot.comp (tendsto_rpow_atTop_of_base_gt_one _ Bop.one_lt))).eventually_le_const pη).exists
  obtain ⟨G, circle⟩ := exists_onCircle K P.free M
  obtain ⟨F', pt⟩ := G.exists_multiple (NeZero.ne _) (le n.zero_le)
  obtain ⟨D, below, near, fast⟩ := (lim.and ((eventually_fast fun _ => near).and (eventually_ge_atTop Nat.cast))).exists
  obtain ⟨C₀, lim⟩ := Local.exists_isLimit P.V (along a D F)
  replace below := below C₀ lim fun j => (P.diag (Y j) ⊓ x.leg F (X j)).map (m j)
  obtain ⟨⟨τ, t⟩, C', lim'⟩ := And.intro (F.exists_transport F') (Local.exists_isLimit P'.V (along a D F'))
  have dm {ι : Type} [Finite ι] (Y : K.Sub ι) : F.field (P.diag Y) := SubField.sup_left (by simp)
  have same := count_le_transport line wide (tendsto_atTop_mono fast tendsto_natCast_atTop_atTop) lim lim' t
    fun j => F.field.map (f := m j) (F.field.inf (dm (Y j)) (x.mem F (mem j)))
  simp only [fun j => τ.map_map (m j) (F.field.inf (dm (Y j)) (x.mem F (mem j))), fun j => τ.map_inf (dm (Y j)) (x.mem F (mem j)), t.diag,
    fun j => x.transport t (mem j)] at same
  obtain ⟨Y', S, cS, o, eq, count⟩ := exists_lim_family (a := a) P' fun j => (P'.diag (Y j) ⊓ x.leg F' (X j)).map (m j)
  have marks (j) : ∀ᶠ k in uiter 𝒦 P'.inner, excMod (θ * 1) (Y' k j) (W j) ≤ 3 * δ := by
    have := HasLim.of_on (K := fun _ => K) cS (o · j)
    refine (ValuedProd.tendsto_excMod_lim P'.V (.of_forall fun _ => one_pos) (Y' · j) (fun _ => W j) pθ).eventually_le_const ?_
    have c := (excMod_le_distMod _ _ pθ.le).trans ((distMod_mono _ _ (wide' j) pθ).trans (close j _ G circle))
    have v := x.smul pt (mem j)
    rw [show ((ℓ : ℚ_[ℓ]) ^ n).valuation = n by simp, zpow_natCast] at v
    rw [← v] at c
    rw [eq]
    exact (cong j _).trans_lt (by linarith [type j, tendsto_nhds_unique (x.type F (Y j ⊓ ker (m j)) (mem j)) (x.type F' _ (mem j))])
  suffices 1 - (c n).count W - 3 * δ - card J * (3 * δ) ≤ limTest (uiter 𝒦 P'.inner) (along a D F') Y' by linarith [count lim']
  refine Local.le_limTest_iff.2 fun r l => ⟨θ, pθ, ?_⟩
  filter_upwards [eventually_all.2 marks, P'.tendsto_fst.eventually (P.free (near 0))] with k marks near
  have u := Finset.sum_le_card_nsmul .univ _ _ fun j _ => marks j
  rw [mul_one, nsmul_eq_mul, Finset.card_univ] at u
  have v := near (F'.pt k) (by
    grw [pt, Pi.smul_apply, ← smul_sub, norm_graph_le nu, pow_le_of_le_one (norm_nonneg _) (Roots.norm_lt_one _).le (NeZero.ne _), circle.near]; exact tiny) W
  linarith [far W, test_le_add_marks (a k.1 (D k.1)) (F'.pt k) W (Y' k) pθ, Local.test_mono (along a D F' k) W pθ' lθ]

end SteinbergForms.Sheets.Zeros
