import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.HalfSpaceReduction
import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.LogarithmicFormSizes
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.ProductJets

namespace SteinbergForms.Factor.Forms

open Maass SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam Filter Finset Topology
open SteinbergRankThree (Jet)
open scoped NNReal MatrixGroups Pointwise

noncomputable section

variable [SteinbergRankThree.Datum] {σ : Scale} {ι : Type} [Fintype ι] [DecidableEq ι] {𝕜 : Coef} {m : ℕ} {B B' : Set SL(m + 1, ℚ_[ℓ])}

section
variable {X P : Type} {C : Submodule 𝕜.int (P → Cl)} {M : Set X} {Y : Set P} {δ : ℝ≥0} {E : X → P → Cl}

theorem Comb.neg {Λ} : Comb C Λ M Y δ E → Comb C Λ M Y δ (-E)
  | ⟨α, i, A, G, k, l⟩ => ⟨α, i, -A, G, fun a => ⟨C.neg_mem (k a).1, (k a).2⟩, fun x a z r => by rw [← nnnorm_neg]; simpa [neg_add_eq_sub] using l x a z r⟩

theorem Comb.exists_sum {α β : Type} [Fintype β] {S : Finset α} {G : α → β → X → P → Cl} (h : Comb C (.image2 G S .univ) M Y δ E) :
    ∃ q : S → β → P → Cl, (∀ a b, q a b ∈ C) ∧ ∀ x ∈ M, ∀ z ∈ Y, ‖E x z - ∑ a, ∑ b, q a b z * G a b x z‖₊ ≤ δ := by
  classical
  obtain ⟨γ, _, A, G', k, l⟩ := h
  choose c a i b _ e using k
  refine ⟨fun u v => ∑ g with ((⟨a g, i g⟩ : S), b g) = (u, v), A g, fun _ _ => sum_mem fun g _ => c g, fun x u z v => le_of_eq_of_le ?_ (l x u z v)⟩
  rw [← sum_fiberwise (univ : Finset γ) fun g => ((⟨a g, i g⟩ : S), b g), Fintype.sum_prod_type]
  simp only [Finset.sum_apply, sum_mul]
  congr! 5 with u _ v _ g j
  cases (mem_filter.1 j).2; rw [e]

end

namespace Params

variable {p : Params}

theorem gens_mono {k} {y : Hs m} (l : B ⊆ B') : p.gens 𝕜 k y B ⊆ p.gens 𝕜 k y B' := Set.image2_subset_left l

variable (p 𝕜) in
def IsGeneratorOrBoundedCost (k : ℕ) (y : Hs m) (B : Set SL(m + 1, ℚ_[ℓ])) (R : ℕ) (L : ℝ≥0) (E : (Hs m → Cl) → Hs m → Cl) (μ : ℝ≥0) : Prop :=
  E ∈ p.gens 𝕜 k y B ∧ μ = 1 ∨ ∃ ν ≤ L, p.C ^ k * ν ≤ μ ∧ E ∈ p.bounded 𝕜 k y R ν L

theorem Reduces.gens_le (h : p.Reduces m) (𝕜) (y : Hs m) (w : ℝ) : ∀ᶠ L in atTop, ∀ B, IsCompact B → ∀ᶠ R in atTop, ∀ᶠ i : σ in σ.𝒰,
    ∀ G ∈ p.gens 𝕜 (expo w i) y B, ∀ f ∈ sect 𝕜 m (expo w i) R, ∀ z ∈ p.ball y, ‖G f z‖₊ ≤ size L i := by
  obtain ⟨t, big⟩ := (IsCount.expo (σ := σ) w).pow_le_size ((ℓ : ℝ≥0) ^ (p.R₁ * (m + 1)))
  filter_upwards [eventually_ge_atTop t, eventually_ge_atTop 0] with L a b B c
  refine (eventually_maps c p.R₁).mono fun R maps => big.mono fun i big => ?_
  rintro _ ⟨G, rfl | g, x, j, rfl⟩ f k z r
  · exact ((sect_le (slash_mem k (maps x j))).2 z (region_mono h.le (p.ball_subset y r))).trans (big.trans (size_mono a))
  · exact ((g.2 _ (slash_mem k (maps x j))).1.2 z (p.ball_subset y r)).trans (one_le_size.2 b)

theorem Reduces.slot (h : p.Reduces m) {y} (ry : y ∈ region (Hs m) p.R) (has : 𝕜.Has y) {w : ℝ} (pw : 0 < w) (cB : IsCompact B) (R c) :
    ∀ᶠ L in atTop, ∀ D, ∃ B', IsCompact B' ∧ ∀ᶠ R₂ in atTop, ∀ᶠ i : σ in σ.𝒰, ∀ E μ, p.IsGeneratorOrBoundedCost 𝕜 (expo w i) y B R (size c i) E μ →
      Comb (fine 𝕜 (p.R + 1) (p.ball y) μ (size L i)) (p.gens 𝕜 (expo w i) y B') (sect 𝕜 m (expo w i) R₂) (p.ball y) (size D i) E ∧
        ∀ f ∈ sect 𝕜 m (expo w i) R₂, ∀ z ∈ p.ball y, ‖E f z‖₊ ≤ size L i := by
  obtain ⟨t, big⟩ := (IsCount.expo (σ := σ) w).pow_le_size p.C
  filter_upwards [h.gens_le (σ := σ) 𝕜 y w, eventually_ge_atTop 0, eventually_ge_atTop c, eventually_ge_atTop (t + c)] with L bd l₀ l₁ l₂ D
  obtain ⟨M, deep⟩ := exists_lt_nsmul pw (c - D)
  obtain ⟨B', cB', red⟩ := h.out 𝕜 y ry has R _ (pow_pos (inv_pos.2 ell_pos) M)
  refine ⟨_, cB.union cB', ?_⟩
  filter_upwards [red, bd B cB, eventually_ge_atTop R] with R₂ red bd le
  filter_upwards [(tendsto_exponent_atTop pw).eventually red, bd, big, eventually_exponent_nat_mul M w,
    inv_pow_exponent_le_size (s := M * w) (t := D - c) (by rw [nsmul_eq_mul] at deep; linarith)] with i red bd big e deep
  rintro E μ (⟨g, rfl⟩ | ⟨ν, a, b, k⟩)
  · exact ⟨(Comb.single (C := fine 𝕜 (p.R + 1) (p.ball y) 1 (size L i)) (A := 1) ⟨⟨isFn_one, by simp [l₀]⟩, by simp⟩ (gens_mono Set.subset_union_left g)).congr (by simp), bd E g⟩
  exact ⟨(red _ _ E k).mono (fine_mono b (by grw [big, ← size_add, l₂])) (gens_mono Set.subset_union_right) le_rfl
      (by grw [← pow_mul, ← e, deep, a, ← size_add, sub_add_cancel]),
    fun f x z r => ((k.2 f (Sec_mono (region_mono le) (fun _ _ => le_rfl) x)).1.2 z (p.ball_subset y r)).trans (size_mono l₁)⟩

variable (p 𝕜) (y : ι → Hs m) (w η : ι → ℝ) (O : Set (ι → SL(m + 1, ℚ_[ℓ])))

def balls : Set (ι → Hs m) := .pi .univ fun s => p.ball (y s)

def Spans (𝓢 : σ → Set ((ι → Hs m → Cl) → (ι → Hs m) → Cl)) (D : ℝ) : Prop := ∃ S : Finset O, ∃ c, ∀ᶠ R in atTop, ∀ᶠ i : σ in σ.𝒰, ∀ E ∈ 𝓢 i,
  Comb (Sec 𝕜 (region (ι → Hs m) (p.R + 1)) fun _ => size c i)
    (.image2 (fun (h : O) (d : ∀ s, Jet (Hs m) (expo (η s) i)) => tens fun s f => hasse (d s).1 (slash (expo (w s) i) (h.1 s).toGL f)) S .univ)
    (.pi .univ fun s => sect 𝕜 m (expo (w s) i) R) (p.balls y) (size D i) E

variable (σ) in
def SpansAll (D : ℝ) : Prop := ∀ B, IsCompact B → p.Spans 𝕜 y w η O (fun i : σ => tens '' .pi .univ fun s => p.gens 𝕜 (expo (w s) i) (y s) B) D

variable {p 𝕜 y w η O} (h : p.Reduces m)
include h

theorem Reduces.spans (ry : ∀ s, y s ∈ region (Hs m) p.R) (has : ∀ s, 𝕜.Has (y s)) (pw : ∀ s, 0 < w s) {D} (all : p.SpansAll σ 𝕜 y w η O D)
    (cB : IsCompact B) (R c u) : p.Spans 𝕜 y w η O
      (fun i : σ => tens '' {E | ∃ μ : ι → ℝ≥0, ∏ s, μ s ≤ size u i ∧ ∀ s, p.IsGeneratorOrBoundedCost 𝕜 (expo (w s) i) (y s) B R (size c i) (E s) (μ s)}) (u + D) := by
  obtain ⟨L, pL, slot⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun s => h.slot (σ := σ) (ry s) (has s) (pw s) cB R c)).exists
  choose B' cB' slot using (slot · (0 ⊓ (u + D - Fintype.card ι * (L + 1))))
  obtain ⟨S, c', all⟩ := all _ (isCompact_iUnion cB')
  refine ⟨S, Fintype.card ι * L + c', ?_⟩
  filter_upwards [all, eventually_all.2 slot] with R₂ all slot
  filter_upwards [all, eventually_all.2 slot, mul_size_le ℓ (lt_add_one L)] with i all slot l
  rintro _ ⟨E, ⟨μ, small, k⟩, rfl⟩
  replace slot (s) := slot s _ _ (k s)
  have comb := Comb.pi (size_le_one.2 inf_le_left) (one_le_size.2 pL) (fun s => (slot s).1) fun s => (slot s).2
  refine (comb.mono le_rfl (Set.image_mono (Set.pi_mono fun s _ => gens_mono (Set.subset_iUnion B' s)))
    le_rfl (by grw [l, inf_le_right, size_pow, ← size_add, add_sub_cancel])).trans all ?_
  rintro _ ⟨A, a, rfl⟩
  replace a (s) := a s trivial
  rw [size_add _ c']
  refine ⟨fun A' b => mul_mem_Sec (f := outer A) (ρ := fun _ => size (Fintype.card ι * L) i) (ρ' := fun _ => size c' i) ⟨isFn_outer fun s => (a s).1.1, fun z r => ?_⟩ b,
    fun z r => ?_⟩
  · rw [← size_pow, outer, nnnorm_prod]; exact prod_le_pow_card univ _ _ fun s _ => (a s).1.2 _ (mem_region_pi.1 r s)
  · grw [size_add, ← small, outer, nnnorm_prod, prod_le_prod fun s _ => (a s).2 _ (r s trivial)]

variable (ι) in
theorem Reduces.exists_spansAll [Nonempty ι] (M : ℕ) : ∃ U : Set (ι → SL(m + 1, ℚ_[ℓ])), IsOpen U ∧ 1 ∈ U ∧ ∀ (σ : Scale) (𝕜 : Coef) (y : ι → Hs m)
    (w η : ι → ℝ) O, (∀ s, y s ∈ region (Hs m) p.R) → (∀ s, 𝕜.Has (y s)) → (∀ s, 0 < w s) → (∀ s, w s ≤ M * η s) → (∀ g, ∃ x ∈ O, x⁻¹ * g ∈ U) →
      ∀ D, p.SpansAll σ 𝕜 y w η O D := by
  classical
  obtain ⟨U, jet, o, one⟩ := eventually_nhds_iff.1 (eventually_all.2 fun s : ι =>
    ((continuous_apply s).tendsto (1 : ι → SL(m + 1, ℚ_[ℓ]))).eventually (h.eventually_jet M))
  refine ⟨U, o, one, fun σ 𝕜 y w η O ry has pw thick dense => ?_⟩
  obtain ⟨δ, pδ, low⟩ := (eventually_all.2 fun s => eventually_lt_nhds (pw s)).exists_gt
  obtain ⟨L, bd⟩ := (eventually_all.2 fun s => h.gens_le (σ := σ) 𝕜 (y s) (w s)).exists
  suffices step : ∀ D, p.SpansAll σ 𝕜 y w η O D → p.SpansAll σ 𝕜 y w η O (-δ + D) by
    intro D
    obtain ⟨n, l⟩ := exists_lt_nsmul pδ (Fintype.card ι * L - D)
    induction n generalizing D with
    | succ n ih => simpa using step _ (ih (δ + D) (by rw [succ_nsmul] at l; linarith))
    | zero =>
      refine fun B c => ⟨∅, 0, (eventually_all.2 (bd · B c)).mono fun R k => (eventually_all.2 k).mono fun i k => ?_⟩
      rintro _ ⟨G, g, rfl⟩
      refine .small fun x a z r => ?_
      grw [tens, nnnorm_prod, prod_le_pow_card univ _ _ fun s _ => k s _ (g s trivial) _ (a s trivial) _ (r s trivial), size_pow]
      simpa using l.le
  intro D all B cB
  obtain ⟨S₀, cover⟩ := (isCompact_univ_pi fun _ : ι => cB).elim_finite_subcover (fun x : O => (x.1⁻¹ * ·) ⁻¹' U) (fun _ => o.preimage (by fun_prop))
    fun g _ => by simpa using dense g
  obtain ⟨R, maps⟩ := ((eventually_all_finset S₀).2 fun x _ => eventually_all.2 fun s => eventually_maps (isCompact_singleton (x := x.1 s)) p.R₁).exists
  obtain ⟨S, c, rest⟩ := h.spans ry has pw all cB R 0 (-δ)
  refine ⟨S₀ ∪ S, 0 ⊔ c, rest.mono fun R₂ rest => ?_⟩
  filter_upwards [rest, eventually_all.2 fun s => inv_pow_exponent_le_size (neg_lt_neg (low s)), eventually_all.2 fun s => scaledExponent_mono (thick s),
    eventually_all.2 fun s => eventually_exponent_nat_mul M (η s)] with i rest low thick e
  rintro _ ⟨E, gen, rfl⟩
  choose G g t b eq using fun s => gen s trivial
  obtain ⟨x, j, near⟩ := Set.mem_iUnion₂.1 (@cover t fun s _ => b s)
  choose A a tiny using fun s => jet _ near s 𝕜 (y s) _ _ (e s ▸ thick s) _ (g s)
  let J (s) (f : Hs m → Cl) := ∑ d, A s d * hasse d.1 (slash (expo (w s) i) (x.1 s).toGL f)
  let F (T : ι → Bool) (s) := bif T s then J s - E s else E s
  have small (s) : J s - E s ∈ p.bounded 𝕜 (expo (w s) i) (y s) R (p.κ ^ expo (w s) i) 1 := by
    have : J s - E s = ⇑((tiny s).1.mk' _ ∘ₗ (-(slashLin (expo (w s) i) (x.1 s).toGL).1)) := by
      rw [LinearMap.comp_neg]; ext1 f; simp [J, ← eq, ← slash_mul, slashLin_eq]
    exact this ▸ ⟨LinearMap.isLinear _, fun f k => (tiny s).2 _ (neg_mem (slash_mem k (maps x j s _ rfl)))⟩
  refine (Comb.add (E := fun v z => ∑ d : ∀ s, Jet (Hs m) (expo (η s) i), outer (fun s => A s (d s)) z *
      tens (fun s f => hasse (d s).1 (slash (expo (w s) i) (x.1 s).toGL f)) v z) (E' := fun v z => ∑ T : {T : ι → Bool // T ≠ ⊥}, (-tens (F T)) v z)
    (.sum fun d => .single ?_ (by exact ⟨x, mem_union_left _ j, d, trivial, rfl⟩)) (.sum fun T => ?_)).congr fun v _ z => ?_
  · exact ⟨isFn_outer fun s => (a s _).1, fun z r => (nnnorm_prod ..).trans_le ((prod_le_one fun s _ => (a s _).2 _ (mem_region_pi.1 r s)).trans (by simp))⟩
  · refine Comb.neg ((rest _ ⟨_, ⟨fun s => bif T.1 s then size (-δ) i else 1, ?_, fun s => ?_⟩, rfl⟩).mono (Sec_mono le_rfl (by simp))
      (Set.image2_subset_right (by simp)) le_rfl le_rfl)
    · obtain ⟨s, n⟩ := Function.ne_iff.1 T.2
      rw [Fintype.prod_eq_mul_prod_compl s]
      exact mul_le_of_le_of_le_one (by simp [show T.1 s = true by simpa using n]) (prod_le_one fun s _ => by cases T.1 s <;> simp [pδ.le])
    dsimp only [F]
    cases T.1 s
    · exact .inl ⟨gen s trivial, rfl⟩
    refine .inr ⟨p.κ ^ expo (w s) i ⊓ 1, by simp, by grw [inf_le_left, ← mul_pow, h.small, low s]; rfl, (small s).1, fun f k => ?_⟩
    have ⟨u, v⟩ := (small s).2 f k
    exact ⟨size_zero i ▸ u, fun z r => le_inf (v z r) (u.2 z (p.ball_subset _ r))⟩
  have : ∑ T, tens (F T) v z = ∏ s, J s (v s) (z s) := by
    refine (Fintype.prod_sum fun s (T : Bool) => (bif T then J s - E s else E s) (v s) (z s)).symm.trans (by simp)
  rw [Fintype.sum_eq_add_sum_subtype_ne _ ⊥] at this
  simp only [J, Finset.sum_apply, Fintype.prod_sum, Pi.mul_apply, prod_mul_distrib] at this
  simp only [Pi.neg_apply, sum_neg_distrib, eq_add_neg_iff_add_eq]; exact this

end Params

def hasseDerivMulti (d : ι → Var (Hs m) →₀ ℕ) : ((ι → Hs m) → Cl) →ₗ[Cl] (ι → Hs m) → Cl := hasse (Finsupp.sigmaFinsuppEquivPiFinsupp.symm d)

theorem hasseDerivMulti_outer {x : ι → Hs m → Cl} (h : ∀ s, IsFn 𝕜 (x s)) (d z) : hasseDerivMulti d (outer x) z = ∏ s, hasse (d s) (x s) (z s) := by
  simp only [hasseDerivMulti, hasse_eq (isFn_outer h), hasse_eq (h _)]; exact coeff_taylor_outer h z fun _ _ => rfl

theorem hasseDerivMulti_mem {f R L n} (h : f ∈ Sec 𝕜 (region (ι → Hs m) R) fun _ => L) {d : ι → Var (Hs m) →₀ ℕ} (l : ∑ s, (d s).degree ≤ n) :
    hasseDerivMulti d f ∈ Sec 𝕜 (region _ R) fun _ => L * (ℓ ^ (R + 1)) ^ n :=
  Sec_mono le_rfl (fun _ _ => mul_le_mul_right (pow_le_pow_right₀ (one_le_pow₀ one_lt_ell.le) (le_trans (le_of_eq (by
    simp only [Finsupp.degree_eq_sum]; exact Fintype.sum_sigma _)) l)) _) (hasse_mem h _)

def slashes (k : ι → ℕ) (h : ι → SL(m + 1, ℚ_[ℓ])) : ((ι → Hs m) → Cl) →ₗ[Cl] (ι → Hs m) → Cl :=
  .mulLeft Cl (outer fun s => slash (k s) (h s).toGL 1) ∘ₗ .funLeft Cl Cl (h • ·)

theorem slashes_outer (k h) (x : ι → Hs m → Cl) : slashes k h (outer x) = outer fun s => slash (k s) (h s).toGL (x s) := by
  ext; simp [slashes, outer, slash, prod_mul_distrib, Hs.sl_smul]

theorem isCount_sum (w : ι → ℝ) : IsCount fun i : σ => ∑ s, expo (w s) i := by
  choose c h using fun s => IsCount.expo (σ := σ) (w s)
  exact ⟨∑ s, c s, (eventually_all.2 h).mono fun _ h => (sum_le_sum fun s _ => h s).trans (sum_mul ..).ge⟩

def canonicalWeightNorm (k : ι → ℕ) (z : ι → Hs m) : ℝ≥0 := ∏ s, canon (z s) ^ k s

@[simp] theorem canons_pos (k) (z : ι → Hs m) : 0 < canonicalWeightNorm k z := prod_pos (by simp)

theorem nnnorm_slashes (k h f) (z : ι → Hs m) : ‖slashes k h f z‖₊ = ‖f (h • z)‖₊ / canonicalWeightNorm k (h • z) * canonicalWeightNorm k z := by
  simp [slashes, outer, nnnorm_slash, canonicalWeightNorm, prod_mul_distrib, Hs.sl_smul]; ring

theorem isFn_smuls (h : ι → SL(m + 1, ℚ_[ℓ])) : IsFn 𝕜 fun z : ι → Hs m => h • z := isFn_pi fun s => Hs.isFn_sl_smul (isFn_apply s) _

theorem isFn_slashes {f : (ι → Hs m) → Cl} (a : IsFn 𝕜 f) (k h) : IsFn 𝕜 (slashes k h f) :=
  (isFn_outer fun _ => isFn_slash isFn_one _ _).mul (a.comp (isFn_smuls h))

theorem eventually_slashes (h : ι → SL(m + 1, ℚ_[ℓ])) (R) : ∀ᶠ R' in atTop, ∀ 𝕜 k, ∀ f ∈ Sec 𝕜 (region _ R') (canonicalWeightNorm k),
    slashes k h f ∈ Sec 𝕜 (region _ R) (canonicalWeightNorm k) := by
  obtain ⟨R', l⟩ := (isFn_smuls (𝕜 := ⊥) h).exists_mapsTo R
  exact (eventually_ge_atTop R').mono fun _ o _ _ f a => ⟨isFn_slashes a.1 _ _, fun z r => (nnnorm_slashes ..).trans_le
    (mul_le_of_le_one_left' (div_le_one_of_le₀ (a.2 _ (region_mono o (l r))) zero_le))⟩

theorem canonicalWeightNorm_le {k R} : Sec 𝕜 (region (ι → Hs m) R) (canonicalWeightNorm k) ≤ Sec 𝕜 (region _ R) fun _ => (ℓ ^ (R * (m + 1))) ^ ∑ s, k s :=
  Sec_mono le_rfl fun _ r => (prod_le_prod fun s _ => pow_le_pow_left' (canon_le_pow (mem_region_pi.1 r s)) _).trans (prod_pow_eq_pow_sum ..).le

variable (ι 𝕜 m) in
theorem exists_le_of_sect (R) : ∃ C : ℝ≥0, ∀ (φ : ((ι → Hs m) → Cl) →ₗ[Cl] Cl) (k δ), (∃ B, ∀ f ∈ Sec 𝕜 (region _ R) (canonicalWeightNorm k), ‖φ f‖₊ ≤ B) →
    (∀ x : ι → Hs m → Cl, (∀ s, x s ∈ sect 𝕜 m (k s) R) → ‖φ (outer x)‖₊ ≤ δ) → ∀ f ∈ Sec 𝕜 (region _ R) (canonicalWeightNorm k), ‖φ f‖₊ ≤ C * δ := by
  obtain ⟨C, c, h⟩ := exists_le_of_outer 𝕜 R fun _ : ι => nef_canon (m := m) 𝕜 R
  have pl := ell_pos
  have low {z} (r : z ∈ region (Hs m) R) : ((ℓ : ℝ≥0) ^ (R * (m + 1)))⁻¹ ≤ canon z :=
    inv_le_of_inv_le₀ (by simp) (by grw [inv_canon_le, mem_region_iff_height.1 r, pow_mul])
  refine ⟨C * ((ℓ ^ (R * (m + 1))) ^ c) ^ Fintype.card ι, fun φ k δ ⟨B, b⟩ l f a => (h φ ⟨_, fun f a => linear_le (r := ∏ s, (ℓ ^ (R * (m + 1))) ^ k s) φ
    (by positivity) b (Sec_mono le_rfl (fun z r => ?_) a)⟩ k _ (fun n u v x a => ?_) f a).trans (mul_assoc ..).ge⟩
  · rw [canonicalWeightNorm, ← prod_mul_distrib]
    exact one_le_prod fun s _ => by grw [← low (mem_region_pi.1 r s)]; simp [pl.ne']
  have := l (fun s => (((ℓ : Cl) ^ (R * (m + 1))) ^ c) • x s) fun s => smul_mem_sec (by simp [pow_mem]) (a s) fun z r => by
    rw [← pow_sub_mul_pow (canon z) (u s), nnnorm_pow]
    refine mul_le_mul_left ?_ _
    grw [← low r]; simpa using pow_le_pow_right_of_le_one' (pow_le_one' inv_ell_le (R * (m + 1))) (tsub_le_iff_left.2 (v s))
  rw [show outer _ = (((ℓ : Cl) ^ (R * (m + 1))) ^ c) ^ Fintype.card ι • outer x by ext; simp [outer, prod_mul_distrib]] at this
  exact (inv_mul_le_iff₀ (by positivity)).1 (by simpa using this)

def movingJetCombination (k K : ι → ℕ) (h : ι → SL(m + 1, ℚ_[ℓ])) (q : (∀ s, Jet (Hs m) (K s)) → (ι → Hs m) → Cl) : ((ι → Hs m) → Cl) →ₗ[Cl] (ι → Hs m) → Cl :=
  ∑ d, .mulLeft Cl (q d) ∘ₗ hasseDerivMulti (d · |>.1) ∘ₗ slashes k h

theorem movingJetCombination_apply (k K h q f) (z : ι → Hs m) : movingJetCombination k K h q f z = ∑ d, q d z * hasseDerivMulti (d · |>.1) (slashes k h f) z := by simp [movingJetCombination]

variable (ι m) in
theorem exists_trials [Nonempty ι] (R : ℕ) : ∃ r > (1 : ℝ≥0), ∀ M : ℕ, ∃ U : Set (ι → SL(m + 1, ℚ_[ℓ])), IsOpen U ∧ 1 ∈ U ∧
    ∀ (σ : Scale) (w η : ι → ℝ) (O : Set (ι → SL(m + 1, ℚ_[ℓ]))), (∀ s, 0 < w s) → (∀ s, w s ≤ M * η s) → (∀ g, ∃ x ∈ O, x⁻¹ * g ∈ U) →
      ∀ y ∈ region (ι → Hs m) R, ∀ (x : ι → Hs m) (n : σ → ℕ) (D : ℝ), IsCount n → ∀ ε > 0, ∀ᶠ 𝕜 in atTop, ∃ (S : Finset O) (R' : ℕ) (c : ℝ), ∀ᶠ i : σ in σ.𝒰,
        ∀ e : ι → Var (Hs m) →₀ ℕ, (∀ s, (e s).degree ≤ n i) → ∃ q : S → (∀ s, Jet (Hs m) (expo (η s) i)) → (ι → Hs m) → Cl,
          (∀ h d, q h d ∈ Sec 𝕜 .univ fun z => size c i * height z ^ expo ε i) ∧ ∀ f ∈ Sec 𝕜 (region _ R') (canonicalWeightNorm fun s => expo (w s) i),
            ∀ z : ι → Hs m, (∀ s, spread (y s) (z s) ≤ r) → ‖hasseDerivMulti e f x - ∑ h : S, movingJetCombination (fun s => expo (w s) i) _ h (q h) f z‖₊ ≤ size D i := by
  obtain ⟨p, eR, h⟩ := Params.exists_reduces m (Nat.le_add_left 1 R)
  refine ⟨p.r ⊓ ℓ, lt_min h.one_lt one_lt_ell, fun M => ?_⟩
  obtain ⟨U, o, one, all⟩ := h.exists_spansAll ι M
  refine ⟨U, o, one, fun σ w η O pw thick dense y ry x n D count ε pε => ?_⟩
  filter_upwards [eventually_all.2 fun s => (Coef.eventually_has (y s)).and (Coef.eventually_has (x s))] with 𝕜 has
  have ry' (s) : y s ∈ region _ p.R := region_mono (by omega) (mem_region_pi.1 ry s)
  obtain ⟨R₁, rx⟩ := exists_region x
  have total := isCount_sum (σ := σ) (ι := ι)
  obtain ⟨c₁, b₁⟩ := (total w).pow_le_size (1 ⊔ (p.C ⊔ (ℓ : ℝ≥0) ^ (R₁ * (m + 1))))
  obtain ⟨c₂, b₂⟩ := count.pow_le_size ((ℓ : ℝ≥0) ^ (R₁ + 1))
  obtain ⟨S, c, span⟩ := h.spans ry' (has · |>.1) pw (all σ 𝕜 y w η O ry' (has · |>.1) pw thick dense (D - 1 - Fintype.card ι * (c₁ + (c₁ + c₂))))
    isCompact_empty R₁ (c₁ + c₂) (Fintype.card ι * (c₁ + (c₁ + c₂)))
  obtain ⟨R₂, span, le, maps⟩ := (span.and ((eventually_ge_atTop R₁).and (eventually_all.2 fun h : S => eventually_slashes h.1.1 p.R))).exists
  obtain ⟨c₃, b₃⟩ := (total w).pow_le_size ((ℓ : ℝ≥0) ^ (p.R * (m + 1)))
  obtain ⟨c₄, b₄⟩ := (total η).pow_le_size ((ℓ : ℝ≥0) ^ (p.R + 1))
  obtain ⟨c', slow⟩ := runge (σ := σ) (ι → Hs m) 𝕜 p.R c (D - (c₃ + c₄)) pε
  obtain ⟨C, pure⟩ := exists_le_of_sect ι 𝕜 m R₂
  refine ⟨S, R₂, c', ?_⟩
  filter_upwards [span, b₁, b₂, b₃, b₄, slow, mul_size_le C (sub_one_lt D)] with i span b₁ b₂ b₃ b₄ slow const e deg
  replace b₁ (s) {a} (l : a ≤ p.C ⊔ (ℓ : ℝ≥0) ^ (R₁ * (m + 1))) : a ^ expo (w s) i ≤ size c₁ i :=
    (pow_le_pow (le_sup_of_le_right l) le_sup_left (single_le_sum_of_canonicallyOrdered (f := fun s => expo (w s) i) (mem_univ s))).trans b₁
  obtain ⟨q, crude, near⟩ := ((span _ ⟨fun s f _ => hasse (e s) f (x s), ⟨fun _ => size (c₁ + (c₁ + c₂)) i, by simp [size_pow], fun s =>
    .inr ⟨_, le_rfl, by grw [b₁ s le_sup_left, ← size_add], ⟨fun _ _ => by ext; simp, fun _ _ => by ext; simp⟩, fun f k => by
      have ⟨u, v⟩ := hasse_mem (sect_le k) (e s)
      have : ‖hasse (e s) f (x s)‖₊ ≤ size (c₁ + c₂) i := (v _ (mem_region_pi.1 rx s)).trans (size_add c₁ c₂ i ▸
        mul_le_mul' (b₁ s le_sup_right) ((pow_le_pow_right₀ (one_le_pow₀ one_lt_ell.le) (deg s)).trans b₂))
      exact ⟨⟨isFn_const (u.apply_mem (has s).2), fun _ _ => this⟩, fun _ _ => this⟩⟩⟩, rfl⟩)).exists_sum
  choose q' rate close using fun h d => slow _ (crude h d)
  refine ⟨q', rate, fun f k z l => ?_⟩
  have rz : z ∈ region _ p.R := mem_region_pi.2 fun s => mem_region_iff_height.2 <| by
    grw [height_le_spread (y s), l, inf_le_right, mem_region_iff_height.1 (mem_region_pi.1 ry s), eR, pow_succ']
  have bd {f} (k : f ∈ Sec 𝕜 (region _ R₂) (canonicalWeightNorm fun s => expo (w s) i)) (h : S) (d : ∀ s, Jet (Hs m) (expo (η s) i)) :
      ‖hasseDerivMulti (d · |>.1) (slashes (fun s => expo (w s) i) h f) z‖₊ ≤ size (c₃ + c₄) i :=
    ((hasseDerivMulti_mem (canonicalWeightNorm_le (maps h _ _ f k)) (sum_le_sum fun s _ => (d s).2.le)).2 z rz).trans (size_add c₃ c₄ i ▸ mul_le_mul' b₃ b₄)
  rw [← sub_add_sub_cancel _ (∑ h : S, movingJetCombination (fun s => expo (w s) i) _ h (q h) f z)]
  refine nnnorm_add_le_of_le (le_trans ?_ const) ?_
  · have := pure (.proj x ∘ₗ hasseDerivMulti e - ∑ h : S, .proj z ∘ₗ movingJetCombination (fun s => expo (w s) i) _ h (q h)) _ (size (D - 1) i) ?_ (fun v a => ?_) f k
    · simpa [-univ_eq_attach] using this
    · simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, movingJetCombination_apply]
      exact ⟨_, fun f k => nnnorm_sub_le_of_le
        (le_sup_of_le_left ((hasseDerivMulti_mem (canonicalWeightNorm_le k) le_rfl).2 x (region_mono le rx))) (le_sup_of_le_right (b := size c i * size (c₃ + c₄) i)
          (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun h _ => IsUltrametricDist.nnnorm_sum_le_of_forall_le fun d _ =>
            (nnnorm_mul ..).trans_le (mul_le_mul' ((crude h d).2 z (region_mono p.R.le_succ rz)) (bd k h d))))⟩
    · simpa [movingJetCombination_apply, slashes_outer, hasseDerivMulti_outer fun s => isFn_slash (a s).1 _ _, hasseDerivMulti_outer (a · |>.1), tens, -univ_eq_attach]
        using near v (fun s _ => a s) z fun s _ => ⟨mem_region_pi.1 rz s, (l s).trans inf_le_left⟩
  simp only [movingJetCombination_apply, ← sum_sub_distrib, ← sub_mul]
  exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun h _ => IsUltrametricDist.nnnorm_sum_le_of_forall_le fun d _ => by
    grw [nnnorm_mul, close h d z rz, bd k, ← size_add, sub_add_cancel]

end

end SteinbergForms.Factor.Forms
