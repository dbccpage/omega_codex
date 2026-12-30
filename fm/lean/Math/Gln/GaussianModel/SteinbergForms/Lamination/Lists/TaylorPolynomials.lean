import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Jets.NormDetection
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Factors
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.ChainRule
import Gln.GaussianModel.SteinbergForms.HalfSpace.OnePrime

noncomputable section
namespace SteinbergForms.Lam.Lists
open SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam Maass Filter Topology Finset Function IsUltrametricDist
open MvPowerSeries (coeff)
open scoped NNReal

variable [SteinbergRankThree.Datum] {σ : Scale} {P : Type} [Leaf P] {𝕜 : Coef} {D : Finset (Var P →₀ ℕ)} {f g : P → Cl} {y z : P} {φ : P → P} {B : ℝ≥0}
  {d e : Var P →₀ ℕ}

def expand (D : Finset (Var P →₀ ℕ)) (y : P) (f : P → Cl) (z : P) : Cl := ∑ d ∈ D, coeff d (Half.taylor y f) * monomialAt y d z

theorem isFn_monomial (k : IsFn 𝕜 φ) (d) : IsFn 𝕜 fun z => monomialAt (φ z) d z := .prod fun v _ => ((isFn_coord v).sub ((isFn_coord v).comp k)).pow _

theorem isLinear_expand (k : IsFn 𝕜 φ) (D) : IsLinear 𝕜 fun f z => expand D (φ z) f z :=
  ⟨fun h => .sum fun d _ => ((h.coeff_taylor d).comp k).mul (isFn_monomial k d), fun a b => by ext; simp [expand, a.taylor_add b, add_mul, sum_add_distrib],
    fun _ a => by ext; simp [expand, a.taylor_smul, mul_sum, mul_assoc]⟩

theorem taylor_expand (D) (y : P) (f) : Half.taylor y (expand D y f) = ∑ d ∈ D, coeff d (Half.taylor y f) • .monomial d 1 := by
  obtain ⟨𝕜, k⟩ := (Coef.eventually_has y).exists
  exact (HasTaylor.sum fun d _ => ((isFn_monomialAt k d).hasTaylor y).smul _).eq.trans (by simp)

theorem coeff_expand (m : d ∈ D) : coeff d (Half.taylor y (expand D y f)) = coeff d (Half.taylor y f) := by
  classical simp [taylor_expand, MvPowerSeries.coeff_monomial, m]

theorem expand_eq_iff : expand D y f = expand D y g ↔ ∀ d ∈ D, coeff d (Half.taylor y f) = coeff d (Half.taylor y g) :=
  ⟨fun e d m => by rw [← coeff_expand m, e, coeff_expand m], fun h => funext fun _ => sum_congr rfl fun d m => by rw [h d m]⟩

@[simp] theorem expand_zero : expand D y 0 = 0 := by ext; simp [expand]

theorem coeff_le_of_zero (m : y ∈ region P 0) (h : f ∈ Sec 𝕜 (region P 0) fun _ => B) (d) : ‖coeff d (Half.taylor y f)‖₊ ≤ B := by
  simpa only [Dim.series_eq h.1] using Dim.coeff_le m h d

theorem expand_le (h : f ∈ Sec 𝕜 (region P 0) fun _ => B) (a : y ∈ region P 0) (b : z ∈ region P 0) : ‖expand D y f z‖₊ ≤ B :=
  nnnorm_sum_le_of_forall_le fun d _ => by simpa using mul_le_mul' (coeff_le_of_zero a h d) (Dim.monomial_le a b d)

def entry (g : P → Cl) (φ : P → P) (y : P) (d e : Var P →₀ ℕ) : Cl := coeff d (Half.taylor y fun z => g z * monomialAt (φ y) e (φ z))

theorem coeff_subst (h : IsFn 𝕜 f) (a : IsFn 𝕜 g) (b : IsFn 𝕜 φ) (y d) : coeff d (Half.taylor y fun z => g z * f (φ z)) =
    ∑ e : Jet P (d.degree + 1), coeff e.1 (Half.taylor (φ y) f) * entry g φ y d e.1 := by
  obtain ⟨𝕜', l, k⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_has (φ y))).exists
  replace h := h.mono l; replace a := a.mono l; replace b := b.mono l
  have := taylorPoly_mul (f' := taylorPoly _ _ _ ∘ φ) a (((isLinear_taylorPoly k (d.degree + 1)).isFn h).comp b) (d.degree + 1) y
  rw [taylorPoly_comp h b, taylorPoly_mul (f' := f ∘ φ) a (h.comp b)] at this
  refine (congrFun (taylorPoly_eq_iff.1 this) ⟨d, by simp⟩).trans ?_
  have e := congrArg (coeff d) (HasTaylor.sum (s := univ) fun (e : Jet P (d.degree + 1)) _ =>
    ((a.mul ((isFn_monomialAt k e.1).comp b)).hasTaylor y).smul (coeff e.1 (Half.taylor (φ y) f))).eq
  rw [map_sum] at e
  refine .trans (congrArg (coeff d <| Half.taylor y ·) (funext fun z => ?_)) e
  simp [taylorPoly, jetOf, mul_sum, mul_left_comm]

theorem entry_eq_zero (a : IsFn 𝕜 g) (b : IsFn 𝕜 φ) (l : d.degree < e.degree) : entry g φ y d e = 0 := by
  obtain ⟨𝕜', u, k⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_has (φ y))).exists
  refine (coeff_subst (isFn_monomialAt k e) (a.mono u) (b.mono u) y d).trans (sum_eq_zero fun c _ => ?_)
  have : c.1 ≠ e := fun h => by have := h ▸ c.2; omega
  simp [MvPowerSeries.coeff_monomial_ne this]

variable {ι : Type} [Fintype ι]

theorem entry_pi {g : ι → P → Cl} {φ : ι → P → P} (a : ∀ b, IsFn 𝕜 (g b)) (c : ∀ b, IsFn 𝕜 (φ b)) (y : ι → P) (d e) :
    entry (fun z : ι → P => ∏ b, g b (z b)) (fun z b => φ b (z b)) y d e = ∏ b, entry (g b) (φ b) (y b) (d.split b) (e.split b) := by
  obtain ⟨𝕜', l, k⟩ := ((eventually_ge_atTop 𝕜).and (eventually_all.2 fun b => Coef.eventually_has (φ b (y b)))).exists
  refine .trans (congrArg (coeff d <| Half.taylor y ·) (funext fun z => ?_))
    (IsFn.coeff_taylor_pi (fun b => ((a b).mono l).mul ((isFn_monomialAt (k b) (e.split b)).comp ((c b).mono l))) y d)
  simp [prod_mul_distrib, monomialAt, Fintype.prod_sigma, Finsupp.split_apply]

theorem coeff_update [DecidableEq ι] {f : (ι → P) → Cl} (h : IsFn 𝕜 f) {d : Var (ι → P) →₀ ℕ} {o} (e : d.split o = 0) (y : ι → P) :
    coeff d (Half.taylor y fun z => f (update z o (y o))) = coeff d (Half.taylor y f) := by
  obtain ⟨𝕜', l, p⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_has (y o))).exists
  have u {f} (h : IsFn 𝕜' f) : IsFn 𝕜' fun z : ι → P => (f (update z o (y o)) : Cl) :=
    h.comp (isFn_pi fun b => by simp only [update_apply]; split_ifs; exacts [isFn_point p, isFn_apply b])
  refine outer_induction (P := fun _ : ι => P) (f := f) (h.mono l) (fun c _ f h => ?_) fun f g h k a b => ?_
  swap; · simp only [Pi.add_apply, (u h).taylor_fun_add (u k), h.taylor_add k, map_add, a, b]
  replace h (b) : IsFn 𝕜' (f b) := (h b).mono bot_le
  have k (b) : IsFn 𝕜' fun z => f b (if b = o then y o else z) := by split_ifs; exacts [(h b).comp (isFn_point p), h b]
  simp only [Pi.smul_apply, smul_eq_mul, (u (isFn_outer h)).taylor_const_mul, (isFn_outer h).taylor_smul, map_smul]; congr 1
  refine Eq.trans (by simp only [outer, update_apply]) <| (IsFn.coeff_taylor_pi k y d).trans <| .trans (prod_congr rfl fun b _ => ?_) (IsFn.coeff_taylor_pi h y d).symm
  split_ifs with n
  · subst n; simp [e, (h b).constantCoeff_taylor]
  · rfl

def IsShort (D : σ → Finset (Var P →₀ ℕ)) : Prop := ∃ n, IsCount n ∧ ∀ i, ∀ d ∈ D i, d.degree ≤ n i

structure IsShape (D : σ → Finset (Var P →₀ ℕ)) (r : ℝ) : Prop where
  short : IsShort D
  tendsto : Tendsto (fun i => (#(D i) / σ.N i ^ Fintype.card (Var P) : ℝ)) σ.𝒰 (𝓝 r)

variable {A A' C : σ → Finset (Var P →₀ ℕ)} {r r' c : ℝ}

theorem IsShort.le (h : IsShort A) (R S) : ∃ t, ∀ᶠ i in σ.𝒰, ∀ y ∈ region P R, ∀ 𝕜, ∀ f ∈ Sec 𝕜 (region P R) 1, ∀ z ∈ region P S,
    ‖expand (A i) y f z‖₊ ≤ size t i := by
  obtain ⟨n, c, l⟩ := h
  refine (c.pow_le_size (ℓ ^ (R + 1 + (R + S)))).imp fun t h => h.mono fun i h y a 𝕜 f m z b => nnnorm_sum_le_of_forall_le fun d k => ?_
  refine (taylor_term_le (B := 1) m a d z).trans (le_trans ?_ ((pow_le_pow_right₀ (one_le_pow₀ one_lt_ell.le) (l i d k)).trans h))
  rw [one_mul, pow_add _ (R + 1)]; gcongr
  refine pi_nnnorm_le_iff.2 fun v => ?_
  rw [Pi.sub_apply, sub_eq_add_neg]
  exact (nnnorm_add_le_max ..).trans (max_le ((region_mono (by omega) b).1 v) ((nnnorm_neg _).trans_le ((region_mono (by omega) a).1 v)))

theorem IsShort.isOper (h : IsShort A) (k : IsFn 𝕜 φ) : IsOper fun i f z => expand (A i) (φ z) f z :=
  ⟨⟨𝕜, .of_forall fun _ _ l => isLinear_expand (k.mono l) _⟩, fun R => (k.exists_mapsTo R).imp fun R' r => (h.le R' R).imp fun _ h =>
    h.mono fun _ h 𝕜 f m z b => h _ (r b) 𝕜 f m z b⟩

theorem IsShape.isProjection (h : IsShape A r) (y : P) : IsProjection (fun i => expand (A i) y) r := by
  classical
  obtain ⟨𝕜, k⟩ := (Coef.eventually_has y).exists
  refine ⟨h.1.isOper (isFn_point k), (exists_region y).imp fun R m S => (h.1.le R S).imp fun _ h => h.mono fun _ h => h y m, 𝕜, (A ·), inferInstance,
    fun _ d => monomialAt y d.1, by simpa using h.2, .of_forall fun i => ⟨Fintype.linearIndependent_iff.2 fun v h d => ?_,
    fun d => ⟨isFn_monomialAt k _, ?_⟩, fun _ f _ => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun d => coeff d.1 (Half.taylor y f), ?_⟩⟩⟩
  · simpa [Dim.series_eq (isFn_monomialAt k _), MvPowerSeries.coeff_monomial] using congr(coeff d.1 (Dim.series y $h))
  · ext; simp [expand, MvPowerSeries.coeff_monomial]
  · ext; rw [expand, ← sum_coe_sort (A i), Finset.sum_apply]; rfl

theorem IsShape.empty : IsShape (fun _ : σ => (∅ : Finset (Var P →₀ ℕ))) 0 := ⟨⟨_, .const 0, by simp⟩, by simp⟩

theorem IsShape.union [DecidableEq (Var P)] (a : IsShape A r) (b : IsShape A' r') (h : IsShape C c) (e : ∀ᶠ i in σ.𝒰, A i ∩ A' i = C i) :
    IsShape (fun i => A i ∪ A' i) (r + r' - c) := by
  obtain ⟨⟨n, p, l⟩, n', q, k⟩ := And.intro a.1 b.1
  refine ⟨⟨_, p.add q, fun i => forall_mem_union.2 ⟨fun d m => le_add_right (l i d m), fun d m => le_add_left (k i d m)⟩⟩,
    ((a.2.add b.2).sub h.2).congr' (e.mono fun i e => ?_)⟩
  dsimp only; rw [cast_card_union, e]; ring

variable (P) in
def lowJets (n : ℕ) : Finset (Var P →₀ ℕ) := (univ : Finset (Jet P n)).map (.subtype _)

@[simp] theorem mem_lowJets {n} : d ∈ lowJets P n ↔ d.degree < n :=
  Finset.mem_map.trans ⟨by rintro ⟨d, -, rfl⟩; exact d.2, fun l => ⟨⟨d, l⟩, mem_univ (α := Jet P n) _, rfl⟩⟩

theorem IsShape.low {t : ℝ} (p : 0 < t) : IsShape (fun i : σ => lowJets P (expo t i)) (t ^ Fintype.card (Var P) / (Fintype.card (Var P)).factorial) :=
  ⟨⟨_, .expo t, fun _ _ m => (mem_lowJets.1 m).le⟩, (tendsto_card_jet (tendsto_exponent_div p.le) p).congr fun _ => by congr 2; exact (card_map _).symm⟩

variable [DecidableEq ι]

def piJets (D : ι → Finset (Var P →₀ ℕ)) : Finset (Var (ι → P) →₀ ℕ) := (Fintype.piFinset D).map Finsupp.sigmaFinsuppEquivPiFinsupp.symm.toEmbedding

@[simp] theorem mem_piJets {D : ι → Finset (Var P →₀ ℕ)} {d} : d ∈ piJets D ↔ ∀ b, d.split b ∈ D b := mem_map_equiv.trans Fintype.mem_piFinset

theorem card_piJets (D : ι → Finset (Var P →₀ ℕ)) : #(piJets D) = ∏ b, #(D b) := by simp [piJets]

theorem expand_low (n) : expand (lowJets P n) = taylorPoly n := funext₃ fun _ _ _ => sum_map ..

theorem expand_outer {f : ι → P → Cl} (h : ∀ b, IsFn 𝕜 (f b)) (D y z) :
    expand (piJets D) y (fun z : ι → P => ∏ b, f b (z b)) z = ∏ b, expand (D b) (y b) (f b) (z b) := by
  simp only [expand, prod_univ_sum]
  refine sum_equiv Finsupp.sigmaFinsuppEquivPiFinsupp (fun _ => mem_map_equiv) fun d _ => ?_
  rw [IsFn.coeff_taylor_pi h, prod_mul_distrib]; congr 1
  simp [monomialAt, Fintype.prod_sigma]

theorem coeff_onFactor {f : (ι → P) → Cl} (h : IsFn 𝕜 f) {d : Var (ι → P) →₀ ℕ} {b} (m : d.split b ∈ D) (y : ι → P) :
    coeff d (Half.taylor y (onFactor b (expand D (y b)) f)) = coeff d (Half.taylor y f) := by
  obtain ⟨𝕜', l, p⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_has (y b))).exists
  have a (𝕜) (l : 𝕜 ≥ 𝕜') : IsLinear 𝕜 (expand D (y b)) := isLinear_expand ((isFn_point p).mono l) D
  have u := isLinear_onFactor (P := fun _ : ι => P) (a := b) a le_rfl
  refine outer_induction (P := fun _ : ι => P) (f := f) (h.mono l) (fun c i f h => ?_) fun f g h k a b => ?_
  swap; · simp only [u.add h k, (u.isFn h).taylor_add (u.isFn k), h.taylor_add k, map_add, a, b]
  replace h (b) : IsFn 𝕜' (f b) := (h b).mono bot_le
  rw [u.smul i (isFn_outer h), (u.isFn (isFn_outer h)).taylor_smul, (isFn_outer h).taylor_smul, map_smul, map_smul,
    onFactor_outer (P := fun _ : ι => P) a (h b)]
  refine congrArg _ <| (IsFn.coeff_taylor_pi ((forall_update_iff f fun _ g => IsFn 𝕜' g).2 ⟨(a _ le_rfl).isFn (h b), fun c _ => h c⟩) y d).trans <|
    .trans (prod_congr rfl fun c _ => ?_) (IsFn.coeff_taylor_pi h y d).symm
  obtain rfl | n := eq_or_ne c b
  · rw [update_self]; exact coeff_expand m
  · rw [update_of_ne n]

theorem IsShort.pi {A : ι → σ → Finset (Var P →₀ ℕ)} (h : ∀ b, IsShort (A b)) : IsShort fun i => piJets (A · i) := by
  choose n c l using h
  refine ⟨∑ b, n b, sum_induction _ IsCount (fun _ _ => .add) (.const 0) fun b _ => c b, fun i d m => ?_⟩
  rw [Finsupp.degree_eq_sum, Finset.sum_apply]
  exact (Fintype.sum_sigma _).trans_le (sum_le_sum fun b _ => by simpa [Finsupp.degree_eq_sum, Finsupp.split_apply] using l b i _ (mem_piJets.1 m b))

omit [DecidableEq ι] in
theorem pow_card_pi (x : ℝ) : x ^ Fintype.card (Var (ι → P)) = ∏ _ : ι, x ^ Fintype.card (Var P) := by
  rw [prod_pow_eq_pow_sum]; exact congrArg _ Fintype.card_sigma

theorem IsShape.pi {A : ι → σ → Finset (Var P →₀ ℕ)} {r : ι → ℝ} (h : ∀ b, IsShape (A b) (r b)) : IsShape (fun i => piJets (A · i)) (∏ b, r b) :=
  ⟨.pi fun b => (h b).1, (tendsto_finsetProd _ fun b _ => (h b).2).congr fun i => by rw [pow_card_pi, card_piJets, prod_div_distrib, Nat.cast_prod]⟩

end SteinbergForms.Lam.Lists
