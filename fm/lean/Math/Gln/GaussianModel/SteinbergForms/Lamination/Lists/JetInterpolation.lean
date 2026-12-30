import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.BoxInterpolation
import Gln.GaussianModel.SteinbergForms.HalfSpace.VertexSections
import Gln.GaussianModel.SteinbergForms.Lamination.Lists.PullbackJets

noncomputable section

namespace SteinbergForms.Lam.Lists

open SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam Function Filter Topology Finset Maass
open MvPowerSeries (coeff)
open scoped NNReal

variable [SteinbergRankThree.Datum] {𝔪 : ℕ} {σ : Scale} {I : Type} [Fintype I]

variable (σ) in
def TakesJets (Z : Finset (Hs 𝔪)) (w a : I → ℝ) : Prop := (∀ p ∈ Z, p ∈ region (Hs 𝔪) 0) ∧
  ∃ c > 0, ∀ᶠ 𝕜 in atTop, ∀ᶠ i : σ in σ.𝒰, ∀ h : Hs 𝔪 → Integral 𝕜 (region (I → Hs 𝔪) 0),
    ∃ f ∈ Sec 𝕜 .univ fun z : I → Hs 𝔪 => (∏ b, canon (z b) ^ expo (w b) i) * ∏ b, (height (z b))⁻¹ ^ expo c i,
      ∀ p ∈ Z, SteinbergRankThree.Lam.Lists.Flat 𝕜 (fun b => expo (a b) i) (fun _ => p) (f - h p)

theorem prod_offset_le [DecidableEq I] {o : I} {n k : I → ℕ} (a : ∀ b ≠ o, n b ≤ k b) (s : ∑ b ∈ {o}ᶜ, k b ≤ k o) (z : I → Hs 𝔪) :
    ∏ b, (1 ⊔ ‖coord (z b) - coord (z o)‖₊) ^ n b ≤ ∏ b, height (z b) ^ k b := by
  rw [Fintype.prod_eq_mul_prod_compl o, Fintype.prod_eq_mul_prod_compl o, sub_self, nnnorm_zero, max_eq_left zero_le_one, one_pow, one_mul]
  grw [← pow_le_pow_right₀ (one_le_height (z o)) s, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_le_prod fun b m => (pow_le_pow_right₀ le_sup_left (a b (by simpa using m))).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left' (sup_le (one_le_mul (by simp) (by simp)) (pi_nnnorm_le_iff.2 fun j => ?_)) _
  rw [Pi.sub_apply, sub_eq_add_neg]
  exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (le_mul_of_one_le_of_le (by simp) (coord_le_height ..))
    (le_mul_of_le_of_one_le (by simpa using coord_le_height ..) (by simp)))

variable (σ) in
theorem exists_takesJets {chi : ℝ} (packs : Packs 𝔪 chi) : ∃ M > (0 : ℝ), ∀ χ < chi, ∀ᶠ η in 𝓝[>] 0, ∃ Z : Finset (Hs 𝔪), 𝔪.factorial * χ < #Z * η ^ 𝔪 ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] (o : I) {w a k : I → ℝ}, (∀ b, 0 ≤ a b) → (∀ b ≠ o, a b + a o ≤ k b) → ∑ b ∈ {o}ᶜ, k b ≤ k o →
      (∀ b, M * k b < w b) → a o < η * ∑ b, (w b - M * k b) → TakesJets σ Z w a := by
  obtain ⟨M, sp⟩ : ∃ M : ℕ, ∀ z : Hs 𝔪, ‖standardVertexPeak z‖₊ * height z ≤ canon z ^ M :=
    ⟨_, fun z => (div_le_one (by simp)).1 ((div_mul_eq_mul_div ..).ge.trans (spike_mul_height z))⟩
  refine ⟨M + 1, by positivity, fun χ l => ?_⟩
  obtain ⟨c, pc, h⟩ := packs ((chi - χ) / 2) (by linarith)
  filter_upwards [h, self_mem_nhdsWithin] with η ⟨𝕜₀, Z, u, r, _, n₀, h⟩ (q : 0 < η)
  refine ⟨Z, by rw [← lt_div_iff₀' (by positivity)]; linarith, fun {I} _ _ o w a k pa ak ko kw ao => ⟨(r · · |>.1), ?_⟩⟩
  have pk (b) : 0 ≤ k b := by
    have (b) (n : b ≠ o) := (add_nonneg (pa b) (pa o)).trans (ak b n)
    exact (eq_or_ne b o).elim (· ▸ (sum_nonneg fun b m => this b (by simpa using m)).trans ko) (this b)
  let v (b) := w b - M * k b
  have vw (b) : w b - (M + 1) * k b ≤ v b := by simp only [v]; linarith [pk b]
  have pv (b) : 0 < v b := (sub_pos.2 (kw b)).trans_le (vw b)
  replace ao : a o < η * ∑ b, v b := ao.trans_le (mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => vw b) q.le)
  obtain ⟨d, dv, pd⟩ := ((eventually_all.2 fun b => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (mul_pos pc (pv b)))).and
    (eventually_mem_nhdsWithin (s := .Ioi 0))).exists
  have T (b) := tendsto_exponent_div (σ := σ) (pv b).le
  refine ⟨d, pd, (eventually_ge_atTop 𝕜₀).mono fun 𝕜 g => ?_⟩
  filter_upwards [eventually_all.2 fun b => (tendsto_exponent_atTop (σ := σ) (pv b)).eventually_ge_atTop n₀,
    eventually_all.2 fun b => (tendsto_exponent_div pd.le).eventually_lt ((T b).const_mul c) (dv b),
    (tendsto_exponent_div (pa o)).eventually_lt ((tendsto_finsetSum _ fun b _ => T b).const_mul η) ao,
    eventually_all.2 fun b => scaledExponent_add (σ := σ) (pv b).le (mul_nonneg M.cast_nonneg (pk b)),
    eventually_all.2 fun b => eventually_exponent_nat_mul (σ := σ) M (k b), eventually_all.2 fun b => scaledExponent_add (σ := σ) (pa b) (pa o),
    eventually_all.2 fun b => eventually_imp_distrib_left.2 fun n => scaledExponent_mono (σ := σ) (ak b n), scaledExponent_mono ko,
    scaledExponent_sum (S := {o}ᶜ) fun b _ => pk b] with i i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈ i₉ H
  have N : (0 : ℝ) < σ.N i := by exact Nat.cast_pos.2 ((σ.base_pos i).trans_le (σ.base_le i))
  simp only [← sum_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right N] at i₂ i₃
  let Θ (z : I → Hs 𝔪) := ∏ b, standardVertexPeak (z b) ^ expo (k b) i
  have m : Θ⁻¹ ∈ Integral 𝕜 (region _ 0) := ⟨by simp only [Θ, Pi.inv_def, ← prod_inv_distrib, ← inv_pow]; exact .prod fun b _ => (isInv_spike.isFn.comp (isFn_apply b)).pow _,
    fun z m => by simp [Θ, nnnorm_spike (mem_region_pi.1 m _)]⟩
  obtain ⟨f, A, B⟩ := SteinbergRankThree.Lam.Lists.exists_flat (a := fun b => expo (a b) i) o (Z := Z) (fun p m => ⟨(r p m).1, fun j => g ((r p m).2 j)⟩)
    (τ := fun b z => (canon z * (height z)⁻¹ ^ c) ^ expo (v b) i)
    (fun b z m => by simp [canon_of_mem_region m, le_antisymm (mem_region_iff_height.1 m) (by simp)])
    (fun A => (h 𝕜 g I _ i₁ A).imp fun f x => ⟨x.1, fun p m d l => x.2 p m d (by push_cast; exact (Nat.cast_lt.2 l).trans i₃)⟩) (H · * ⟨_, m⟩)
  have θ : IsFn 𝕜 Θ := by is_fn
  refine ⟨f * Θ, ⟨A.1.mul θ, fun z _ => ?_⟩, fun p m => ?_⟩
  · grw [Pi.mul_apply, nnnorm_mul, A.2 z trivial]; dsimp only
    grw [prod_offset_le (k := fun b => expo (k b) i) (fun b n => i₆ b ▸ i₇ b n) (i₉ ▸ i₈)]
    simp only [Θ, nnnorm_prod, nnnorm_pow, ← prod_mul_distrib]
    refine prod_le_prod fun b _ => ?_
    grw [mul_assoc, ← mul_pow, mul_comm (height _), sp, mul_pow, ← pow_mul, mul_right_comm, ← pow_add, ← i₅, ← i₄, ← NNReal.rpow_mul_natCast,
      NNReal.rpow_le_rpow_of_exponent_ge (by simp) (inv_le_one_of_one_le₀ (by simp)) (i₂ b).le]
    simp [v]
  · convert (B p m).mul θ using 1; ext z
    have : Θ z ≠ 0 := prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (spike_ne_zero _)
    simp [sub_mul, this]

variable (σ) in
def Interpolates (Z : Finset (Pair 𝔪)) (w a : I → Width) : Prop := (∀ p ∈ Z, p ∈ region _ 0) ∧
  ∃ c > 0, ∀ᶠ 𝕜 : Coef in atTop, ∀ᶠ i : σ in σ.𝒰, ∀ A : Pair 𝔪 → (Var (I → Pair 𝔪) →₀ ℕ) → 𝕜.int,
    ∃ f ∈ Sec 𝕜 .univ fun z : I → Pair 𝔪 => wt (widthExponents w i) z * ∏ b, (height (z b))⁻¹ ^ expo c i,
      ∀ p ∈ Z, ∀ d : Var (I → Pair 𝔪) →₀ ℕ, (∀ b e, orders (d.split b) e < expo (a b e) i) → coeff d (Half.taylor (fun _ => p) f) = A p d

def column (d : Var (I → Pair 𝔪) →₀ ℕ) (e : Fin 2) : Var (I → Hs 𝔪) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => d ⟨v.1, e, v.2⟩

theorem coeff_columns {𝕜} {f : Fin 2 → (I → Hs 𝔪) → Cl} (h : ∀ e, IsFn 𝕜 (f e)) (y : I → Pair 𝔪) (d) :
    coeff d (Half.taylor y fun z => ∏ e, f e (z · e)) = ∏ e, coeff (column d e) (Half.taylor (y · e) (f e)) := by
  let E : Var (Fin 2 → I → Hs 𝔪) ≃ Var (I → Pair 𝔪) := ⟨fun v => ⟨v.2.1, v.1, v.2.2⟩, fun v => ⟨v.2.1, v.1, v.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have k := MvPowerSeries.coeff_embDomain_rename E.toEmbedding (Half.taylor (swap y) (outer f)) (d.equivMapDomain E.symm)
  rw [show (d.equivMapDomain E.symm).embDomain E.toEmbedding = d from Finsupp.ext fun v => Finsupp.embDomain_apply_self E.toEmbedding _ (E.symm v)] at k
  refine (congrArg _ ((isFn_outer h).taylor_rename (φ := fun z : I → Pair 𝔪 => swap z) (by unfold swap; is_fn) E (fun _ _ => rfl) y)).trans <| k.trans <|
    (IsFn.coeff_taylor_pi h _ _).trans (prod_congr rfl fun e _ => congrArg (coeff · _) (Finsupp.ext fun v => Finsupp.split_apply ..))

theorem Interpolates.pi {Z : Fin 2 → Finset (Hs 𝔪)} {w a : I → Width} (h : ∀ e, TakesJets σ (Z e) (w · e) (a · e)) : Interpolates σ (Fintype.piFinset Z) w a := by
  classical
  choose r c p h using h
  refine ⟨fun p m => mem_region_pi.2 fun e => r e _ (Fintype.mem_piFinset.1 m e), _, Width.Pos.least (w := c) p, ?_⟩
  filter_upwards [eventually_all.2 h, eventually_all.2 fun e => (Z e).eventually_all.2 fun p _ => Coef.eventually_has fun _ : I => p] with 𝕜 h has
  filter_upwards [eventually_all.2 h, eventually_all.2 fun e => scaledExponent_mono (σ := σ) (Width.least_le c e)] with i h l A
  choose! f s k using fun e p (m : p ∈ Z e) d => h e fun q => if q = p then ⟨monomialAt (fun _ => p) d, isFn_monomialAt (has e p m) d,
    fun z k => by simpa using Dim.monomial_le (mem_region_pi.2 fun _ => r e p m) k d⟩ else 0
  let D := piJets fun b => staircaseJets 𝔪 {a b} i
  let F (x : Pair 𝔪 × _) (z : I → Pair 𝔪) : Cl := ∏ e, f e (x.1 e) (column x.2 e) (z · e)
  have mem {x} (m : x ∈ Fintype.piFinset Z ×ˢ D) := Fintype.mem_piFinset.1 (mem_product.1 m).1
  have fn (x) (m : x ∈ Fintype.piFinset Z ×ˢ D) : IsFn 𝕜 (F x) := .prod fun e _ => (s e _ (mem m e) _).1.comp (by is_fn)
  refine ⟨∑ x ∈ Fintype.piFinset Z ×ˢ D, A x.1 x.2 • F x, sum_mem fun x m => Submodule.smul_mem _ _ ⟨fn x m, fun z _ => ?_⟩, fun q m d u => ?_⟩
  · refine (nnnorm_prod ..).trans_le ((prod_le_prod fun e _ => (s e _ (mem m e) _).2 _ trivial).trans ?_)
    rw [prod_mul_distrib, Finset.prod_comm, Finset.prod_comm (s := (univ : Finset (Fin 2)))]
    refine mul_le_mul_right (prod_le_prod fun b _ => (prod_le_prod fun e _ =>
      pow_le_pow_right_of_le_one' (inv_le_one_of_one_le₀ (one_le_height _)) (l e)).trans ?_) _
    rw [prod_pow, prod_inv_distrib]
    exact pow_le_pow_left' (inv_anti₀ (height_pos _) (height_pi_le.2 ⟨one_le_prod fun _ _ => one_le_height _,
      fun e => single_le_prod (f := fun e => height (z b e)) (fun _ _ => one_le_height _) (mem_univ e)⟩)) _
  have key (x) (n : x ∈ Fintype.piFinset Z ×ˢ D) : coeff d (Half.taylor (fun _ => q) (F x)) = if (q, d) = x then 1 else 0 := by
    have (e : Fin 2) : coeff (column d e) (Half.taylor (fun _ => q e) (f e (x.1 e) (column x.2 e))) = if q e = x.1 e ∧ column d e = column x.2 e then 1 else 0 := by
      have := (k e _ (mem n e) (column x.2 e) _ (Fintype.mem_piFinset.1 m e)).2 (column d e)
        fun b => lt_of_eq_of_lt (congrArg _ (Finsupp.ext fun _ => by simp [Finsupp.split_apply, column])) (u b e)
      rw [(s e _ (mem n e) _).1.taylor_sub (mem_Integral.1 (Subtype.prop _)).1, map_sub, sub_eq_zero] at this
      rw [this]; by_cases c : q e = x.1 e <;> simp [c, MvPowerSeries.coeff_monomial]
    simp only [F, coeff_columns fun e => (s e _ (mem n e) _).1, this, Fintype.prod_boole]
    congr 1
    exact propext ⟨fun h => Prod.ext (funext fun e => (h e).1) (Finsupp.ext fun v => congr($((h v.2.1).2) ⟨v.1, v.2.2⟩)), by rintro rfl; simp⟩
  rw [sum_fn]
  refine (congrArg _ (HasTaylor.sum fun x m => ((fn x m).hasTaylor _).smul (A x.1 x.2)).eq).trans ?_
  rw [map_sum, sum_congr rfl fun x m => by rw [map_smul, key x m, smul_eq_mul, mul_boole], sum_ite_eq_of_mem]
  exact mem_product.2 ⟨m, mem_piJets.2 fun b => mem_staircaseJets.2 ⟨_, mem_singleton_self _, u b⟩⟩

end SteinbergForms.Lam.Lists
