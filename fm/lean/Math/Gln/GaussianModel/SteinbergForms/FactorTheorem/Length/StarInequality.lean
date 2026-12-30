import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.TriangularMatrices
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.TriangularJetGrid

noncomputable section
namespace SteinbergForms.Length
open Filter Topology GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Finset
open Fintype (card)
open Real (logb)
open scoped Polynomial PowerSeries

variable [SteinbergRankThree.Datum] {σ : Scale} {P ι d : Type} [Leaf P] [Fintype ι] [Fintype d] [DecidableEq d] {Y Z : Set P} {u : ℝ → P → ℝ} {η : ℝ}

variable (ι) in
structure Arc where
  toFun : ι → Cl⟦X⟧
  zero (v) : (toFun v).constantCoeff = 0
  int : ∃ 𝕜, ∀ v, SeriesBound₂ 𝕜 1 (toFun v)

namespace Arc
variable (s : Arc ι)

def hom : MvPowerSeries ι Cl →ₐ[Cl] Cl⟦X⟧ := MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero s.zero)

@[simp] theorem hom_X (v) : s.hom (.X v) = s.toFun v := MvPowerSeries.substAlgHom_X ..

theorem coeff_hom (F : MvPowerSeries ι Cl) (n) : (s.hom F).coeff n = ∑ᶠ e, F.coeff e * (e.prod (s.toFun · ^ ·)).coeff n := by
  rw [hom, MvPowerSeries.substAlgHom_apply]; exact MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero s.zero) F _

theorem bound : ∀ᶠ 𝕜 in atTop, ∀ r F, SeriesBound₂ 𝕜 r F → SeriesBound₂ 𝕜 r (s.hom F) := by
  obtain ⟨𝕜₀, int⟩ := s.int
  filter_upwards [eventually_ge_atTop 𝕜₀] with 𝕜 l r F b e
  rw [← PowerSeries.coeff_def rfl, coeff_hom]
  refine finsum_induction _ (.zero (b 0).nonneg) (fun _ _ => .add) fun e => ((b e).mul ?_).mono (mul_one r).le
  exact prod_induction _ (SeriesBound₂ 𝕜 1) (fun _ _ a b => (a.mul b).mono (by simp)) (.monomial .one 0) (fun v _ => (SeriesBound₂.pow (fun d => (int v d).field l) _).mono (by simp)) _

theorem dvd {F : MvPowerSeries ι Cl} {n : ℕ} (h : ∀ e : ι →₀ ℕ, e.degree < n → F.coeff e = 0) : .X ^ n ∣ s.hom F := PowerSeries.X_pow_dvd_iff.2 fun k l => by
  rw [coeff_hom]; refine finsum_eq_zero_of_forall_eq_zero fun e => mul_eq_zero.2 ((lt_or_ge e.degree n).imp (h e) fun g => ?_)
  refine PowerSeries.X_pow_dvd_iff.1 ?_ k (l.trans_le g)
  rw [Finsupp.degree_apply, ← prod_pow_eq_pow_sum]; exact prod_dvd_prod_of_dvd _ _ fun v _ => pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 (s.zero v)) _

def thin {n : σ → ℕ} (l : ∀ᶠ i in σ.𝒰, n i ≤ η * σ.N i) : Thin ι η fun i => Fin (n i) where
  act _ := (toeplitzMatrix _).comp s.hom
  int := s.int.imp fun 𝕜 h i j u v => by rw [AlgHom.comp_apply, hom_X]; exact (h j).toeplitzMatrix_bounded _ u v
  null := l.mono fun i l F z => Matrix.ext fun u v => by
    rw [AlgHom.comp_apply, toeplitzMatrix_apply]
    exact PowerSeries.X_pow_dvd_iff.1 ((s.dvd fun e k => z e ((Nat.cast_lt.2 k).trans_le l)).mul_right _) u u.2

end Arc

theorem Compares.blocks {Θ ε τ κ κ' 𝕜 C T} (h : Compares σ Y Z u Θ ε 𝕜 C T η τ κ κ') {V : σ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [HasChart V]
    {I : Type} [Fintype I] {B} (z : d → P) (y : I → d → P) (ψ : d → Thin (Var P) η V) (φ : I → d → Thin (Var P) η V) (θ : ℝ) (θs s : I → ℝ)
    (U W : Fin B → I → ∀ i, Matrix d d (Matrix (V i) (V i) Cl)) (mz : ∀ a, z a ∈ Y) (t : θ ∈ Set.Icc 0 Θ) (my : ∀ j a, y j a ∈ Y ∧ θs j ∈ Set.Icc 0 Θ)
    (sz : ∀ k j, Sized (θs j + τ - θ - s j) (U k j) ∧ Sized (s j) (W k j)) (err : ∀ k k', k ≤ k' → ∀ f : σ → P → Cl, (∀ i, f i ∈ Integral 𝕜 Z) → Sized (-T) fun i =>
      ∑ j, U k j i * Matrix.diagonal (fun a => (φ j a).at C (y j a) i (f i)) * W k' j i - if k = k' then .diagonal fun a => (ψ a).at C (z a) i (f i) else 0) :
    B * ∑ a, (κ * θ + κ' - u θ (z a) - ε) ≤ ∑ j, ∑ a, (κ * θs j + κ' - u (θs j) (y j a) + ε) := by
  have := h (A := Fin B × d) (I := I × d) (·.1) (z ·.2) (fun j => y j.1 j.2) (ψ ·.2) (fun j => φ j.1 j.2) θ (θs ·.1) (s ·.1) (fun k j i => U k.1 j.1 i k.2 j.2)
    (fun k j i => W k.1 j.1 i j.2 k.2) (fun _ => mz _) t (fun _ => my ..) (fun k j => (sz k.1 j.1).imp (·.map fun _ _ _ _ b => b _ _) (·.map fun _ _ _ _ b => b _ _))
    fun k k' l f m => ((err k.1 k'.1 l f m).map fun _ _ _ _ b => b k.2 k'.2).congr fun i => by
      rw [Matrix.sub_apply, Matrix.sum_apply, Fintype.sum_prod_type]
      refine congrArg₂ _ (sum_congr rfl fun j _ => by rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal]) ?_
      by_cases e : k.1 = k'.1 <;> simp [e, Prod.ext_iff, Matrix.diagonal_apply]
  simpa only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using this

def Unfolds (Y Z : Set P) (𝕜 : Coef) (C T : ℕ) (l : Cl) (G : (σ → P → Cl) → σ → Matrix d d Cl[X]) (β : Cl) (z : d → P) (ν : ℝ) : Prop :=
  ∃ (s : d → Arc (Var P)) (E F : σ → (Matrix d d Cl⟦X⟧)ˣ), (∀ a, z a ∈ Y) ∧ (Sized (-ν) (fun i => (E i).1) ∧ Sized ν fun i => (E i)⁻¹.1) ∧
    (Sized 0 (fun i => (F i).1) ∧ Sized 0 fun i => (F i)⁻¹.1) ∧ ∀ f : σ → P → Cl, (∀ i, f i ∈ Integral 𝕜 Z) →
      Sized (-T) fun i => Matrix.diagonal (fun a => (s a).hom (seriesAt C (z a) (f i))) - (E i).1 * (G f i).map (ex l β) * (F i).1

theorem frequently_nodes {p : Cl → Prop} (h : ∃ᶠ t in gaussPoint, p t) : ∃ x : ℕ → Cl, (∀ j, p (x j) ∧ ‖x j‖ = 1) ∧ ∀ i j, i ≠ j → ‖x i - x j‖ = 1 :=
  (exists_seq_of_forall_finset_exists (fun t => p t ∧ ‖t‖ = 1) (fun a b => ‖b - a‖ = 1) fun S k =>
    ((h.and_eventually gauss_norm).and_eventually (S.eventually_all.2 fun a m => gauss_sub (k a m).2.le)).exists).imp fun _ h =>
      ⟨h.1, fun i j n => n.lt_or_gt.elim (fun l => (norm_sub_rev ..).trans (h.2 i j l)) (h.2 j i)⟩

theorem Compares.factors {Θ ε τ κ κ' 𝕜 C T} (h : Compares σ Y Z u Θ ε 𝕜 C T η τ κ κ') {n : σ → ℕ} [HasChart fun i => Fin (n i)] {δ : ℝ}
    (en : ∀ᶠ i in σ.𝒰, n i = δ * σ.N i) (lδ : δ ≤ η) {I : Type} [Fintype I] {l D B} {β : I → Cl} {s θs ν : I → ℝ} (fac : Factors l D B β s) {G} {T' : ℕ}
    (lT : T + Θ + τ ≤ T') (pτ : 0 ≤ τ) (deg : ∀ f : σ → P → Cl, (∀ i, f i ∈ Integral 𝕜 Z) → ∀ i a b, ((G f i : Matrix d d Cl[X]) a b).natDegree ≤ D * n i)
    {z : d → P} {y : I → d → P} {θ ν₀} (s₀ : Unfolds Y Z 𝕜 C T' l G 0 z ν₀) (sp : ∀ j, Unfolds Y Z 𝕜 C T' l G (β j) (y j) (ν j)) (t : θ ∈ Set.Icc 0 Θ)
    (ts : ∀ j, θs j ∈ Set.Icc 0 Θ ∧ 0 < s j ∧ δ * logb ℓ (s j) + ν j - ν₀ ≤ θs j + τ - θ) :
    B * ∑ a, (κ * θ + κ' - u θ (z a) - ε) ≤ ∑ j, ∑ a, (κ * θs j + κ' - u (θs j) (y j a) + ε) := by
  obtain ⟨𝕜', a, pa, fac⟩ := fac
  choose U W bd eq using fac
  obtain ⟨g₀, E₀, F₀, m₀, sE₀, sF₀, e₀⟩ := s₀
  choose g E F m sE sF e using sp
  have ln : ∀ᶠ i in σ.𝒰, n i ≤ η * σ.N i := en.mono fun i e => by grw [e, lδ]
  let Φ (i) : Matrix d d Cl⟦X⟧ →+* Matrix d d (Matrix (Fin (n i)) (Fin (n i)) Cl) := (toeplitzMatrix (n i)).toRingHom.mapMatrix
  have sΦ {s} {x : σ → Matrix d d Cl⟦X⟧} (h : Sized s x) : Sized s fun i => Φ i (x i) := h.map fun _ _ _ _ b u v => SeriesBound₂.toeplitzMatrix_bounded (b u v) _
  have sc {s} {x : ∀ i, Matrix (Fin (n i)) (Fin (n i)) Cl} (h : Sized s x) : Sized s fun i => Matrix.diagonal fun _ : d => x i := h.map fun _ _ _ p b u v => by
    rw [Matrix.diagonal_apply]; split; exacts [b, Sizes.zero p]
  let U' (k j i) := Φ i (E₀ i) * Matrix.diagonal (fun _ => U (n i) k j) * Φ i (E j i)⁻¹.1
  let W' (k j i) := Φ i (F j i)⁻¹.1 * Matrix.diagonal (fun _ => W (n i) k j) * Φ i (F₀ i)
  have sz (k j) : Sized (θs j + τ - θ - δ * logb ℓ (a j)) (U' k j) ∧ Sized (δ * logb ℓ (a j)) (W' k j) :=
    ⟨(((sΦ sE₀.1).mul (sc (.of_pow (div_pos (ts j).2.1 (pa j)) en fun i => (bd (n i) k j).1))).mul (sΦ (sE j).2)).mono (by
      rw [Real.logb_div (ts j).2.1.ne' (pa j).ne']; linarith [(ts j).2.2]),
    (((sΦ (sF j).2).mul (sc (.of_pow (pa j) en fun i => (bd (n i) k j).2))).mul (sΦ sF₀.1)).mono (by simp)⟩
  refine h.blocks z y (fun a => (g₀ a).thin ln) (fun j a => (g j a).thin ln) θ θs _ U' W' m₀ t (fun j a => ⟨m j a, (ts j).1⟩) sz fun k k' o f mf => ?_
  have key (i) : ∑ j, U' k j i * Φ i ((E j i).1 * (G f i).map (ex l (β j)) * (F j i).1) * W' k' j i =
      if k = k' then Φ i ((E₀ i).1 * (G f i).map (ex l 0) * (F₀ i).1) else 0 := by
    have : ∑ j, Matrix.diagonal (fun _ => U (n i) k j) * Φ i ((G f i).map (ex l (β j))) * Matrix.diagonal (fun _ => W (n i) k' j) =
        if k = k' then Φ i ((G f i).map (ex l 0)) else 0 := Matrix.ext fun a b => by
      simp only [Matrix.sum_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]; refine (eq _ _ (deg f mf i a b) k k' o).trans ?_; split <;> rfl
    convert congr(Φ i (E₀ i) * $this * Φ i (F₀ i)) using 1
    · rw [mul_sum, sum_mul]; refine sum_congr rfl fun j _ => ?_
      conv_rhs => rw [← (E j i).inv_mul_cancel_left ((G f i).map _), ← (F j i).mul_inv_cancel_right ((E j i).1 * _)]
      simp only [U', W', map_mul, mul_assoc]
    · split <;> simp
  refine ((Sized.sum univ fun j => (((sz k j).1.mul (sΦ (e j f mf))).mul (sz k' j).2).mono (t := -T) (by linarith [t.1, (ts j).1.2])).sub
    (y := fun i => if k = k' then Φ i (Matrix.diagonal (fun a => (g₀ a).hom (seriesAt C (z a) (f i))) - (E₀ i).1 * (G f i).map (ex l 0) * (F₀ i).1) else 0)
    (by split; exacts [(sΦ (e₀ f mf)).mono (by linarith [t.1, t.2]), .zero])).congr fun i => ?_
  have dg (x) : Φ i (.diagonal x) = .diagonal fun a => toeplitzMatrix _ (x a) := Matrix.diagonal_map (map_zero _)
  simp only [map_sub, mul_sub, sub_mul, sum_sub_distrib, key, dg]
  split; exacts [sub_sub_sub_cancel_right .., sub_zero _]

theorem IsLength.sum_le {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (h : IsLength K Z u) (inn : Inner Y Z) {α : ι → Cl} {π : Cl} (le : ‖π‖ ≤ 1)
    (unit : ∀ j, ‖α j‖ = 1 ∧ ‖π‖ < 1) (ap : ∀ i j, i ≠ j → ‖α i - α j‖ = 1) (z : Cl → d → P)
    (rep : ∀ 𝕜 T, ∃ᶠ C in atTop, ∃ l ≠ 0, ∃ (D : ℕ) (G : (σ → P → Cl) → σ → Matrix d d Cl[X]) (ν₀ : ℝ) (ν : Option ι → ℝ), ‖l‖ ≤ ‖π‖ ∧ ∑ j, ν j = (card ι + 1) * ν₀ ∧
      (∀ f : σ → P → Cl, (∀ i, f i ∈ Integral 𝕜 Z) → ∀ i a b, (G f i a b).natDegree ≤ D * σ.N i) ∧ Unfolds Y Z 𝕜 C T l G 0 (z 0) ν₀ ∧
        ∀ j, ∀ᶠ x in gaussPoint, Unfolds Y Z 𝕜 C T l G (endAt π α j x) (z (endAt π α j x)) (ν j))
    {θ b : ℝ} {θs : Option ι → ℝ} (ps : 0 ≤ θs) (e : ∑ j, θs j = (card ι + 1) * θ) (fr : ∃ᶠ x in gaussPoint, b ≤ ∑ j, ∑ a, u (θs j) (z (endAt π α j x) a)) :
    b ≤ (card ι + 1) * ∑ a, u θ (z 0 a) := by
  classical
  have pΘ : 0 ≤ ∑ j, θs j := sum_nonneg fun j _ => ps j
  have t : 0 ≤ θ := nonneg_of_mul_nonneg_right (e ▸ pΘ) (by positivity)
  refine le_of_forall_pos_le_add fun ε₀ p => ?_
  obtain ⟨ε, p, lε⟩ := exists_pos_mul_lt p (2 * (card ι + 1) * card d)
  obtain ⟨𝕜, T, κ, κ', η, pη, τ, pτ, cmp⟩ := h.compares inn pΘ p
  obtain ⟨C, ⟨l, nl, D, G, ν₀, ν, ll, eν, deg, s₀, sp⟩, cmp⟩ := ((rep 𝕜 ⌈T + ∑ j, θs j + τ⌉₊).and_eventually cmp).exists
  have ql := norm_pos_iff.2 nl
  have qπ := ql.trans_le ll
  have lim := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨q, q₀, lη, lτ⟩ := ((eventually_gt_atTop 0).and ((lim.eventually_le_const pη).and
    ((lim.mul_const (-((card ι + 6) * logb ℓ ‖l‖ + card ι * logb ℓ ‖π‖))).eventually_le_const (u := τ) (by simpa)))).exists
  let n (i) := ⌈(q : ℝ)⁻¹ * σ.N i⌉₊
  have en : ∀ᶠ i in σ.𝒰, n i = (q : ℝ)⁻¹ * σ.N i := (AdicField.dvd K ⟨q, q₀⟩).mono fun i ⟨k, e⟩ => by simp [n, e, q₀.ne']
  have ln (i) : σ.N i ≤ q * n i := mod_cast (inv_mul_le_iff₀ (Nat.cast_pos.2 q₀)).1 (Nat.le_ceil ((q : ℝ)⁻¹ * σ.N i))
  have : HasChart fun i => Fin (n i) := ⟨Scale.Poly.N.mono (.of_forall fun i => by simpa [n] using mul_le_of_le_one_left (σ.N i).cast_nonneg (q.cast_inv_le_one (α := ℝ))),
    .of_forall fun i => ⟨0, pos_of_mul_pos_right ((σ.N_pos i).trans_le (ln i)) q₀.le⟩⟩
  have pδ : 0 < (q : ℝ)⁻¹ := by positivity
  clear_value n; generalize (q : ℝ)⁻¹ = δ at *
  have neg : δ * logb ℓ ‖π‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos pδ.le (Real.logb_nonpos one_lt_l qπ.le le)
  choose c hc using fun j : ι => (existsUnique_zsmul_near_of_pos (neg_pos.2 (mul_neg_of_pos_of_neg pδ (Real.logb_neg one_lt_l qπ (unit j).2)))
    (θs j - θ - ν j + ν₀)).exists
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one] at hc
  obtain ⟨M₀, fac⟩ := factors_star nl ll le unit ap (D * q) (-c)
  obtain ⟨x, hx, ax⟩ := frequently_nodes (fr.and_eventually (eventually_all.2 sp))
  have key (M : ℕ) : M * ((card ι + 1) * (card d * (κ * θ + κ' - ε) - ∑ a, u θ (z 0 a))) ≤ (M + M₀) * ((card ι + 1) * card d * (κ * θ + κ' + ε) - b) := by
    have := Compares.factors (θs := (θs ·.1)) cmp en lη (fac M (x ·) (fun _ => (hx _).2) fun i j n => ax _ _ (Fin.val_injective.ne n)) (Nat.le_ceil _) pτ.le
      (fun f m i a b => by grw [deg f m, ln, mul_assoc]) s₀ (fun j => (hx j.2).1.2 j.1) ⟨t, e ▸ le_mul_of_one_le_left t (by simp)⟩ fun j =>
        ⟨⟨ps j.1, single_le_sum (fun j _ => ps j) (mem_univ _)⟩, by positivity, ?_⟩
    · rw [Fintype.sum_prod_type_right] at this
      refine le_trans (le_of_eq ?_) (this.trans ((sum_le_card_nsmul _ _ ((card ι + 1) * card d * (κ * θ + κ' + ε) - b) fun k _ => ?_).trans (by simp [mul_sub])))
      · simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; push_cast; ring
      · simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, e, Fintype.card_option]; push_cast; linarith [(hx k).1.1]
    rw [Real.logb_div (by positivity) (by positivity), ← Real.rpow_intCast, Real.logb_rpow_eq_mul_logb_of_pos qπ, Real.logb_pow]
    obtain ⟨_ | j, -⟩ := j <;> simp [endGap, -tsub_le_iff_right]
    · have := sum_le_sum (s := univ) fun j _ => (hc j).2.le
      simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, Fintype.sum_option] at this e eν; linarith
    · linarith [(hc j).1, mul_nonpos_of_nonneg_of_nonpos (card ι).cast_nonneg neg]
  have := le_of_tendsto ((tendsto_natCast_div_add_atTop (M₀ : ℝ)).mul_const _) ((eventually_gt_atTop 0).mono fun M p =>
    (div_mul_eq_mul_div ..).trans_le ((div_le_iff₀' (by positivity)).2 (key M)))
  linarith

end SteinbergForms.Length
