import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenTraceBound
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.AbstractPeriodRings
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace EigenvectorArithmetic
open PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)

theorem eig_mul {a b : ℕ} {x y : B} (hx : R.Eig a x) (hy : R.Eig b y) : R.Eig (a + b) (x * y) := by
  unfold SemistablePeriodData.Eig at *
  rw [map_mul, hx, hy, smul_mul_smul_comm, pow_add]

theorem eig_pow {a : ℕ} {x : B} (hx : R.Eig a x) (n : ℕ) : R.Eig (n * a) (x ^ n) := by
  unfold SemistablePeriodData.Eig at *
  rw [map_pow, hx, smul_pow, ← pow_mul, mul_comm]

theorem eig_smul {a : ℕ} {x : B} (c : E) (hx : R.Eig a x) : R.Eig a (c • x) := by
  unfold SemistablePeriodData.Eig at *
  rw [map_smul, hx, smul_comm]

theorem eig_add {a : ℕ} {x y : B} (hx : R.Eig a x) (hy : R.Eig a y) : R.Eig a (x + y) := by
  unfold SemistablePeriodData.Eig at *
  rw [map_add, hx, hy, smul_add]

theorem eig_sub {a : ℕ} {x y : B} (hx : R.Eig a x) (hy : R.Eig a y) : R.Eig a (x - y) := by
  unfold SemistablePeriodData.Eig at *
  rw [map_sub, hx, hy, smul_sub]

theorem eig_zero (a : ℕ) : R.Eig a (0 : B) := by
  unfold SemistablePeriodData.Eig
  rw [map_zero, smul_zero]

theorem eig_sum {κ : Type} (s : Finset κ) {a : ℕ} (x : κ → B) (hx : ∀ i ∈ s, R.Eig a (x i)) :
    R.Eig a (∑ i ∈ s, x i) := by
  unfold SemistablePeriodData.Eig at *
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl hx

theorem eig_s (ok : R.Ok) {a : ℕ} {x : B} (g : Γ p) (hx : R.Eig a x) : R.Eig a (R.s g x) := by
  unfold SemistablePeriodData.Eig at *
  rw [ok.φ_s, hx, map_smul]

theorem dvd_pi {u v : DDr E} (h : ∀ σ, u σ ∣ v σ) : u ∣ v := by
  choose c hc using h
  exact ⟨c, funext hc⟩

theorem mul_ev (u v : DDr E) (σ : Sg E) : (u * v) σ = u σ * v σ := rfl
theorem add_ev (u v : DDr E) (σ : Sg E) : (u + v) σ = u σ + v σ := rfl
theorem sub_ev (u v : DDr E) (σ : Sg E) : (u - v) σ = u σ - v σ := rfl
theorem pow_ev (u : DDr E) (n : ℕ) (σ : Sg E) : (u ^ n) σ = u σ ^ n := rfl
theorem alg_ev (a : E) (σ : Sg E) : (algebraMap E (DDr E) a) σ = G.fD p (σ a) := rfl
theorem sum_ev {κ : Type} (s : Finset κ) (u : κ → DDr E) (σ : Sg E) : (∑ i ∈ s, u i) σ = ∑ i ∈ s, u i σ :=
  map_sum (Pi.evalRingHom (fun _ : Sg E => BdRPlus p) σ) u s

theorem mul_of_assoc {ks : Sg E → ℕ} {τ x : B} (h : R.Fsq ks τ) (hx : R.Eig (∑ᶠ σ, ks σ) x)
    (hd : ∀ σ, Associated (R.ι x σ) (G.xiBdRPlus p ^ ks σ)) : ∃ a : E, x = a • τ :=
  h.ker x hx (dvd_pi fun σ => ((h.div σ).trans (hd σ).symm).dvd)

theorem norm_p1 : ‖(p : Qp p)‖ < 1 := by
  have h : ‖(p : Qp p)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), PadicAlgCl.norm_extends]
  rw [h]; exact Padic.norm_p_lt_one

theorem ne_zero_of_norm_sub_one_le {a : E} (h : ‖(a - 1 : E).1‖ ≤ ‖(p : Qp p)‖) : a ≠ 0 := by
  rintro rfl
  have : ‖((0 - 1 : E)).1‖ = 1 := by
    have : ((0 - 1 : E)).1 = -1 := by simp
    rw [this, norm_neg, norm_one]
  exact absurd (this ▸ h) (not_le.2 norm_p1)

end
end EigenvectorArithmetic
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace ComplementInvariantVanishing
open PadicHodge EigenvectorArithmetic
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)

theorem compl (ok : R.Ok) (hb : PeriodDataBasicProperties R) {ks : Sg E → ℕ} {τ : B} (hτ : R.Fsq ks τ) (σ₀ : Sg E) :
    ∃ (N : ℕ) (τ' : B) (c : E), (∀ σ, ks σ < N) ∧ (∀ σ, Associated (R.ι τ' σ) (G.xiBdRPlus p ^ (N - ks σ))) ∧
      τ * τ' = c • R.t ^ N := by
  have := hb.fin
  let _ : Fintype (Sg E) := Fintype.ofFinite _
  have cd : Fintype.card (Sg E) = R.e := by rw [← Nat.card_eq_fintype_card]; exact hb.card
  set N := (∑ σ, ks σ) + 1 with hN
  have lt : ∀ σ, ks σ < N := fun σ =>
    Nat.lt_succ_of_le (Finset.single_le_sum (f := ks) (fun _ _ => Nat.zero_le _) (Finset.mem_univ σ))
  have pos' : 0 < ∑ᶠ σ, (N - ks σ) := by
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨σ₀, Finset.mem_univ _, Nat.sub_pos_of_lt (lt σ₀)⟩
  have posN : 0 < ∑ᶠ _ : Sg E, N := by
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨σ₀, Finset.mem_univ _, Nat.succ_pos _⟩
  obtain ⟨τ', h'⟩ := ok.fs (fun σ => N - ks σ) pos'
  obtain ⟨τN, hN'⟩ := ok.fs (fun _ => N) posN
  have e1 : ∑ᶠ _ : Sg E, N = (∑ᶠ σ, ks σ) + ∑ᶠ σ, (N - ks σ) := by
    simp only [finsum_eq_sum_of_fintype]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by have := lt σ; omega
  have e2 : ∑ᶠ _ : Sg E, N = N * R.e := by
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, cd, smul_eq_mul, mul_comm]
  obtain ⟨a, ha⟩ := mul_of_assoc R hN' (x := τ * τ') (by rw [e1]; exact eig_mul R hτ.eig h'.eig) fun σ => by
    have := (hτ.div σ).mul_mul (h'.div σ)
    rw [map_mul, mul_ev]
    rwa [← pow_add, Nat.add_sub_cancel' (lt σ).le] at this
  have ht : ∀ σ, Associated (R.ι (R.t ^ N) σ) (G.xiBdRPlus p ^ N) := fun σ => by
    rw [map_pow, pow_ev]; exact (ok.t_ι σ).pow_pow
  obtain ⟨a', ha'⟩ := mul_of_assoc R hN' (x := R.t ^ N) (by rw [e2]; exact eig_pow R ok.t_φ N) ht
  have a0 : a' ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha'
    have := ht σ₀
    rw [ha', map_zero] at this
    exact pow_ne_zero _ G.xB_ne_zero (this.symm.eq_zero_iff.2 rfl)
  refine ⟨N, τ', a / a', lt, h'.div, ?_⟩
  rw [ha, ha', smul_smul, div_mul_cancel₀ _ a0]

theorem smul_left_cancel_of_ne_zero {c : E} (hc : c ≠ 0) {x y : B} (h : c • x = c • y) : x = y := by
  rw [← inv_smul_smul₀ hc x, h, inv_smul_smul₀ hc]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem row_s {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {δ : Γ p → E} {f : ι → E} (u : Matrix ι ι B)
    (hf : f ∈ dInv H (twistAux₂ δ W)) {g : Γ p} (hg : g ∈ H)
    (hu : (W g).map (algebraMap E B) * u.map (R.s g) = u) (j : ι) :
    δ g • ∑ i, f i • u i j = cyclotomicCharacterCoeffField E g • R.s g (∑ i, f i • u i j) := by
  have e : ∀ i, ∑ l, algebraMap E B (W g i l) * R.s g (u l j) = u i j := fun i => by
    have := congrFun (congrFun hu i) j
    simpa only [Matrix.mul_apply, Matrix.map_apply] using this
  have e1 : ∑ i, f i • u i j = ∑ l, (∑ i, f i * W g i l) • R.s g (u l j) := by
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e i, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul, ← Algebra.smul_def]
  have e2 : ∀ l, δ g * ∑ i, f i * W g i l = cyclotomicCharacterCoeffField E g * f l := fun l => by
    have := congrFun (hf g hg) l
    simp only [Matrix.vecMul, dotProduct, twistAux₂, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [Finset.mul_sum, ← this]
    exact Finset.sum_congr rfl fun i _ => by ring
  conv_lhs => rw [e1]
  rw [Finset.smul_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_smul, e2, mul_smul, map_smul]

theorem dInv_twi_eq_bot (ok : R.Ok) (hb : PeriodDataBasicProperties R) {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {ks : Sg E → ℕ} {τ : B}
    {δ : Γ p → E} (hS : CocycleCountSetting R H W ks τ δ) (σ₀ : Sg E) (h2 : 2 ≤ ks σ₀) : dInv H (twistAux₂ δ W) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  obtain ⟨N, τ', c, lt, hd, hm⟩ := compl R ok hb hS.fs σ₀
  obtain ⟨u, hu⟩ := hS.triv
  have h1 : ∀ g ∈ H, δ g • R.s g τ' = cyclotomicCharacterCoeffField E g ^ N • τ' := fun g hg => by
    have e := congrArg (R.s g) hm
    rw [map_mul, map_smul, map_pow, hS.del.eq g hg, ok.t_s, smul_pow, smul_comm c, ← hm, smul_mul_assoc,
      ← mul_smul_comm, ← mul_smul_comm] at e
    have := (mul_cancel_left_mem_nonZeroDivisors (hb.nzd ks τ hS.fs).2).1 e
    exact this
  have h3 : ∀ j, ∀ g ∈ H, R.s g (τ' * ∑ i, f i • u.val i j) = cyclotomicCharacterCoeffField E g ^ (N - 1) • (τ' * ∑ i, f i • u.val i j) :=
    fun j g hg => by
    have d0 := ne_zero_of_norm_sub_one_le (hS.normCharacterSubOneLe g hg)
    have c0 := ne_zero_of_norm_sub_one_le (hS.normCyclotomicSubOneLe g hg)
    have h4 := row_s R u.val hf hg (hu g hg) j
    refine smul_left_cancel_of_ne_zero (mul_ne_zero d0 c0) ?_
    have hN : cyclotomicCharacterCoeffField E g ^ N = cyclotomicCharacterCoeffField E g * cyclotomicCharacterCoeffField E g ^ (N - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by have := lt σ₀; omega)]
    rw [map_mul, mul_smul, ← mul_smul_comm, ← smul_mul_assoc, h1 g hg, ← mul_smul_comm, ← h4, hN, smul_mul_assoc,
      mul_smul_comm, mul_smul, mul_smul, mul_smul_comm]
    simp only [smul_smul]
    congr 1
    ring
  have h5 : ∀ j, G.xiBdRPlus p ∣ R.ι (∑ i, f i • u.val i j) σ₀ := fun j => by
    obtain ⟨y, hy, -⟩ := ok.π_inv H (N - 1) _ hS.rp.op (h3 j)
    have e := congrArg (fun b => R.ι b σ₀) hy
    simp only [map_mul, map_pow, mul_ev, pow_ev] at e
    have l0 := lt σ₀
    have d1 : G.xiBdRPlus p ^ (N - ks σ₀ + 1) ∣ R.ι τ' σ₀ * R.ι (∑ i, f i • u.val i j) σ₀ := by
      rw [e]
      exact Dvd.dvd.mul_right ((pow_dvd_pow _ (by omega)).trans (ok.t_ι σ₀).symm.pow_pow.dvd) _
    have d2 := ((hd σ₀).mul_right (R.ι (∑ i, f i • u.val i j) σ₀)).dvd_iff_dvd_right.1 d1
    rw [pow_succ] at d2
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ G.xB_ne_zero)).1 d2
  funext i
  have e6 : algebraMap E B (f i) = ∑ j, (∑ l, f l • u.val l j) * (u⁻¹).val j i := by
    have e7 : ∀ l, ∑ j, u.val l j * (u⁻¹).val j i = (1 : Matrix ι ι B) l i := fun l => by
      rw [← Matrix.mul_apply]
      have : u.val * (u⁻¹).val = 1 := Units.mul_inv u
      rw [this]
    simp_rw [Finset.sum_mul, smul_mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum, e7, Matrix.one_apply]
    simp [Algebra.algebraMap_eq_smul_one]
  have e8 : G.xiBdRPlus p ∣ G.fD p (σ₀ (f i)) := by
    rw [← alg_ev, ← AlgHom.commutes R.ι, e6, map_sum, sum_ev]
    refine Finset.dvd_sum fun j _ => ?_
    rw [map_mul, mul_ev]
    exact Dvd.dvd.mul_right (h5 j) _
  have e9 := (G.thetaBdR_eq_zero_iff_xi_dvd _).2 e8
  rw [G.thetaBdR_algClosureToBdRPlus] at e9
  have e10 : σ₀ (f i) = 0 := by
    have := PadicComplex.norm_extends p (σ₀ (f i))
    rw [e9, norm_zero] at this
    exact norm_eq_zero.1 this.symm
  exact (map_eq_zero σ₀).1 e10
end

end
end ComplementInvariantVanishing
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace PositiveWeightCount
open PadicHodge EigenvectorArithmetic
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)

theorem continuityCondition_mono {ι : Type} {H' H : Subgroup (Γ p)} {f : Γ p → ι → E} (h : H' ≤ H) (c : TendsToZeroAtOneOn H f) : TendsToZeroAtOneOn H' f :=
  fun ε hε => let ⟨U, hU, hf⟩ := c ε hε; ⟨U, hU, fun g hg => hf g (h hg)⟩

theorem del_mono {H' H : Subgroup (Γ p)} {τ : B} {δ : Γ p → E} (h : H' ≤ H) (d : IsDel R H τ δ) : IsDel R H' τ δ :=
  ⟨fun g hg => d.eq g (h hg), d.one, fun a ha b hb => d.mul a (h ha) b (h hb), continuityCondition_mono h d.ct⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem isContinuousRepOn_mono₂ {H' H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} (h : H' ≤ H) (o : IsOpen (H' : Set (Γ p)))
    (d : IsContinuousRepOn H W) : IsContinuousRepOn H' W :=
  ⟨o, d.one, fun a ha b hb => d.mul a (h ha) b (h hb), continuityCondition_mono h d.ct⟩

theorem norm_mul_add_sub_one_mul_le {ε : ℝ} {a m d : Qp p} (h1 : ‖a - 1‖ ≤ ε) (h2 : ‖m‖ ≤ ε) (h3 : ε ≤ 1) (h4 : ‖d‖ ≤ 1) :
    ‖a * m + (a - 1) * d‖ ≤ ε := by
  have ha : ‖a‖ ≤ 1 := by
    have : a = (a - 1) + 1 := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans h3) (by simp))
  have hε : 0 ≤ ε := (norm_nonneg _).trans h1
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; simpa using mul_le_mul ha h2 (norm_nonneg _) zero_le_one
  · rw [norm_mul]; simpa using mul_le_mul h1 h4 (norm_nonneg _) hε

theorem coe_smul_sub_one_apply (a : E) (M : Matrix ι ι E) (i j : ι) :
    (((a • M - 1) i j : E) : Qp p) = (a : Qp p) * (((M - 1) i j : E) : Qp p) + ((a - 1 : E) : Qp p) * (((1 : Matrix ι ι E) i j : E) : Qp p) := by
  have : (a • M - 1) i j = a * (M - 1) i j + (a - 1) * (1 : Matrix ι ι E) i j := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [this]; rfl

theorem norm_one_apply_le_one₂ (i j : ι) : ‖(((1 : Matrix ι ι E) i j : E) : Qp p)‖ ≤ 1 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem twist_congr_one_mod_prime {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {δ : Γ p → E} (hs : IsCongruentOneModP H W)
    (hd : ∀ g ∈ H, ‖(δ g - 1 : E).1‖ ≤ ‖(p : Qp p)‖) : IsCongruentOneModP H (twistAux₂ δ W) := fun g hg i j => by
  unfold twistAux₂
  rw [coe_smul_sub_one_apply]
  exact norm_mul_add_sub_one_mul_le (hd g hg) (hs g hg i j) norm_p1.le (norm_one_apply_le_one₂ i j)

theorem isContinuousRepOn_twist₂ {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {δ : Γ p → E} {τ : B} (hr : IsContinuousRepOn H W)
    (hd : IsDel R H τ δ) : IsContinuousRepOn H (twistAux₂ δ W) where
  op := hr.op
  one := by unfold twistAux₂; rw [hd.one, hr.one, one_smul]
  mul a ha b hb := by unfold twistAux₂; rw [hd.mul a ha b hb, hr.mul a ha b hb, smul_mul_smul_comm]
  ct ε hε := by
    obtain ⟨U, hU, h1⟩ := hr.ct (min ε 1) (lt_min hε one_pos)
    obtain ⟨U', hU', h2⟩ := hd.ct (min ε 1) (lt_min hε one_pos)
    refine ⟨U ⊓ U', hU.inter hU', fun g hg hgU x => ?_⟩
    have e := norm_mul_add_sub_one_mul_le (h2 g hg hgU.2 ()) (h1 g hg hgU.1 x) (min_le_right _ _) (norm_one_apply_le_one₂ (E := E) x.1 x.2)
    refine le_trans ?_ (e.trans (min_le_left _ _))
    show ‖(((δ g • W g - 1) x.1 x.2 : E) : Qp p)‖ ≤ _
    rw [coe_smul_sub_one_apply]
    exact le_rfl

theorem exists_isOpen_le_sett (ok : R.Ok) (hb : PeriodDataBasicProperties R) {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {ks : Sg E → ℕ} {τ : B}
    {δ : Γ p → E} (hle : H ≤ conjugatesFixer E) (hr : IsContinuousRepOn H W) (hu : IsUnramifiedOn H W) (pos : 0 < ∑ᶠ σ, ks σ) (hf : R.Fsq ks τ)
    (hd : IsDel R (conjugatesFixer E) τ δ) : ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ CocycleCountSetting R H' W ks τ δ := by
  have hp : 0 < ‖(p : Qp p)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  obtain ⟨H₁, h1, o1, u, hu'⟩ := ok.unr ι H W hr hu
  obtain ⟨U₁, o2, c1⟩ := hr.ct _ hp
  obtain ⟨U₂, o3, c2⟩ := hd.ct _ hp
  obtain ⟨U₃, o4, c3⟩ := hb.chi.ct _ hp
  refine ⟨H₁ ⊓ (U₁ ⊓ (U₂ ⊓ U₃)), inf_le_left.trans h1, o1.inter (o2.inter (o3.inter o4)), ?_⟩
  have l1 : H₁ ⊓ (U₁ ⊓ (U₂ ⊓ U₃)) ≤ H := inf_le_left.trans h1
  refine ⟨l1.trans hle, isContinuousRepOn_mono₂ l1 (o1.inter (o2.inter (o3.inter o4))) hr, ?_, ⟨u, fun g hg => hu' g hg.1⟩, pos, hf,
    del_mono R (l1.trans hle) hd, ?_, ?_⟩
  · exact fun g hg i j => c1 g (l1 hg) hg.2.1 (i, j)
  · exact fun g hg => c2 g (hle (l1 hg)) hg.2.2.1 ()
  · exact fun g hg => c3 g trivial hg.2.2.2 ()
end

theorem exists_divisor_multiplicities {S : Type} [Fintype S] {k : ℕ} (hk : 0 < k) (he : 0 < Fintype.card S) :
    ∃ ks : S → ℕ, ∑ σ, ks σ = k ∧ ((k < Fintype.card S ∧ ∀ σ, ks σ ≤ 1) ∨ (k = Fintype.card S ∧ ∀ σ, ks σ = 1) ∨
      (Fintype.card S < k ∧ (∀ σ, 1 ≤ ks σ) ∧ ∃ σ₀, 2 ≤ ks σ₀)) := by
  rcases lt_trichotomy k (Fintype.card S) with h | h | h
  · obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset S)) (n := k) h.le
    refine ⟨fun σ => if σ ∈ T then 1 else 0, ?_, Or.inl ⟨h, fun σ => ?_⟩⟩
    · simp [hT]
    · dsimp only; split_ifs <;> omega
  · exact ⟨fun _ => 1, by simp [h], Or.inr (Or.inl ⟨h, fun _ => rfl⟩)⟩
  · obtain ⟨σ₀⟩ := Fintype.card_pos_iff.1 he
    refine ⟨fun σ => 1 + if σ = σ₀ then k - Fintype.card S else 0, ?_, Or.inr (Or.inr ⟨h, fun σ => Nat.le_add_right 1 _, σ₀, ?_⟩)⟩
    · rw [Finset.sum_add_distrib]; simp; omega
    · simp; omega

theorem card_pos_sub {S : Type} [Fintype S] {ks : S → ℕ} (h : ∀ σ, 1 ≤ ks σ) :
    Nat.card {σ // 0 < ks σ} = Fintype.card S := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun σ => h σ)

theorem card_pos_le {S : Type} [Fintype S] {ks : S → ℕ} (h : ∀ σ, ks σ ≤ 1) :
    Nat.card {σ // 0 < ks σ} = ∑ σ, ks σ := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  exact Finset.sum_congr rfl fun σ _ => by
    have := h σ
    split_ifs <;> omega

end
end PositiveWeightCount
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace GoodCocycleLinearity
open PadicHodge EigenvectorArithmetic PositiveWeightCount
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)
variable {ι : Type} [Fintype ι]

theorem ac_eq (W : Γ p → Matrix ι ι E) (g : Γ p) (x : ι → B) (i : ι) :
    R.ac W g x i = ∑ l, W g i l • R.s g (x l) := by
  simp only [SemistablePeriodData.ac, Matrix.mulVec, dotProduct, Matrix.map_apply, Algebra.smul_def]

theorem deRhamTensorAction_apply [DecidableEq ι] (W : Γ p → Matrix ι ι E) (g : Γ p) (x : ι → DDr E) (i : ι) :
    deRhamTensorAction W g x i = ∑ l, algebraMap E (DDr E) (W g i l) * componentwiseGaloisAction E g (x l) := by
  simp only [deRhamTensorAction, Matrix.mulVec, dotProduct, Matrix.map_apply]

variable [DecidableEq ι]

theorem eig_ac (ok : R.Ok) (W : Γ p → Matrix ι ι E) (g : Γ p) {x : ι → B} {k : ℕ} (hx : ∀ i, R.Eig k (x i))
    (i : ι) : R.Eig k (R.ac W g x i) := by
  rw [ac_eq]
  exact eig_sum R _ _ fun l _ => eig_smul R _ (eig_s R ok g (hx l))

theorem ac_add (W : Γ p → Matrix ι ι E) (g : Γ p) (x y : ι → B) (i : ι) :
    R.ac W g (fun i => x i + y i) i = R.ac W g x i + R.ac W g y i := by
  simp only [ac_eq, map_add, smul_add, Finset.sum_add_distrib]

theorem ac_lin {κ : Type} [Fintype κ] (W : Γ p → Matrix ι ι E) (g : Γ p) (d : κ → E) (x : κ → ι → B) (i : ι) :
    R.ac W g (fun i => ∑ j, d j • x j i) i = ∑ j, d j • R.ac W g (x j) i := by
  simp only [ac_eq, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => smul_comm _ _ _

theorem ι_ac (ok : R.Ok) (W : Γ p → Matrix ι ι E) {g : Γ p} (hg : g ∈ conjugatesFixer E) (x : ι → B) (i : ι) :
    R.ι (R.ac W g x i) = deRhamTensorAction W g (fun i => R.ι (x i)) i := by
  rw [ac_eq, deRhamTensorAction_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, Algebra.smul_def, ok.ι_s g hg]

theorem deRhamTensorAction_sub_apply (W : Γ p → Matrix ι ι E) (g : Γ p) (x y : ι → DDr E) (i : ι) :
    deRhamTensorAction W g (fun i => x i - y i) i = deRhamTensorAction W g x i - deRhamTensorAction W g y i := by
  simp only [deRhamTensorAction_apply, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem goodCocycle_add_coboundary {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {k : ℕ} {v z : Γ p → ι → B} {x : ι → B}
    (hv : Gud R H W k v) (hx : ∀ i, R.Eig k (x i)) (h : ∀ g ∈ H, ∀ i, z g i = R.ac W g x i - x i + v g i) :
    Gud R H W k z := by
  obtain ⟨x₀, a, h0, h1, h2, h3⟩ := hv
  refine ⟨fun i => x i + x₀ i, a, fun i => eig_add R (hx i) (h0 i), h1, h2, fun g hg i => ?_⟩
  rw [h g hg i, h3 g hg i, ac_add]
  ring

theorem goodCocycle_linear_combination {κ : Type} [Fintype κ] {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {k : ℕ}
    {v : κ → Γ p → ι → B} {z : Γ p → ι → B} (d : κ → E) (hv : ∀ j, Gud R H W k (v j))
    (h : ∀ g ∈ H, ∀ i, z g i = ∑ j, d j • v j g i) : Gud R H W k z := by
  choose x a h0 h1 h2 h3 using hv
  refine ⟨fun i => ∑ j, d j • x j i, ∑ j, d j • a j, fun i => ?_, fun hk => ?_, ?_, fun g hg i => ?_⟩
  · exact eig_sum R _ _ fun j _ => eig_smul R _ (h0 j i)
  · exact Finset.sum_eq_zero fun j _ => by rw [h1 j hk, smul_zero]
  · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h2 j)
  · rw [h g hg i, ac_lin, Finset.sum_apply, ← Finset.sum_sub_distrib]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_smul, h3 _ g hg i, smul_add, smul_sub, mul_smul,
      Finset.sum_add_distrib]

theorem goodCocycle_smul_tau (ok : R.Ok) (hl : CocycleLowerBound p) {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {ks : Sg E → ℕ} {τ : B}
    {δ : Γ p → E} (hS : CocycleCountSetting R H W ks τ δ)
    (hub : ∀ (κ : Type) [Fintype κ] (y : κ → Γ p → ι → E), LinearIndependent ℚ_[p] y → (∀ k, InY R H W τ δ (y k)) →
      Fintype.card κ ≤ R.e * Fintype.card ι + H.index * Fintype.card ι * Nat.card {σ // 0 < ks σ} +
        if ∀ σ, ks σ = 1 then R.e * Module.finrank E (rInv H W) else 0)
    {y : Γ p → ι → E} (hy : InY R H W τ δ y) : Gud R H W (∑ᶠ σ, ks σ) fun g i => y g i • τ := by
  obtain ⟨κ, _, v, li, hv, hc⟩ := hl E B R ok ι H W ks τ δ hS
  have mem : y ∈ Submodule.span ℚ_[p] (Set.range v) := by
    by_contra hn
    have := hub (Option κ) _ (li.option hn) (fun o => by cases o; exact hy; exact (hv _).1)
    rw [Fintype.card_option, hc] at this
    omega
  obtain ⟨c, hcy⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ_[p]).1 mem
  refine goodCocycle_linear_combination R (fun j => algebraMap ℚ_[p] E (c j)) (fun j => (hv j).2) fun g _ i => ?_
  have e : y g i = ∑ j, algebraMap ℚ_[p] E (c j) * v j g i := by
    rw [← hcy, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      show c j • v j g i = _
      exact Algebra.smul_def _ _
  rw [e, Finset.sum_smul]
  simp only [mul_smul]

end
end GoodCocycleLinearity
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace GeometricCohomologyBound
open PadicHodge EigenvectorArithmetic PositiveWeightCount GoodCocycleLinearity
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem finrank_dInv_twi_le_finrank_rInv {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {F : Γ p} (hF : F ∈ H)
    (h : ∀ a, W F *ᵥ a = a → a ∈ rInv H W) (hc : cyclotomicCharacterCoeffField E F ≠ 0) :
    Module.finrank E (dInv H (twistAux₂ (cyclotomicCharacterCoeffField E) W)) ≤ Module.finrank E (rInv H W) := by
  set M : Matrix ι ι E := W F - 1 with hM
  have l1 : dInv H (twistAux₂ (cyclotomicCharacterCoeffField E) W) ≤ LinearMap.ker M.transpose.mulVecLin := fun f hf => by
    have e := hf F hF
    unfold twistAux₂ at e
    rw [Matrix.vecMul_smul] at e
    have e2 := ComplementInvariantVanishing.smul_left_cancel_of_ne_zero (B := ι → E) hc e
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, hM, Matrix.vecMul_sub, e2,
      Matrix.vecMul_one, sub_self]
  have l2 : LinearMap.ker M.mulVecLin ≤ rInv H W := fun a ha => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hM, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at ha
    exact h a ha
  have r1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have r2 := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
  have r3 : Module.finrank E (LinearMap.range M.transpose.mulVecLin) = Module.finrank E (LinearMap.range M.mulVecLin) :=
    M.rank_transpose
  have := Submodule.finrank_mono l1
  have := Submodule.finrank_mono l2
  omega

theorem core (ok : R.Ok) (bs : PeriodDataBasicProperties R) (hl : CocycleLowerBound p) {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {ks : Sg E → ℕ}
    {τ : B} {δ : Γ p → E} {z : Γ p → ι → B} {b : ι → DDr E} (hle : H ≤ conjugatesFixer E) (hr : IsContinuousRepOn H W) (hu : IsUnramifiedOn H W)
    (pos : 0 < ∑ᶠ σ, ks σ) (hf : R.Fsq ks τ) (hd : IsDel R (conjugatesFixer E) τ δ)
    (hz : ∀ g ∈ H, ∀ i, R.Eig (∑ᶠ σ, ks σ) (z g i)) (hzb : ∀ g ∈ H, ∀ i, R.ι (z g i) = deRhamTensorAction W g b i - b i)
    (hub : ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → CocycleCountSetting R H' W ks τ δ → ∀ (κ : Type) [Fintype κ] (y : κ → Γ p → ι → E),
      LinearIndependent ℚ_[p] y → (∀ k, InY R H' W τ δ (y k)) →
      Fintype.card κ ≤ R.e * Fintype.card ι + H'.index * Fintype.card ι * Nat.card {σ // 0 < ks σ} +
        if ∀ σ, ks σ = 1 then R.e * Module.finrank E (rInv H' W) else 0) :
    ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ Gud R H' W (∑ᶠ σ, ks σ) z := by
  obtain ⟨H', hH, ho, hS⟩ := exists_isOpen_le_sett R ok bs hle hr hu pos hf hd
  refine ⟨H', hH, ho, ?_⟩
  choose x hx hdv using fun i => hf.surj (b i)
  obtain ⟨y, hy, hyz⟩ := bs.conn ι H' W ks τ δ (fun g i => z g i - (R.ac W g x i - x i))
    (fun i => b i - R.ι (x i)) hS.le hS.rp hf hS.del
    (fun g hg i => eig_sub R (hz g (hH hg) i) (eig_sub R (eig_ac R ok W g hx i) (hx i)))
    (fun i => (dvd_sub_comm).1 (hdv i))
    (fun g hg i => by
      rw [map_sub, map_sub, hzb g (hH hg) i, ι_ac R ok W (hS.le hg), deRhamTensorAction_sub_apply]
      ring)
  refine goodCocycle_add_coboundary R (goodCocycle_smul_tau R ok hl hS (hub H' hH ho hS) hy) hx fun g hg i => ?_
  rw [← hyz g hg i]
  ring

theorem eulerCharacteristic_bound (ok : R.Ok) (bs : PeriodDataBasicProperties R) (he : EulerCharacteristicInequality p) {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {ks : Sg E → ℕ}
    {τ : B} {δ : Γ p → E} (hS : CocycleCountSetting R H W ks τ δ) (h1 : ∀ σ, 1 ≤ ks σ)
    (hd : Module.finrank E (dInv H (twistAux₂ δ W)) ≤ if ∀ σ, ks σ = 1 then Module.finrank E (rInv H W) else 0)
    (κ : Type) [Fintype κ] (y : κ → Γ p → ι → E) (li : LinearIndependent ℚ_[p] y) (hy : ∀ k, InY R H W τ δ (y k)) :
    Fintype.card κ ≤ R.e * Fintype.card ι + H.index * Fintype.card ι * Nat.card {σ // 0 < ks σ} +
        if ∀ σ, ks σ = 1 then R.e * Module.finrank E (rInv H W) else 0 := by
  have := ok.fd
  have := bs.fin
  let _ : Fintype (Sg E) := Fintype.ofFinite _
  have cd : Fintype.card (Sg E) = R.e := by rw [← Nat.card_eq_fintype_card]; exact bs.card
  have e := he E ι H (twistAux₂ δ W) (isContinuousRepOn_twist₂ R hS.rp hS.del) (twist_congr_one_mod_prime hS.sm hS.normCharacterSubOneLe) κ y (fun k => (hy k).1) li
  rw [ok.rank] at e
  rw [card_pos_sub h1, cd]
  refine e.trans ?_
  split_ifs at hd ⊢ with hc
  · have := Nat.mul_le_mul_left R.e hd
    nlinarith
  · have h0 : Module.finrank E (dInv H (twistAux₂ δ W)) = 0 := Nat.le_zero.1 hd
    rw [h0]
    nlinarith

end

theorem geometricH1_tensor_of_bounds (hb : Bas p) (he : EulerCharacteristicInequality p) (hl : CocycleLowerBound p) (hu : SlopeBelowOneUpperBound p) (hf : Frob p) : HXs p := by
  intro E B _ _ R ok ι _ _ H W k z b hle hr hun hk hz hzb
  have bs := hb E B R ok
  have := bs.fin
  let _ : Fintype (Sg E) := Fintype.ofFinite _
  have cd : Fintype.card (Sg E) = R.e := by rw [← Nat.card_eq_fintype_card]; exact bs.card
  obtain ⟨ks, hs, hc⟩ := exists_divisor_multiplicities (S := Sg E) hk (by rw [cd]; exact ok.e_pos)
  have hk' : ∑ᶠ σ, ks σ = k := by rw [finsum_eq_sum_of_fintype]; exact hs
  rw [cd] at hc
  subst hk'
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, σ₀, h3⟩
  · obtain ⟨τ, hτ⟩ := ok.fs ks hk
    obtain ⟨δ, hδ⟩ := bs.del ks τ hτ
    refine core R ok bs hl hle hr hun hk hτ hδ hz hzb fun H' _ _ hS κ _ y li hy => ?_
    have e := hu E B R ok ι H' W ks τ δ hS h2 h1 κ y li hy
    rw [finsum_eq_sum_of_fintype] at e
    rw [card_pos_le h2]
    omega
  · obtain rfl : ks = fun _ => 1 := funext h2
    have hδ := del_mono R (le_top : conjugatesFixer E ≤ ⊤) bs.chi
    refine core R ok bs hl hle hr hun hk bs.fst hδ hz hzb fun H' hH ho hS => ?_
    refine eulerCharacteristic_bound R ok bs he hS (fun _ => le_rfl) ?_
    rw [if_pos fun _ => rfl]
    obtain ⟨F, hF, hF'⟩ := hf H' ho
    exact finrank_dInv_twi_le_finrank_rInv hF (hF' E ι W hS.rp fun g hg hd => hun g (hH hg) hd) (ne_zero_of_norm_sub_one_le (hS.normCyclotomicSubOneLe F hF))
  · obtain ⟨τ, hτ⟩ := ok.fs ks hk
    obtain ⟨δ, hδ⟩ := bs.del ks τ hτ
    refine core R ok bs hl hle hr hun hk hτ hδ hz hzb fun H' _ _ hS => ?_
    refine eulerCharacteristic_bound R ok bs he hS h2 ?_
    rw [ComplementInvariantVanishing.dInv_twi_eq_bot R ok bs hS σ₀ h3, finrank_bot]
    exact Nat.zero_le _

end
end GeometricCohomologyBound

theorem geometricH1_tensor_of_hypotheses (p : ℕ) [Fact p.Prime] (hb : Bas p) (he : EulerCharacteristicInequality p) (hl : CocycleLowerBound p) (hu : SlopeBelowOneUpperBound p) (hf : Frob p) : HXs p :=
  GeometricCohomologyBound.geometricH1_tensor_of_bounds hb he hl hu hf
end PhiModuleTheory.X
end
section

open Module Matrix
open PhiModuleTheory.T.TraceVanishingSemisimple PhiModuleTheory.T.SemisimpleOfTraceForm

namespace PhiModuleTheory.T.SemisimpleGramLift

variable {F Gm : Type} [Field F] [Monoid Gm] {n : ℕ}

noncomputable abbrev liftM (ρ : Gm →* Matrix (Fin n) (Fin n) F) :
    MonoidAlgebra F Gm →ₐ[F] Matrix (Fin n) (Fin n) F :=
  MonoidAlgebra.lift F (Matrix (Fin n) (Fin n) F) Gm ρ

theorem liftM_of (ρ : Gm →* Matrix (Fin n) (Fin n) F) (g : Gm) :
    liftM ρ (MonoidAlgebra.of F Gm g) = ρ g := MonoidAlgebra.lift_of ρ g

theorem lift_mem_span (ρ : Gm →* Matrix (Fin n) (Fin n) F) (a : MonoidAlgebra F Gm) :
    liftM ρ a ∈ Submodule.span F (Set.range ρ) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [liftM_of]; exact Submodule.subset_span ⟨g, rfl⟩
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | smul c f hf => rw [map_smul]; exact Submodule.smul_mem _ c hf

theorem ss0 (ρ : Gm →* Matrix (Fin n) (Fin n) F)
    (hss : ∀ V : Submodule F (Fin n → F), (∀ g, ∀ v ∈ V, ρ g *ᵥ v ∈ V) →
      ∃ V' : Submodule F (Fin n → F), (∀ g, ∀ v ∈ V', ρ g *ᵥ v ∈ V') ∧ IsCompl V V') :
    IsSemisimpleModule (MonoidAlgebra F Gm) (ColumnModule (liftM ρ)) := by
  refine (isSemisimpleModule_iff _ _).2 ⟨fun N => ?_⟩
  let V : Submodule F (Fin n → F) :=
    { carrier := {v | (show ColumnModule (liftM ρ) from v) ∈ N}
      add_mem' := fun ha hb => N.add_mem ha hb
      zero_mem' := N.zero_mem
      smul_mem' := fun c _ hv => (N.restrictScalars F).smul_mem c hv }
  have hV : ∀ g, ∀ v ∈ V, ρ g *ᵥ v ∈ V := by
    intro g v hv
    have h1 := N.smul_mem (MonoidAlgebra.of F Gm g) hv
    have h2 : liftM ρ (MonoidAlgebra.of F Gm g) *ᵥ v ∈ V := h1
    rwa [liftM_of] at h2
  obtain ⟨V', hV', hc⟩ := hss V hV
  have hall : ∀ (a : MonoidAlgebra F Gm), ∀ v ∈ V', liftM ρ a *ᵥ v ∈ V' := by
    intro a
    induction a using MonoidAlgebra.induction_on with
    | of g => rw [liftM_of]; exact hV' g
    | add f g hf hg =>
      intro v hv
      rw [map_add, Matrix.add_mulVec]
      exact V'.add_mem (hf v hv) (hg v hv)
    | smul c f hf =>
      intro v hv
      rw [map_smul, Matrix.smul_mulVec]
      exact V'.smul_mem c (hf v hv)
  let N' : Submodule (MonoidAlgebra F Gm) (ColumnModule (liftM ρ)) :=
    { carrier := {v | (show Fin n → F from v) ∈ V'}
      add_mem' := fun ha hb => V'.add_mem ha hb
      zero_mem' := V'.zero_mem
      smul_mem' := fun a v hv => hall a v hv }
  refine ⟨N', ?_, ?_⟩
  · refine Submodule.disjoint_def.2 fun x hx hx' => ?_
    exact Submodule.disjoint_def.1 hc.disjoint x hx hx'
  · refine codisjoint_iff.2 (eq_top_iff.2 fun v _ => ?_)
    have hv : (show Fin n → F from v) ∈ V ⊔ V' := by rw [hc.sup_eq_top]; trivial
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 hv
    exact Submodule.mem_sup.2 ⟨x, hx, y, hy, hxy⟩

theorem gram [CharZero F] (ρ : Gm →* Matrix (Fin n) (Fin n) F)
    (hs0 : IsSemisimpleModule (MonoidAlgebra F Gm) (ColumnModule (liftM ρ))) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (u : ι → Gm) (T' : Matrix ι ι F),
      (Matrix.of fun i l => (ρ (u i) * ρ (u l)).trace) * T' = 1 ∧
      ∀ g, ρ g = ∑ i, (∑ l, (ρ g * ρ (u l)).trace * T' l i) • ρ (u i) := by
  classical
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent F (Set.range ρ)
  have hfin : b.Finite := hli.setFinite
  have := hfin.fintype
  have hch : ∀ i : b, ∃ g, ρ g = i.1 := fun i => hbS i.2
  choose u hu using hch
  let R : b → Matrix (Fin n) (Fin n) F := fun i => ρ (u i)
  have hR : R = Subtype.val := funext hu
  have hliR : LinearIndependent F R := by rw [hR]; exact hli
  have hsp : Submodule.span F (Set.range R) = Submodule.span F (Set.range ρ) := by
    rw [hR, Subtype.range_coe]; exact hspan
  let T : Matrix b b F := Matrix.of fun i l => (ρ (u i) * ρ (u l)).trace
  have hdet : T.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    let xA : MonoidAlgebra F Gm := ∑ i, c i • MonoidAlgebra.of F Gm (u i)
    have hxm : liftM ρ xA = ∑ i, c i • R i := by
      simp only [xA, map_sum, map_smul, liftM_of, R]
    let l0 : Matrix (Fin n) (Fin n) F →ₗ[F] F :=
      (Matrix.traceLinearMap (Fin n) F F).comp (LinearMap.mulRight F (liftM ρ xA))
    have hl0 : Submodule.span F (Set.range R) ≤ LinearMap.ker l0 := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨l, rfl⟩
      have h1 := congrFun hc l
      change (R l * liftM ρ xA).trace = 0
      rw [hxm, Finset.mul_sum, Matrix.trace_sum]
      simp only [mulVec, dotProduct, T, Matrix.of_apply, Pi.zero_apply] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
    have hk : ∀ v : ColumnModule (liftM ρ), xA • v = 0 := by
      refine kill_semi (F := F) xA fun y => ?_
      rw [tr_eq, map_mul]
      have h2 : liftM ρ y ∈ LinearMap.ker l0 := hl0 (hsp ▸ lift_mem_span ρ y)
      exact h2
    have hx0 : liftM ρ xA = 0 := by
      refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
      have h2 : liftM ρ xA *ᵥ v = 0 := hk v
      simp [Matrix.toLin'_apply, h2]
    rw [hxm] at hx0
    have hc' := Fintype.linearIndependent_iff.1 hliR c hx0
    exact hc0 (funext hc')
  refine ⟨b, inferInstance, inferInstance, u, T⁻¹, Matrix.mul_nonsing_inv T (Ne.isUnit hdet), ?_⟩
  have hTT : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T (Ne.isUnit hdet)
  let f : b → (Matrix (Fin n) (Fin n) F →ₗ[F] F) := fun i =>
    ∑ l, T⁻¹ l i • (Matrix.traceLinearMap (Fin n) F F).comp (LinearMap.mulRight F (R l))
  let Ψ : Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F :=
    ∑ i, (f i).smulRight (R i)
  have hΨ : ∀ M, Ψ M = ∑ i, (∑ l, (M * R l).trace * T⁻¹ l i) • R i := by
    intro M
    simp only [Ψ, f, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, Matrix.traceLinearMap_apply, LinearMap.mulRight_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hon : Set.EqOn Ψ (LinearMap.id : Matrix (Fin n) (Fin n) F →ₗ[F] _) (Submodule.span F (Set.range R)) := by
    refine LinearMap.eqOn_span' ?_
    rintro _ ⟨m, rfl⟩
    rw [hΨ]
    have h1 : ∀ i, ∑ l, (R m * R l).trace * T⁻¹ l i = (1 : Matrix b b F) m i := fun i => by
      rw [← hTT, Matrix.mul_apply]; rfl
    simp only [h1, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, LinearMap.id_apply]
  intro g
  have h1 := hon (show ρ g ∈ (Submodule.span F (Set.range R) : Set _) from
    hsp ▸ Submodule.subset_span ⟨g, rfl⟩)
  rw [hΨ] at h1
  exact h1.symm

end PhiModuleTheory.T.SemisimpleGramLift
end
section

open Filter Matrix Module
open PhiModuleTheory.T.BoundedSequenceResidue PhiModuleTheory.T.MatrixProductBound PhiModuleTheory.T.MatrixLiftEstimate PhiModuleTheory.T.SemisimpleOfTraceForm PhiModuleTheory.T.SemisimpleGramLift

namespace PhiModuleTheory.T.SemisimpleLimitAlgebra

section field
variable {k Γ : Type} [Field k] [Monoid Γ] {n : ℕ}

theorem ssK (rs : Γ →* Matrix (Fin n) (Fin n) k) {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → Γ)
    (hdet : (Matrix.of fun i l => (rs (u i) * rs (u l)).trace).det ≠ 0)
    (hsp : ∀ g, rs g ∈ Submodule.span k (Set.range fun i => rs (u i))) :
    IsSemisimpleModule (MonoidAlgebra k Γ) (ColumnModule (liftM rs)) := by
  refine isSemisimpleModule_of_traceForm_nondegenerate ?_
  rintro _ ⟨a, rfl⟩ hy
  have hle : Submodule.span k (Set.range rs) ≤ Submodule.span k (Set.range fun i => rs (u i)) :=
    Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact hsp g)
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun k |>.1 (hle (lift_mem_span rs a))
  change ∑ i, c i • rs (u i) = _ at hc
  have h0 : c ᵥ* (Matrix.of fun i l => (rs (u i) * rs (u l)).trace) = 0 := by
    funext l
    have h1 := hy (rs (u l)) ⟨MonoidAlgebra.of k Γ (u l), liftM_of rs (u l)⟩
    have h2 : (liftM rs) a = ∑ i, c i • rs (u i) := hc.symm
    change (liftM rs a * rs (u l)).trace = 0 at h1
    rw [h2, Finset.sum_mul, Matrix.trace_sum] at h1
    simp only [vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hc0 : c = 0 := by
    by_contra hne
    exact hdet (Matrix.exists_vecMul_eq_zero_iff.1 ⟨c, hne, h0⟩)
  change liftM rs a = 0
  rw [← hc, hc0]
  simp

theorem weight_block_entries_conj [CharZero k] (sK rK : Γ →* Matrix (Fin n) (Fin n) k) {ι : Type} [Fintype ι]
    [DecidableEq ι] (u : ι → Γ)
    (hdet : (Matrix.of fun i l => (rK (u i) * rK (u l)).trace).det ≠ 0)
    (hsp : ∀ g, rK g ∈ Submodule.span k (Set.range fun i => rK (u i)))
    (htrg : ∀ g, (sK g).trace = (rK g).trace) :
    ∃ (X X' Y Y' : Matrix (Fin n) (Fin n) k) (w : Fin n → ℕ), X * X' = 1 ∧ X' * X = 1 ∧
      Y * Y' = 1 ∧ Y' * Y = 1 ∧ ∀ (g : Γ) (i j : Fin n),
        (w j < w i → (X * sK g * X') i j = 0) ∧
        (w i = w j → (X * sK g * X') i j = (Y * rK g * Y') i j) ∧
        (w i ≠ w j → (Y * rK g * Y') i j = 0) := by
  have hssK := ssK rK u hdet hsp
  have htrA : ∀ a : MonoidAlgebra k Γ, (liftM sK a).trace = (liftM rK a).trace := by
    intro a
    induction a using MonoidAlgebra.induction_on with
    | of g => rw [liftM_of, liftM_of]; exact htrg g
    | add f g hf hg => rw [map_add, map_add, Matrix.trace_add, Matrix.trace_add, hf, hg]
    | smul c f hf => rw [map_smul, map_smul, Matrix.trace_smul, Matrix.trace_smul, hf]
  obtain ⟨X, X', Y, Y', w, h1, h2, h3, h4, hall⟩ := alg (liftM sK) (liftM rK) hssK htrA
  refine ⟨X, X', Y, Y', w, h1, h2, h3, h4, fun g i j => ?_⟩
  have h := hall (MonoidAlgebra.of _ _ g) i j
  rwa [liftM_of, liftM_of] at h

end field

theorem tr_map {R S : Type} [Ring R] [Ring S] {n : ℕ} (f : R →+* S)
    (M : Matrix (Fin n) (Fin n) R) : f M.trace = (f.mapMatrix M).trace := by
  simp [Matrix.trace, map_sum]

variable {F : Type} [NormedField F] {U : Ultrafilter ℕ} {n : ℕ} {Gm : Type} [Monoid Gm]

theorem eM_ext {A B : Matrix (Fin n) (Fin n) (Bd F)} (h : ∀ j, eM j A = eM j B) : A = B := by
  exact Matrix.ext fun a b => Bd.ext' fun j => congrFun (congrFun (h j) a) b

def bM (t : ℕ → Gm →* Matrix (Fin n) (Fin n) F) (ht : ∀ j g a b, ‖t j g a b‖ ≤ 1) :
    (ℕ → Gm) →* Matrix (Fin n) (Fin n) (Bd F) where
  toFun g := lft (fun j => t j (g j)) (fun j => ht j (g j))
  map_one' := eM_ext fun j => by
    rw [eM_lft_eq_self, map_one]
    simp
  map_mul' g h := eM_ext fun j => by
    rw [map_mul, eM_lft_eq_self, eM_lft_eq_self, eM_lft_eq_self]
    simp

theorem eval_boundedMatrix (t : ℕ → Gm →* Matrix (Fin n) (Fin n) F) (ht : ∀ j g a b, ‖t j g a b‖ ≤ 1)
    (g : ℕ → Gm) (j : ℕ) : eM j (bM t ht g) = t j (g j) := eM_lft_eq_self _ (fun j => ht j (g j)) j

variable (U) in
noncomputable def residueMatrixHom₂ (t : ℕ → Gm →* Matrix (Fin n) (Fin n) F) (ht : ∀ j g a b, ‖t j g a b‖ ≤ 1) :
    (ℕ → Gm) →* Matrix (Fin n) (Fin n) (BoundedQuotientResidueField F U) :=
  (rM (F := F) (U := U) (n := n) : _ →* _).comp (bM t ht)

theorem residueMatrixRep_apply (t : ℕ → Gm →* Matrix (Fin n) (Fin n) F) (ht : ∀ j g a b, ‖t j g a b‖ ≤ 1)
    (g : ℕ → Gm) : residueMatrixHom₂ U t ht g = rM (bM t ht g) := rfl

theorem lim_U [CharZero F] (ϖ : F) (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1)
    (sq : ℕ → Gm →* Matrix (Fin n) (Fin n) F) (rq : Gm →* Matrix (Fin n) (Fin n) F)
    (hs : ∀ j g a b, ‖sq j g a b‖ ≤ 1) (hr : ∀ g a b, ‖rq g a b‖ ≤ 1)
    (hss : ∀ V : Submodule F (Fin n → F), (∀ g, ∀ v ∈ V, rq g *ᵥ v ∈ V) →
      ∃ V' : Submodule F (Fin n → F), (∀ g, ∀ v ∈ V', rq g *ᵥ v ∈ V') ∧ IsCompl V V')
    (ε : ℕ → ℝ) (hε : ∀ c : ℝ, 0 < c → ∀ᶠ j in (U : Filter ℕ), ε j < c)
    (htr : ∀ j g, ‖(sq j g).trace - (rq g).trace‖ ≤ ε j) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in (U : Filter ℕ), ∃ Z Z' : Matrix (Fin n) (Fin n) F, Z * Z' = 1 ∧ Z' * Z = 1 ∧
      ∀ g a b, ‖(Z * sq j g * Z' - rq g) a b‖ ≤ η := by
  have hcz : CharZero (BoundedQuotientResidueField F U) := charZero_boundedQuotientResidueField
  obtain ⟨ι, _, _, u, T', hT, hco⟩ := gram rq (ss0 rq hss)
  let rB := bM (fun _ => rq) (fun _ => hr)
  let sB := bM sq hs
  let rK := residueMatrixHom₂ U (fun _ => rq) (fun _ => hr)
  let sK := residueMatrixHom₂ U sq hs
  let uc : ι → ℕ → Gm := fun i _ => u i
  let cM : Matrix (Fin n) (Fin n) F →+* Matrix (Fin n) (Fin n) (Bd F) := (cst F).mapMatrix
  have hrc : ∀ i, rB (uc i) = cM (rq (u i)) := fun i => by
    ext a b : 2
    rfl
  have hspB : ∀ g, rB g = ∑ i, (∑ l, (rB g * cM (rq (u l))).trace * cst F (T' l i)) •
      cM (rq (u i)) := by
    intro g
    refine eM_ext fun j => ?_
    have hc : ∀ A, eM j (cM A) = A := fun A => by
      ext a b
      rfl
    have hb : eM j (rB g) = rq (g j) := eval_boundedMatrix _ _ g j
    have hs1 : ∀ (c : Bd F) (M : Matrix (Fin n) (Fin n) (Bd F)),
        eM j (c • M) = ev F j c • eM j M := fun c M => by
      ext a b
      simp [ev_apply]
    rw [hb, map_sum]
    conv_lhs => rw [hco (g j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs1, hc, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, tr_map, map_mul, hb, hc, ev_cst]
  have hsp : ∀ g, rK g ∈ Submodule.span (BoundedQuotientResidueField F U) (Set.range fun i => rK (uc i)) := by
    intro g
    have e1 : rK g = ∑ i, res F U (∑ l, (rB g * cM (rq (u l))).trace * cst F (T' l i)) •
        rK (uc i) := by
      change rM (rB g) = ∑ i, _ • rM (rB (uc i))
      conv_lhs => rw [hspB g]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrc]
      ext a b
      simp
    rw [e1]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hdet : (Matrix.of fun i l => (rK (uc i) * rK (uc l)).trace).det ≠ 0 := by
    let ιk : F →+* BoundedQuotientResidueField F U := (res F U).comp (cst F)
    have e1 : (Matrix.of fun i l => (rK (uc i) * rK (uc l)).trace) =
        ιk.mapMatrix (Matrix.of fun i l => (rq (u i) * rq (u l)).trace) := by
      ext i l
      have e2 : ∀ i, rK (uc i) = ιk.mapMatrix (rq (u i)) := fun i => by
        change rM (rB (uc i)) = _
        rw [hrc]
        ext a b
        rfl
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
      rw [e2, e2, ← map_mul, ← tr_map]
    rw [e1, ← RingHom.map_det]
    have e3 := congrArg Matrix.det hT
    rw [Matrix.det_mul, Matrix.det_one] at e3
    have e4 : (Matrix.of fun i l => (rq (u i) * rq (u l)).trace).det ≠ 0 := left_ne_zero_of_mul_eq_one e3
    exact (map_ne_zero ιk).2 e4
  have htrg : ∀ g, (sK g).trace = (rK g).trace := by
    intro g
    have e1 : (sK g).trace = res F U (sB g).trace := (tr_map (res F U) (sB g)).symm
    have e2 : (rK g).trace = res F U (rB g).trace := (tr_map (res F U) (rB g)).symm
    rw [e1, e2, ← sub_eq_zero, ← map_sub, res_eq_zero]
    intro c hc
    filter_upwards [hε c hc] with j hj
    have e3 : ((sB g).trace - (rB g).trace).1 j = (sq j (g j)).trace - (rq (g j)).trace := by
      have e4 : ev F j (sB g).trace = (sq j (g j)).trace := by
        rw [tr_map]; exact congrArg _ (eval_boundedMatrix _ _ g j)
      have e5 : ev F j (rB g).trace = (rq (g j)).trace := by
        rw [tr_map]; exact congrArg _ (eval_boundedMatrix _ _ g j)
      rw [← e4, ← e5]
      rfl
    rw [e3]
    exact (htr j (g j)).trans_lt hj
  obtain ⟨X, X', Y, Y', w, hXX, hXX', hYY, hYY', hall⟩ := weight_block_entries_conj sK rK uc hdet hsp htrg
  obtain ⟨X1, X2, hX1, h12, h21⟩ := exists_invertible_bounded_lift (U := U) X (Matrix.isUnit_det_of_right_inverse hXX)
  obtain ⟨Y1, Y2, hY1, k12, k21⟩ := exists_invertible_bounded_lift (U := U) Y (Matrix.isUnit_det_of_right_inverse hYY)
  have hX2 : rM X2 = X' := by
    have e1 : X * rM X2 = 1 := by rw [← hX1, ← map_mul, h12, map_one]
    exact (left_inv_eq_right_inv hXX' e1).symm
  have hY2 : rM Y2 = Y' := by
    have e1 : Y * rM Y2 = 1 := by rw [← hY1, ← map_mul, k12, map_one]
    exact (left_inv_eq_right_inv hYY' e1).symm
  refine est 1 ϖ h0 h1 (fun j g => sq j g) rq hs hr X1 X2 Y1 Y2 h12 h21 k12 k21 w ?_ hη
  intro g a b
  have h := hall g a b
  have eT : X * sK g * X' = rM (X1 * sB g * X2) := by
    rw [map_mul, map_mul, hX1, hX2]; rfl
  have eU : Y * rK g * Y' = rM (Y1 * rB g * Y2) := by
    rw [map_mul, map_mul, hY1, hY2]; rfl
  have eT' : (X * sK g * X') a b = res F U ((X1 * sB g * X2) a b) := congrFun (congrFun eT a) b
  have eU' : (Y * rK g * Y') a b = res F U ((Y1 * rB g * Y2) a b) := congrFun (congrFun eU a) b
  rw [eT', eU'] at h
  refine ⟨fun hh => res_eq_zero.1 (h.1 hh), fun hh => res_eq_zero.1 ?_,
    fun hh => res_eq_zero.1 (h.2.2 hh)⟩
  rw [map_sub, sub_eq_zero]
  exact h.2.1 hh

end PhiModuleTheory.T.SemisimpleLimitAlgebra
end
section

open Filter Matrix Topology
open PhiModuleTheory.T.SemisimpleLimitAlgebra

namespace PhiModuleTheory.T.ApproximateConjugationLimit

variable {F : Type} [NormedField F] [CharZero F] {n : ℕ} {Gm : Type} [Monoid Gm]

def Good (sq : ℕ → Gm →* Matrix (Fin n) (Fin n) F) (rq : Gm →* Matrix (Fin n) (Fin n) F) (η : ℝ)
    (j : ℕ) : Prop :=
  ∃ Z Z' : Matrix (Fin n) (Fin n) F, Z * Z' = 1 ∧ Z' * Z = 1 ∧
    ∀ g a b, ‖(Z * sq j g * Z' - rq g) a b‖ ≤ η

theorem exists_conj_tendsto_uniformly (ϖ : F) (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1)
    (sq : ℕ → Gm →* Matrix (Fin n) (Fin n) F) (rq : Gm →* Matrix (Fin n) (Fin n) F)
    (hs : ∀ j g a b, ‖sq j g a b‖ ≤ 1) (hr : ∀ g a b, ‖rq g a b‖ ≤ 1)
    (hss : ∀ V : Submodule F (Fin n → F), (∀ g, ∀ v ∈ V, rq g *ᵥ v ∈ V) →
      ∃ V' : Submodule F (Fin n → F), (∀ g, ∀ v ∈ V', rq g *ᵥ v ∈ V') ∧ IsCompl V V')
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (htr : ∀ j g, ‖(sq j g).trace - (rq g).trace‖ ≤ ε j) :
    ∃ (Zs Zs' : ℕ → Matrix (Fin n) (Fin n) F) (ε' : ℕ → ℝ), (∀ j, Zs j * Zs' j = 1) ∧
      (∀ j, Zs' j * Zs j = 1) ∧ Tendsto ε' atTop (𝓝 0) ∧
      ∀ j g a b, ‖(Zs j * sq j g * Zs' j - rq g) a b‖ ≤ ε' j := by
  have step : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, Good sq rq η j := by
    intro η hη
    by_contra hcon
    rw [not_eventually] at hcon
    have hne : NeBot (atTop ⊓ 𝓟 {j | ¬Good sq rq η j}) := frequently_mem_iff_neBot.1 hcon
    let U : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {j | ¬Good sq rq η j})
    have hle : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 {j | ¬Good sq rq η j} := Ultrafilter.of_le _
    have hUa : (U : Filter ℕ) ≤ atTop := hle.trans inf_le_left
    have hUs : ∀ᶠ j in (U : Filter ℕ), ¬Good sq rq η j :=
      (hle.trans inf_le_right) (mem_principal_self _)
    have hεU : ∀ c : ℝ, 0 < c → ∀ᶠ j in (U : Filter ℕ), ε j < c := fun c hc =>
      (hε.eventually (Iio_mem_nhds hc)).filter_mono hUa
    have hg := lim_U (U := U) ϖ h0 h1 sq rq hs hr hss ε hεU htr hη
    obtain ⟨j, hj1, hj2⟩ := (hUs.and hg).exists
    exact hj1 hj2
  have hmono : ∀ {a b : ℝ} {j}, a ≤ b → Good sq rq a j → Good sq rq b j := by
    rintro a b j hab ⟨Z, Z', e1, e2, h⟩
    exact ⟨Z, Z', e1, e2, fun g x y => (h g x y).trans hab⟩
  have hone : ∀ j, Good sq rq 2 j := fun j => ⟨1, 1, by simp, by simp, fun g a b => by
    rw [Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply]
    have := norm_sub_le (sq j g a b) (rq g a b)
    have h2 := hs j g a b
    have h3 := hr g a b
    linarith⟩
  let A : ℕ → Set ℝ := fun j => {η | 0 ≤ η ∧ Good sq rq η j}
  have hAn : ∀ j, (A j).Nonempty := fun j => ⟨2, by norm_num, hone j⟩
  have hAb : ∀ j, BddBelow (A j) := fun j => ⟨0, fun _ h => h.1⟩
  let δ : ℕ → ℝ := fun j => sInf (A j)
  have hδ0 : ∀ j, 0 ≤ δ j := fun j => le_csInf (hAn j) fun _ h => h.1
  have hδ : Tendsto δ atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    filter_upwards [step (e / 2) (by positivity)] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ0 j)]
    have := csInf_le (hAb j) (show e / 2 ∈ A j from ⟨by positivity, hj⟩)
    have h3 : δ j ≤ e / 2 := this
    linarith
  let ε' : ℕ → ℝ := fun j => δ j + 1 / ((j : ℝ) + 1)
  have hg : ∀ j, Good sq rq (ε' j) j := by
    intro j
    have hlt : sInf (A j) < ε' j := by
      have : 0 < 1 / ((j : ℝ) + 1) := by positivity
      simp only [ε', δ]
      linarith
    obtain ⟨η, hη, hlt'⟩ := exists_lt_of_csInf_lt (hAn j) hlt
    exact hmono hlt'.le hη.2
  choose Zs Zs' e1 e2 h using hg
  refine ⟨Zs, Zs', ε', e1, e2, ?_, h⟩
  have ht := hδ.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at ht
  exact ht

end PhiModuleTheory.T.ApproximateConjugationLimit
end
section

open Filter Matrix Topology
open PadicHodge

namespace PhiModuleTheory.T

namespace SubgroupMatrixHom

variable {F G : Type} [Field F] [Group G] {n : ℕ}

def toHom (S : Subgroup G) (r : G → GL (Fin n) F) (h : ∀ a ∈ S, ∀ b ∈ S, r (a * b) = r a * r b) :
    S →* Matrix (Fin n) (Fin n) F where
  toFun g := (r g).val
  map_one' := by
    have h1 := h 1 S.one_mem 1 S.one_mem
    rw [mul_one] at h1
    have h2 : r 1 = 1 := left_eq_mul.1 h1
    simp [h2]
  map_mul' a b := by
    change (r (a.1 * b.1)).val = _
    rw [h a.1 a.2 b.1 b.2]
    rfl

end SubgroupMatrixHom

open SubgroupMatrixHom

theorem pLim (p : ℕ) [Fact p.Prime] : ConjugatesConvergeOfTraces p := by
  intro G _ S n r s ε hr hs hr1 hs1 hss hε htr
  have hp0 : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp1 : ‖(p : Qp p)‖ < 1 := by
    have e1 : (p : Qp p) = algebraMap ℚ_[p] (Qp p) (p : ℚ_[p]) := (map_natCast _ _).symm
    rw [e1]
    have e2 := PadicAlgCl.norm_extends p (p : ℚ_[p])
    exact e2.trans_lt Padic.norm_p_lt_one
  obtain ⟨Zs, Zs', ε', e1, e2, ht, hb⟩ := ApproximateConjugationLimit.exists_conj_tendsto_uniformly (p : Qp p) hp0 hp1
    (fun j => toHom S (s j) (hs j)) (toHom S r hr)
    (fun j g a b => hs1 j g.1 g.2 a b) (fun g a b => hr1 g.1 g.2 a b)
    (fun V hV => by
      obtain ⟨V', h1, h2⟩ := hss V fun g hg v hv => hV ⟨g, hg⟩ v hv
      exact ⟨V', fun g v hv => h1 g.1 g.2 v hv, h2⟩)
    ε hε (fun j g => htr j g.1 g.2)
  refine ⟨fun j => ⟨Zs j, Zs' j, e1 j, e2 j⟩, ε', ht, fun j g hg i k => ?_⟩
  exact hb j ⟨g, hg⟩ i k

end PhiModuleTheory.T
end
