import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Jets.FiniteTests
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Jets.NormDetection

noncomputable section

namespace SteinbergRankThree.Coordinates.Lower
open Filter Topology GaussianFoundations Maass RankTwoForms Half Lam Lam.Dim Matrix MulOpposite MeasureTheory
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H β γ : Type} [Leaf P] {𝕜 : Coef} {ι : σ → Type}

def IsFamily (𝕜 : Coef) (F : ∀ i, ι i → P → Cl) : Prop := ∀ R, ∃ t, ∀ᶠ i in σ.𝒰, ∀ u, F i u ∈ Sec 𝕜 (region P R) fun _ => Lam.size t i

theorem isFn_comb {n : Type} [Fintype n] {x : n → Cl} {F : n → P → Cl} (h : ∀ u, x u ∈ 𝕜) (k : ∀ u, IsFn 𝕜 (F u)) : IsFn 𝕜 (∑ u, x u • F u) :=
  mem_Fn.1 (sum_mem fun u _ => (Fn 𝕜 P).smul_mem (mem_Fn.2 (k u)) ⟨x u, h u⟩)

theorem comb_le {n : Type} [Fintype n] {x : n → Cl} {F : n → P → Cl} {y s t} {i : σ} (h : ∀ u, ‖x u‖₊ ≤ Lam.size s i)
    (k : ∀ u, ‖F u y‖₊ ≤ Lam.size t i) : ‖(∑ u, x u • F u) y‖₊ ≤ Lam.size (s + t) i := by
  rw [Finset.sum_apply, size_add]
  exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun u _ => (nnnorm_mul (x u) (F u y)).trans_le (mul_le_mul' (h u) (k u))

variable {J : Jets K P} {F : ∀ i, J.Idx i → P → Cl}

namespace IsFamily
variable (h : IsFamily 𝕜 F)
include h

theorem isFn : ∀ᶠ i in σ.𝒰, ∀ u, IsFn 𝕜 (F i u) := let ⟨_, h⟩ := h 0; h.mono fun _ h u => (h u).1

theorem isIn {Λ : σ → Set (P → Cl)} (k : ∀ᶠ i in σ.𝒰, ∀ u, F i u ∈ Λ i) : J.In Λ fun z => ordOp K J.chart (jetMat J F z) :=
  .of_ordinary (ordinary_jetMat J h) (by filter_upwards [h.isFn, k] with i h k v using ⟨_, k v, funext (jet_eq J (h v) i)⟩)

def lift : J.Fun := .mk (fun z => ordOp K J.chart (jetMat J F z)) fun R => (h R).imp fun _ k => (h.isIn k).bdd

theorem lift_apply (z) : h.lift z = ordOp K J.chart (jetMat J F z) := rfl

theorem isOper (z : P) : IsOper fun i f => ∑ u, jet J i z f u • F i u := by
  refine ⟨?_, fun R => ?_⟩
  · obtain ⟨𝕜₀, l, k⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_has z)).exists
    refine ⟨𝕜₀, h.isFn.mono fun i a 𝕜' m => ⟨fun b => ?_, by simp [add_smul, Finset.sum_add_distrib], by simp [Finset.smul_sum, mul_smul]⟩⟩
    exact isFn_comb (jet_mem J b (fun v => m (k v)) i) fun u => (a u).mono (l.trans m)
  · obtain ⟨t, b⟩ := h R
    exact ⟨level z, _, b.mono fun i b 𝕜' f m y k =>
      comb_le (jet_le J (level_le.1 le_rfl) (t := 0) (by rwa [Lam.size_zero])) fun u => (b u).2 y k⟩

theorem app_apply (z y : P) (s : J.Fun) : J.app (fun i f => ∑ u, jet J i z f u • F i u) s y = h.lift y * s z :=
  Jets.app_apply (h.isOper z) (ordinary_jetMat J h y) (by
    obtain ⟨𝕜, l⟩ := (h.isOper z).linear
    filter_upwards [l] with i l f a
    rw [jetMat_mulVec, jet_eq J a, jet_eq J ((l 𝕜 le_rfl).isFn (a.mono bot_le))]) s

end IsFamily

variable (J) in
theorem exists_family (z : P) {c : ∀ i, Matrix (J.Idx i) (J.Idx i) Cl} (o : Ordinary c) : ∃ 𝕜 F, IsFamily 𝕜 F ∧ ∀ᶠ i in σ.𝒰, jetMat J F z i = c i := by
  obtain ⟨𝕜, m, k⟩ := (o.eventually_coef.and (Coef.eventually_has z)).exists
  refine ⟨𝕜, fun i v => ∑ u, c i u v • monomialAt z (J.deg i u), fun R => ?_, .of_forall fun i => ?_⟩
  · obtain ⟨r, p, l⟩ := o.exists_le
    obtain ⟨s, a⟩ := (IsCount.N (σ := σ)).pow_le_size ⟨r, p.le⟩
    obtain ⟨t, b⟩ := ((IsCount.N (σ := σ)).mul_const (Fintype.card (Var P))).pow_le_size (ℓ ^ (R ⊔ level z))
    refine ⟨s + t, ?_⟩
    filter_upwards [m, l, a, b] with i m l a b v
    refine ⟨isFn_comb (m · v) fun _ => isFn_monomialAt k _, fun y h => comb_le (fun u => le_trans (l u v) a) fun u => le_trans ?_ b⟩
    rw [pow_mul]
    exact (monomial_le (level_le.1 le_sup_right) (level_le.1 (le_sup_of_le_left (level_le.2 h))) _).trans
      (Finset.prod_le_pow_card _ _ _ fun v _ => pow_le_pow_right₀ (one_le_pow₀ (mod_cast one_lt_ell.le)) (J.deg_lt i u v).le)
  · classical
    ext u v
    simp [jetMat, ← jet_eq J (isFn_monomialAt k _), Jets.jet, taylor_monomialAt, MvPowerSeries.coeff_monomial]

variable [TopologicalSpace H] [MeasureSpace H] [OpensMeasurableSpace H] {L : Cuts K P H}

theorem IsFamily.le {F : ∀ i, L.Idx i → P → Cl} (h : IsFamily 𝕜 F) {ρ : σ → P → ℝ≥0} (k : ∀ R, ∀ᶠ i in σ.𝒰, ∀ u, F i u ∈ Sec 𝕜 (region P R) (ρ i))
    {T : Set H} (m : MeasurableSet T) : L.Le (L.only T h.lift) fun i _ => ρ i := by
  refine ⟨by rw [Cuts.only_only .univ m, Set.univ_inter], 𝕜,
    .only (ρ := fun i _ => ρ i) (fun R Z τ z l => ?_) m fun _ => .of_forall fun _ _ _ _ _ => le_rfl⟩
  obtain e | ⟨g, n⟩ := (Z ∩ L.window).eq_empty_or_nonempty
  · simp only [← Cuts.only_apply, Cuts.only_congr z .empty fun g w => iff_of_false (fun k => e.le ⟨k, w⟩) id]
    intro _ _ _ _; simp
  · simp only [lift_apply, ← (L.off_cut Z _).eq]
    refine Spanned.mul_right (h.isIn ?_) (L.norm_cut Z)
    filter_upwards [k R, l] with i k l u using ⟨(k u).1, fun y r => ((k u).2 y r).trans (l g n y r)⟩

theorem norm_le_of_control [Nonempty P] [Fintype β] [Finite γ] {F : β → ∀ i, L.Idx i → P → Cl} (h : ∀ l, IsFamily 𝕜 (F l))
    {c : β → ∀ i, Matrix (L.Idx i) (L.Idx i) Cl} (oc : ∀ l, Ordinary (c l)) {B : γ → σ → (P → Cl) → P → Cl} (oB : ∀ j, IsOper (B j))
    {τ : σ → P → ℝ≥0} (w : IsWeight fun i (_ : H) => τ i) {x : β → Bop K} (cut : ∀ l, L.cut .univ * x l = x l) {e : L.Fun} (le : L.Le e fun i _ => τ i)
    (zero : ∀ j, L.app (B j) (∑ l, op (x l) • (h l).lift + e) = 0)
    (ord : ∀ᶠ 𝕜' : Coef in atTop, ∀ (x : ∀ i, β → L.Idx i → Cl) (f : σ → P → Cl), (∀ i l u, x i l u ∈ 𝕜') →
      (∀ R, ∀ᶠ i in σ.𝒰, f i ∈ Sec 𝕜' (region P R) (τ i)) → (∀ j, IsNull fun i => B j i (∑ l, ∑ u, x i l u • F l i u + f i)) →
        ∀ᶠ i in σ.𝒰, ‖∑ l, c l i *ᵥ x i l‖ ≤ 1) : ‖∑ l, ordOp K L.chart (c l) * x l‖ ≤ 1 := by
  obtain ⟨z⟩ := ‹Nonempty P›
  obtain ⟨_, U, u, one⟩ := exists_family L.toJets z (c := fun _ => 1) .one
  choose _ C k eq using fun l => exists_family L.toJets z (oc l)
  have val (l) : (op (x l) • u.lift) z = x l := by simp [u.lift_apply, ordOp_congr _ one, L.chart_one]
  choose b st using fun l => Cuts.exists_le (L := L) (s := op (x l) • u.lift) (by
    ext1 y; simp only [Cuts.only_apply, Jets.smul_apply, u.lift_apply, unop_op]; rw [← (L.off_cut _ _).left_comm, cut])
  let s (o : Option β) : L.Fun := o.elim e fun l => op (x l) • u.lift
  let ρ (o : Option β) : σ → H → P → ℝ≥0 := o.elim (fun i _ => τ i) fun l => stair (b l)
  have ls : ∀ o, L.Le (s o) (ρ o) := Option.forall.2 ⟨le, st⟩
  have null (j) := (((Cuts.Models.sum (L := L) (F := .univ) fun l _ => (Cuts.Models.var (some l)).app ((h l).isOper z)).add (.var none)).app
    (oB j)).null (s := s) (by convert zero j with l; swap; rfl; ext1 y; rw [(h l).app_apply]; exact congrArg _ (val l)) ρ
  obtain ⟨𝕜', ord, has, null, ov⟩ :=
    (ord.and ((Coef.eventually_has z).and ((eventually_all.2 null).and (eventually_all.2 fun o => (ls o).eventually)))).exists
  have m := Cuts.Models.sum (L := L) (F := .univ) fun l _ => (Cuts.Models.var (some l)).app ((k l).isOper z)
  obtain ⟨𝕜₁, l₁, fn⟩ := ((eventually_ge_atTop 𝕜').and m.isFn).exists
  have := (IsTest.jet L.toJets z).norm_le (m.isIn (ρ := ρ) (Λ := fun i => {f | ‖L.jet i z f‖ ≤ 1}) (Option.forall.2 ⟨w, fun l => (isMetric_stair (b l)).1⟩) ov
    (fun o => (ls o).1) ?_) zero_le_one (.of_forall fun _ _ h => by rwa [one_pow])
  · simpa only [Jets.coe_sum, Finset.sum_apply, (k _).app_apply, s, Option.elim, val, IsFamily.lift_apply, ordOp_congr _ (eq _)] using this
  filter_upwards [L.shadow_obeys 𝕜' s ρ, eventually_all.2 null] with y ⟨_, f, o⟩ n
  filter_upwards [ord (fun i l => jet L.toJets i z (y.f i l)) (y.f · none) (fun i l => jet_mem _ (f i l) has i) (o none) n,
    eventually_all.2 eq, fn] with i r eq fn
  change ‖_‖ ≤ _
  simpa only [jet_eq _ (fn (y.g i) _ fun o => (f i o).mono l₁), ← eq, jetMat_mulVec, ← map_sum] using r

end SteinbergRankThree.Coordinates.Lower
