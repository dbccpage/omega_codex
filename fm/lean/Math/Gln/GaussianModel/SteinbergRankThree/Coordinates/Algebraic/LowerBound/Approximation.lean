import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.LowerBound.KernelLength
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.LowerBound.LabelledFunctions
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials

noncomputable section

namespace SteinbergRankThree.Coordinates.Lower
open Filter Topology GaussianFoundations Maass RankTwoForms Half Lam Matrix MulOpposite MeasureTheory Real
open Many (Tests Over AtMost length)
open Fintype (card)
open scoped NNReal

attribute [-instance] NumberField.IsCMField.starRing

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H α γ : Type} [Leaf P] {𝕜 : Coef} {ι κ : σ → Type}
  [∀ i, Fintype (ι i)] {d M C : ℝ}

theorem exists_blocks [∀ i, DecidableEq (ι i)] (J : Jets K P) (𝕜 : Coef) (t : Tendsto (fun i => (card (ι i) / σ.N i ^ card (Var P) : ℝ)) σ.𝒰 (𝓝 d)) :
    ∃ (n : ℕ) (E : ∀ i, Matrix (ι i) (Fin (n + 1) × J.Idx i) Cl), (∀ i u v, E i u v ∈ 𝕜.int) ∧
      ∀ᶠ i in σ.𝒰, card (ι i) ≤ card (Fin (n + 1) × J.Idx i) ∧ E i * (E i)ᵀ = 1 := by
  classical
  have j := Lam.tendsto_card_jet (P := P) (n := σ.N) (t := 1) (by simp [(σ.N_pos _).ne']) one_pos
  obtain ⟨n, l⟩ := exists_nat_gt (d * (card (Var P)).factorial)
  have c : ∀ᶠ i in σ.𝒰, card (ι i) ≤ card (Fin (n + 1) × J.Idx i) := by
    filter_upwards [t.eventually_lt (j.const_mul (n + 1 : ℝ)) (by rw [one_pow, mul_one_div, lt_div_iff₀ (by positivity)]; linarith)] with i h
    choose f e using fun d : Jet P (σ.N i) => J.exists_deg i d.2
    have := σ.N_pos i
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)] at h
    grw [Fintype.card_prod, Fintype.card_fin, ← Fintype.card_le_of_injective f fun a b h => Subtype.ext (by rw [← e, h, e])]
    exact_mod_cast h.le
  obtain ⟨f, k⟩ := Filter.skolem.1 (c.mono fun i h => let ⟨f⟩ := Function.Embedding.nonempty_of_card_le h; Exists.intro (p := Function.Injective) f f.2)
  refine ⟨n, fun i => .of fun u v => if f i u = v then 1 else 0, fun i u v => by simp only [of_apply]; split <;> simp, c.and (k.mono fun i k => ?_)⟩
  ext u v; simp [mul_apply, one_apply, k.eq_iff]

theorem poly_idx (J : Jets K P) : σ.Poly fun i => card (J.Idx i) := by
  classical
  refine (Scale.Poly.N.pow (card (Var P))).mono (.of_forall fun i => ?_)
  simpa using Fintype.card_le_of_injective (fun u v => Fin.mk _ (J.deg_lt i u v)) fun _ _ h => (J.deg i).injective (Finsupp.ext fun v => congr(($h v).1))

theorem eventually_le_exp (σ : Scale) (c : ℝ) : ∀ᶠ i in σ.𝒰, c ≤ exp (σ.N i) := by
  filter_upwards [const_le_size (σ := σ) c.toNNReal (inv_pos.2 Many.Length.log_ell_pos)] with i h
  simpa [size_eq_exp, mul_inv_cancel₀ Many.Length.log_ell_pos.ne'] using Real.toNNReal_le_iff_le_coe.1 h

variable [TopologicalSpace H] [MeasureSpace H] [OpensMeasurableSpace H] [Nonempty P] [Finite α] [Finite γ]

def Controls (F : ∀ i, ι i → P → Cl) (τ : σ → P → ℝ≥0) (B : α → γ → σ → (P → Cl) → P → Cl) (b : Tests α κ ι) (M : ℝ) : Prop :=
  ∀ a, ∀ᶠ 𝕜 : Coef in atTop, ∀ (x : ∀ i, ι i → Cl) (f : σ → P → Cl), (∀ i u, x i u ∈ 𝕜) → (∀ R, ∀ᶠ i in σ.𝒰, f i ∈ Sec 𝕜 (region P R) (τ i)) →
    (∀ j, IsNull fun i => B a j i (∑ u, x i u • F i u + f i)) → ∀ᶠ i in σ.𝒰, ∀ r, ‖(b a i *ᵥ x i) r‖ ≤ exp (-M * σ.N i)

theorem length_le_mul_realDim {L : Cuts K P H} {T : Set H} (m : MeasurableSet T) {F : ∀ i, ι i → P → Cl} {ρ τ : σ → P → ℝ≥0}
    (wρ : IsWeight fun i (_ : H) => ρ i) (wτ : IsWeight fun i (_ : H) => τ i) (k : ∀ R, ∀ᶠ i in σ.𝒰, ∀ u, F i u ∈ Sec 𝕜 (region P R) (ρ i))
    (t : Tendsto (fun i => (card (ι i) / σ.N i ^ card (Var P) : ℝ)) σ.𝒰 (𝓝 d)) {b : Tests α κ ι} (ov : Over 𝕜 b) (most : AtMost b C) (pos : 0 < M + C)
    {Y : α → K.Sub Unit} {p : α → Bop K} (off : ∀ a, (p a).On (L.sites ∪ L.chart.sites)ᶜ) (np : ∀ a, ‖p a‖ ≤ 1)
    (y : ∀ a, p a * p a = p a ∧ (p a).val.ker = Y a) {B : α → γ → σ → (P → Cl) → P → Cl} (oB : ∀ a j, IsOper (B a j)) (ord : Controls F τ B b (M + 1))
    {𝒯 𝒩 : L.Sub} (fin : Lam.dim (𝒯.map 𝒩.mkQ) ≠ ⊤) (near : ∀ φ, L.only T φ = φ → L.Le φ (fun i _ => ρ i) → ∃ s ∈ 𝒯, L.Le (L.only T s - φ) fun i _ => τ i)
    (zero : ∀ s ∈ 𝒯, s ∈ 𝒩 → ∀ a j, L.app (B a j) (L.only T (L.left (p a) s)) = 0) :
    L.unit * volume.real (T ∩ L.window) * d * length Y M b ≤ (M + C) * realModuleDim₂ (𝒯.map 𝒩.mkQ) := by
  classical
  obtain ⟨n, E, int, inv⟩ := exists_blocks L.toJets 𝕜 t
  have most' : AtMost (fun a i => b a i * E i) C := most.mono fun i h a r u =>
    (Adic.norm_dotProduct_le (exp_nonneg _) zero_le_one (h a r) fun v => (int i v u).2).trans_eq (mul_one _)
  have ov' : Over 𝕜 fun a i => b a i * E i := ⟨by simpa using (Scale.Poly.const (n + 1)).mul (poly_idx L.toJets),
    .of_forall fun _ => inferInstance, ⟨C, most'⟩, ov.mem.mono fun i h a r u => sum_mem fun v _ => mul_mem (h a r v) (int i v u).1⟩
  obtain ⟨q, -, tq⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds (σ.𝒰.map fun i => (card (ι i) / card (Fin (n + 1) × L.Idx i) : ℝ))
    (le_principal_iff.2 (inv.mono fun i h => ⟨by positivity, div_le_one_of_le₀ (mod_cast h.1) (by positivity)⟩))
  have len := Many.length_le (M := M) Y ov ov' tq le_rfl (inv.mono fun i h =>
    ⟨(E i)ᵀ, fun u v => ⟨(int i v u).1, by rw [zero_mul, Real.exp_zero]; exact (int i v u).2⟩, fun a x _ => by simp [Matrix.mul_assoc, h.2]⟩)
  have rank : L.unit * volume.real (T ∩ L.window) * d = (n + 1) * (L.cut T).rank * q :=
    tendsto_nhds_unique (t.const_mul _) ((((L.rank_cut m).const_mul _).mul tq).congr fun i => by simp only [Fintype.card_prod]; simp; field_simp)
  obtain ⟨c, oc, alike⟩ := Many.Length.exists_square ov'
  rw [Many.Length.cost_length_eq_log_mul_colength Y (Many.Length.isSpace ov') (fun a => (oc a).ordinary) alike, mul_zero, add_zero] at len
  have oc' (a) : Ordinary fun i => ellPow (-(M / log ℓ)) i • c a i := by have := (oc a).ordinary; fun_prop
  have pow (i : σ) : ‖ellPow (-(M / log ℓ)) i‖ ≤ ℓ * exp (M * σ.N i) := by
    have := (Many.Length.norm_small M i).2
    rwa [Many.Length.small, norm_inv, le_mul_inv_iff₀ (by simp [ellPow_ne_zero]), neg_mul, Real.exp_neg, inv_mul_le_iff₀' (exp_pos _)] at this
  have k' (l R) : ∀ᶠ i in σ.𝒰, ∀ u, ∑ v, E i v (l, u) • F i v ∈ Sec 𝕜 (region P R) (ρ i) :=
    (k R).mono fun i h u => sum_mem fun v _ => Submodule.smul_mem _ ⟨_, int i v (l, u)⟩ (h v)
  have fam (l) : IsFamily 𝕜 fun i u => ∑ v, E i v (l, u) • F i v := fun R => (wρ.le R L.nonempty.some).imp fun t h => by
    filter_upwards [k' l R, h] with i k h u using ⟨(k u).1, fun z r => ((k u).2 z r).trans (h z r)⟩
  choose s mem err using fun l => near _ (by rw [Cuts.only_only m m, Set.inter_self]) ((fam l).le (k' l) m)
  have op' (a) : L.Off (p a) := .of_on (off a) (by sites)
  have com (a Z) : Commute (L.cut Z) (p a) := (L.on_cut Z).commute (off a) (by sites)
  have key := cost_colength_le_of_kernel (Many.Length.isSpace ov') (ordOp_eq_one.1 L.chart_one) L.countable L.disjoint (L.on_cut T) (L.norm_cut T)
    (by rw [← L.cut_inter m m, Set.inter_self]) (fun a => by have := off a; rw [← (y a).2]; sites) y oc' (div_pos pos Many.Length.log_ell_pos)
    (A := LinearMap.ker (𝒩.mkQ ∘ₗ combine K s)) (fun a => by
      filter_upwards [alike, most'] with i e h u v
      have := (e a (Pi.single v 1) _).1 (by simpa using (h a · v)) u
      rw [mulVec_single_one, col_apply] at this
      grw [Matrix.smul_apply, norm_smul, pow, this, Many.Length.ell_rpow, ← exp_nat_mul, mul_assoc, ← exp_add]; exact le_of_eq (by ring_nf))
    (fun x mx nx a l => by
      refine norm_le_of_control fam (fun _ => (oc' a).submatrix _ _) (oB a) wτ
        (e := L.left (p a) (∑ l, op (x l) • (L.only T (s l) - L.only T (fam l).lift)))
        (fun l => by rw [(com ..).left_comm, ← mul_assoc (L.cut _), ← L.cut_inter .univ m, Set.univ_inter]) ?_ (fun j => ?_) ?_
      · obtain ⟨e, 𝕜, h⟩ := Cuts.Le.sum (F := .univ) fun l _ => (err l).smul_int (nx l)
        refine ⟨?_, 𝕜, by simpa using h.left (op' a) (fun Z _ => com a Z) (t := 0) (by simpa using np a)⟩
        ext1 z; rw [Cuts.only_apply, (op' a).left_apply, (com ..).left_comm, ← Cuts.only_apply, e]
      · rw [← zero (combine K s x) (𝒯.sum_mem (t := .univ) fun l _ => 𝒯.smul_mem (op (x l)) (mem l))
           (by simpa [-combine_apply] using mx) a j]; congr 1; ext1 z
        simp only [Jets.coe_add, Jets.coe_sum, Jets.coe_sub, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Jets.smul_apply, unop_op, (op' a).left_apply,
          Cuts.only_apply, combine_apply, IsFamily.lift_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr! 1
        rw [(op' a _).left_comm, (L.off_cut T _).left_comm, (com a T).left_comm]; noncomm_ring
      filter_upwards [ord a, eventually_ge_atTop 𝕜] with 𝕜' ord le x f mx bf null
      have := ord (fun i => E i *ᵥ fun u => x i u.1 u.2) f (fun i u => sum_mem fun v _ => mul_mem (le (int i u v).1) (mx ..)) bf fun j => by
        convert null j using 3 with i
        simp only [mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul, mul_comm (E ..)]
        rw [Finset.sum_comm, Fintype.sum_prod_type]
      filter_upwards [this, alike, eventually_le_exp σ ℓ] with i h e big
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun u => ?_
      rw [mulVec_mulVec, e] at h
      calc _ = ‖ellPow (-(M / log ℓ)) i * (c a i *ᵥ fun u => x i u.1 u.2) (l, u)‖ := by
            simp [-norm_mul, mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
        _ ≤ _ := by grw [norm_mul, h, pow, big, ← exp_add, ← exp_add, exp_le_one_iff]; linarith) op'
  have dim : n + 1 - realModuleDim₂ (LinearMap.ker (𝒩.mkQ ∘ₗ combine K s)) ≤ realModuleDim₂ (𝒯.map 𝒩.mkQ) := by
    have := realModuleDim_map_add_ker (A := ⊤) (by simp [dim_eq_rk_colSpan]) (𝒩.mkQ ∘ₗ combine K s)
    rw [top_inf_eq, Submodule.map_comp, Submodule.map_top, range_combine] at this
    grw [sub_le_iff_le_add, ← realModuleDim_mono₂ fin (Submodule.map_mono (Submodule.span_le.2 (Set.range_subset_iff.2 mem))), this]
    simp [realModuleDim₂, dim_eq_rk_colSpan, ENNReal.toReal_ofReal']
  rw [Fintype.card_fin, Nat.cast_succ, div_mul_eq_mul_div, le_div_iff₀ Many.Length.log_ell_pos] at key
  have := (L.cut T).rank_nonneg
  grw [rank, mul_assoc, len, ← dim, ← key]; exact le_of_eq (by ring)

end SteinbergRankThree.Coordinates.Lower
