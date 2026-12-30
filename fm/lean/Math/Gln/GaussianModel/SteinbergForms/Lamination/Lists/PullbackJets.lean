import Gln.GaussianModel.SteinbergForms.Lamination.Lists.StepFunctions
import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.Vertices

noncomputable section
namespace SteinbergForms.Lam.Lists
open SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam Maass Filter Topology Finset Function IsUltrametricDist
open MvPowerSeries (coeff)
open scoped NNReal

variable [SteinbergRankThree.Datum]

abbrev Pair (𝔪 : ℕ) := Fin 2 → Hs 𝔪
abbrev Mats (𝔪 : ℕ) := Fin 2 → GL (Fin (𝔪 + 1)) ℚ_[ℓ]

variable {σ : Scale} {𝔪 : ℕ} {ι : Type} [Fintype ι] {𝕜 : Coef} {f g : (ι → Pair 𝔪) → Cl} {n : ι → Fin 2 → ℕ} {B : ℝ≥0} {y z : ι → Pair 𝔪}
  {γ : ι → Mats 𝔪} {D : Finset (Var (ι → Pair 𝔪) →₀ ℕ)} {d : Var (ι → Pair 𝔪) →₀ ℕ}

def wt (n : ι → Fin 2 → ℕ) (z : ι → Pair 𝔪) : ℝ≥0 := ∏ b, ∏ e, canon (z b e) ^ n b e

def fac (n : ι → Fin 2 → ℕ) (γ : ι → Mats 𝔪) (z : ι → Pair 𝔪) : Cl := ∏ b, ∏ e, slash (n b e) (γ b e) 1 (z b e)

def pull (n : ι → Fin 2 → ℕ) (γ : ι → Mats 𝔪) (f : (ι → Pair 𝔪) → Cl) (z : ι → Pair 𝔪) : Cl := fac n γ z * f (γ • z)

theorem isFn_pair_smul (γ : Mats 𝔪) : IsFn 𝕜 fun z : Pair 𝔪 => γ • z := isFn_pi fun e => Hs.isFn_smul (isFn_apply e) (γ e)
theorem isFn_pi_smul (γ : ι → Mats 𝔪) : IsFn 𝕜 fun z : ι → Pair 𝔪 => γ • z := isFn_pi fun b => (isFn_pair_smul (γ b)).comp (isFn_apply b)

theorem isFn_fac (n) (γ : ι → Mats 𝔪) : IsFn 𝕜 (fac n γ) :=
  .prod fun b _ => .prod fun e _ => (isFn_slash (f := 1) isFn_one (n b e) (γ b e)).comp (f := fun z : ι → Pair 𝔪 => z b e) (by is_fn)

theorem isFn_pull (h : IsFn 𝕜 f) (n γ) : IsFn 𝕜 (pull n γ f) := (isFn_fac n γ).mul (h.comp (isFn_pi_smul γ))

@[simp] theorem pull_one : pull n 1 f = f := by ext; simp [pull, fac]
@[simp] theorem pull_zero : pull n γ 0 = 0 := by ext; simp [pull]

theorem pull_pull (k γ) : pull n k (pull n γ f) = pull n (γ * k) f := by
  ext z; simp only [pull, fac, mul_smul, ← mul_assoc, ← prod_mul_distrib, Pi.mul_apply, slash_mul]
  simp only [slash, Pi.one_apply, mul_one, Pi.smul_apply']

theorem pull_sub (γ g) : pull n γ (f - g) = pull n γ f - pull n γ g := funext fun _ => mul_sub ..

theorem wt_pos (n) (z : ι → Pair 𝔪) : 0 < wt n z := prod_pos fun _ _ => prod_pos fun _ _ => pow_pos (canon_pos _) _

theorem nnnorm_fac (n γ) (z : ι → Pair 𝔪) : ‖fac n γ z‖₊ * wt n (γ • z) = wt n z := by
  simp only [fac, wt, nnnorm_prod, ← prod_mul_distrib, nnnorm_slash]
  exact prod_congr rfl fun b _ => prod_congr rfl fun e _ => by simp [mul_right_comm _ (canon (z b e) ^ _)]

theorem wt_eq_one (h : z ∈ region _ 0) : wt n z = 1 := by simp [wt, canon_of_mem_region (mem_region_pi.1 (mem_region_pi.1 h _) _)]

def widthExponents (w : ι → Width) (i : σ) (b : ι) (e : Fin 2) : ℕ := expo (w b e) i

theorem isMult_fac (w : ι → Width) (γ : ι → Mats 𝔪) : IsMult fun i : σ => fac (widthExponents w i) γ := .prod fun b _ => .prod fun e _ => by
  simpa [slash, widthExponents] using (((isFn_slash (𝕜 := ⊥) (f := 1) isFn_one 1 (γ b e)).comp (isFn_apply e)).comp
    (isFn_apply (A := fun _ => Pair 𝔪) b)).isMult_pow (.expo (σ := σ) (w b e))

theorem isOper_pull (w : ι → Width) (γ : ι → Mats 𝔪) : IsOper fun i : σ => pull (widthExponents w i) γ := (isFn_pi_smul (𝕜 := ⊥) γ).isOper.mul_left (isMult_fac w γ)

theorem coeff_pull_le (h : IsFn 𝕜 f) (l : ∀ c : Var (ι → Pair 𝔪) →₀ ℕ, (∀ b, orders (c.split b) ≤ orders (d.split b)) → ‖coeff c (Half.taylor (γ • y) f)‖₊ *
    ∏ b, ∏ e, ‖entry (slash (n b e) (γ b e) 1) (γ b e • ·) (y b e) ((d.split b).split e) ((c.split b).split e)‖₊ ≤ B) :
    ‖coeff d (Half.taylor y (pull n γ f))‖₊ ≤ B := by
  unfold pull; rw [coeff_subst h (isFn_fac n γ) (isFn_pi_smul γ)]
  refine nnnorm_sum_le_of_forall_le fun ⟨c, _⟩ _ => ?_
  have u (b e) := isFn_slash (𝕜 := ⊥) (f := 1) isFn_one (n b e) (γ b e)
  have v (b e) := Hs.isFn_smul (𝕜 := ⊥) isFn_id (γ b e)
  have : entry (fac n γ) (γ • ·) y d c = _ := (entry_pi (fun b => .prod (s := univ) fun e _ => (u b e).comp (isFn_apply e)) (fun b => isFn_pair_smul (γ b)) y d c).trans
    (prod_congr rfl fun b _ => entry_pi (u b) (v b) (y b) _ _)
  simp only [this, nnnorm_mul, nnnorm_prod]
  by_cases! k : ∀ b e, orders (c.split b) e ≤ orders (d.split b) e
  · exact l c k
  obtain ⟨b, e, k⟩ := k
  rw [prod_eq_zero (mem_univ b) (prod_eq_zero (mem_univ e) (by rw [entry_eq_zero (u b e) (v b e) k, nnnorm_zero]))]; simp

theorem entry_le {y : Hs 𝔪} {k : GL (Fin (𝔪 + 1)) ℚ_[ℓ]} {R} (m : y ∈ region _ R) (v : k • y ∈ region _ 0) (n d c) :
    ‖entry (slash n k 1) (k • ·) y d c‖₊ ≤ ℓ ^ (R * d.degree) * canon y ^ n := by
  obtain ⟨𝕜, has⟩ := (Coef.eventually_has (k • y)).exists
  have p : (0 : ℝ≥0) < ℓ ^ R := pow_pos ell_pos R
  have := nhdsLT_neBot_of_exists_lt ⟨0, inv_pos.2 p⟩
  rw [pow_mul, ← mul_inv_le_iff₀' (pow_pos p _), ← inv_pow]
  refine le_of_tendsto (x := 𝓝[<] (ℓ ^ R : ℝ≥0)⁻¹) (((tendsto_id.mono_left nhdsWithin_le_nhds).pow _).const_mul _) (eventually_nhdsWithin_of_forall fun r u => ?_)
  replace u := mul_height_lt (r := r) m (by rwa [← lt_div_iff₀ p, one_div])
  refine (((isFn_slash (f := 1) isFn_one n k).mul ((isFn_monomialAt has c).comp (Hs.isFn_smul isFn_id k))).cauchy u).1 (fun z i => ?_) d
  have s : spread z y = 1 := spread_eq_one.2 fun a => by
    obtain rfl | n := eq_or_ne a 0
    · simp
    obtain ⟨c, n, e⟩ := exists_norm_smul n
    simpa [nnnorm_smul, n] using nnnorm_wall_eq u i ⟨_, e, rfl⟩
  have w := (spread_eq_one_of_mem v).1 ((spread_smul k z y).trans s)
  rw [nnnorm_mul]
  exact mul_le_of_le_of_le_one (by simp [nnnorm_slash, canon_of_mem_region w, canon_congr s]) (by simpa using Dim.monomial_le v w c)

def IsLower (D : Finset (Var (ι → Pair 𝔪) →₀ ℕ)) : Prop := ∀ d ∈ D, ∀ c : Var (ι → Pair 𝔪) →₀ ℕ, (∀ b, orders (c.split b) ≤ orders (d.split b)) → c ∈ D

theorem IsLower.subst (l : IsLower D) (h : IsFn 𝕜 f) (k : IsFn 𝕜 g) (e : ∀ d ∈ D, coeff d (Half.taylor (γ • y) f) = 0) :
    ∀ d ∈ D, coeff d (Half.taylor y fun z => g z * f (γ • z)) = 0 := fun d m => by
  classical
  rw [k.taylor_fun_mul (h.comp (isFn_pi_smul γ)), MvPowerSeries.coeff_mul, show (fun z => f (γ • z)) = pull 0 γ f by ext; simp [pull, fac]]
  refine sum_eq_zero fun c i => mul_eq_zero_of_right _ (nnnorm_eq_zero.1 (le_zero_iff.1 (coeff_pull_le h fun a u => ?_)))
  rw [e a (l d m a fun b => (u b).trans fun e => Finsupp.degree_mono fun j => by simp [Finsupp.split_apply, ← mem_antidiagonal.1 i])]; simp

theorem IsLower.expand_pull (l : IsLower D) (h : IsFn 𝕜 f) : expand D y (pull n γ (expand D (γ • y) f)) = expand D y (pull n γ f) := by
  obtain ⟨𝕜', u, p⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_has (γ • y))).exists
  replace h := h.mono u
  have k : IsFn 𝕜' (expand D (γ • y) f) := (isLinear_expand (isFn_point p) D).isFn h
  refine expand_eq_iff.2 fun d m => ?_
  rw [← sub_eq_zero, ← map_sub, ← (isFn_pull k n γ).taylor_sub (isFn_pull h n γ), ← pull_sub]
  exact l.subst (f := _ - f) (k.sub h) (isFn_fac n γ) (fun d m => by rw [k.taylor_sub h, map_sub, coeff_expand m, sub_self]) d m

theorem staircaseJets_lower {T} {i : σ} {c d} (m : d ∈ staircaseJets 𝔪 T i) (l : orders c ≤ orders d) : c ∈ staircaseJets 𝔪 T i :=
  let ⟨t, m, k⟩ := mem_staircaseJets.1 m; mem_staircaseJets.2 ⟨t, m, fun e => (l e).trans_lt (k e)⟩

end SteinbergForms.Lam.Lists
