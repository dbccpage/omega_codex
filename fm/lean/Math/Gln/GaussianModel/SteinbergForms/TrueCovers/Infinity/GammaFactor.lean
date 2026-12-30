import Gln.GaussianModel.SteinbergForms.TrueCovers.Infinity.CayleyStep
import Gln.GaussianModel.SteinbergForms.TrueCovers.Infinity.CoverWeight
import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Main

noncomputable section
namespace SteinbergForms.Actual.Infinity
open NumberField GaussianFoundations.Ideles Analysis.Standard Cayley Filter Topology ComplexConjugate
open MeasureTheory hiding integral
open Automorphic.Tate (psi)
open GaussianFoundations.HeckeCharacters₂ (pull)
open SteinbergRankThree.Statement (charAt)
open Statement (HasExponents)
open FiniteCoverTheory.Forms (Steps stepPoly)
open scoped Classical

variable [Datum] {f : Frame} {N : ℕ} {a : F} {K : Set Inf} {φ : AlgebraAdelesˣ → ℂ} {α : Place F → Fin n → ℂ} {c : ∀ σ, Factor σ} {e : (F →+* ℂ) → Fin n → ℂ} {x : AlgebraAdelesˣ}

variable (f N a) in
structure IsRamified : Prop where
  ne : N ≠ 0
  unit : ∀ v ∉ f.S, ‖algebraMap F (v.adicCompletion F) a‖ ≤ 1
  zero : test f N a 1 0 = 0
  dual (γ) : transform (test f N a γ) 0 = 0
  near : ∀ g ∈ core f, g.1 - 1 ∈ lattice f N → size g = height g
  far : ∃ r ≠ 0, ∀ γ, ∀ g ∈ core f, transform (test f N a γ) g ≠ 0 → size g = r * height g

theorem exists_isRamified : ∃ C : ℕ, C ≠ 0 ∧ ∀ {f : Frame}, f.IsLarge → ∀ Q : ℕ, 1 < Q → (∀ v ∈ f.S, ‖(Q : v.adicCompletion F)‖ < 1) →
    (∀ v ∉ f.S, (pnorm v).Coprime (C * Q)) → ∃ N a, Q ∣ N ∧ IsRamified f N a ∧ ∀ χ, IsDeep (C * Q) χ →
      ∀ g ∈ core f, g.1 - 1 ∈ lattice f N → (pull χ (det g) : ℂ) = psi (trd (g.1 - 1) * withArch 0 (algebraMap F _ a)) := by
  obtain ⟨c, zc, taylor⟩ := exists_taylor
  obtain ⟨d, zd, dual⟩ := Analysis.Standard.exists_dual
  refine ⟨2 * d * c * c, by positivity, fun {f} big Q one small cop => ?_⟩
  generalize eP : 2 * d * c * c * Q = P at cop
  have zP : P ≠ 0 := eP ▸ by positivity
  have QP : Q ∣ P := Dvd.intro_left _ eP
  have units {z : Idele F} (a : ∀ v ∉ f.S, ‖ev v z.1‖ = 1) (b : z.1 - 1 ∈ multiples F Q) (v) : ‖ev v z.1‖ = 1 :=
    (em (v ∈ f.S)).elim (fun s => norm_eq_one (by simpa only [map_sub, map_one] using (b v).trans_lt (small v s))) (a v)
  obtain ⟨a, ea⟩ : IsUnit (2 / P ^ 2 : F) := by simpa
  have unit (v) (s : v ∉ f.S) : ‖algebraMap F (v.adicCompletion F) a‖ = 1 := by
    rw [ea, map_div₀, map_pow, map_natCast, map_ofNat, norm_div, norm_pow, norm_nat_eq_one.2 (cop v s), one_pow, div_one]
    exact_mod_cast norm_nat_eq_one.2 ((cop v s).coprime_dvd_right (n := 2) ⟨d * c * c * Q, by rw [← eP]; ring⟩)
  have near {y : AlgebraAdeles} (l : y - 1 ∈ lattice f (c * P)) := taylor P zP y fun i v => (em (v ∈ f.S)).elim (l.2 v · i) fun s =>
    ((big.whole v s _).1 (mem_order.1 l.1 v s) i).trans (norm_nat_eq_one.2 (((cop v s).coprime_dvd_right ⟨2 * d * c * Q, by rw [← eP]; ring⟩).mul_right (cop v s))).ge
  have far {γ ξ} (z : transform (test f (c * P) a γ) ξ ≠ 0) : reducedNorm₂ ((diag a⁻¹).1 • ξ) - 1 ∈ multiples F Q := by
    rw [transform_test] at z
    refine (taylor Q one.ne_bot _ fun i v => le_trans ?_ (mul_le_of_le_one_right (norm_nonneg _) (dual (c * P) _ (fun y l => base_add
      ⟨mem_order.2 fun v s => (big.whole v s y).2 fun i => integral_of_multiple (l i) v, fun v _ i => l i v⟩) _ (left_ne_zero_of_mul z) i v))).1
    rw [← norm_mul]; refine (congrArg norm ?_).le
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_mul, diag_val, ev_withArch, ev_algebraMap, Units.val_inv_eq_inv_val, ea, inv_div,
      map_div₀, map_pow, map_natCast, map_ofNat, ← eP]
    have : (Q : v.adicCompletion F) ≠ 0 := Nat.cast_ne_zero.2 one.ne_bot
    push_cast; field_simp
  have zero : reducedNorm₂ (0 : AlgebraAdeles) - 1 ∉ multiples F Q := fun k => by
    have := Fact.mk one
    simpa using norm_congr (Ideal.mem_span_singleton.2 (exists_nat_mul (F := F) (a := 0 - 1) one.ne_bot (by simpa using k)))
  have all {g} (o : g ∈ core f) (l) := units (z := det g) (fun _ => norm_core o) (multiples_le QP (near (y := g.1) l).1)
  refine ⟨c * P, a, QP.mul_left c, ⟨mul_ne_zero zc zP, fun v s => (unit v s).le, not_not.1 fun z => zero (multiples_le QP (near (mem_of_test z)).1),
    fun _ => not_not.1 fun z => zero (by simpa only [smul_zero] using far z), fun g o l => size_eq_height (all o l), _,
    (((diag a⁻¹ ^ n).isUnit.map arch).map mixedEmbedding.norm).ne_zero, fun γ g o z => ?_⟩, fun χ deep g o l => ea ▸ deep _ _ (all o l) (near l).1 (near l).2⟩
  have := inorm_eq (diag a⁻¹ ^ n * det g)
  rw [finprod_eq_one_of_forall_eq_one (units (fun v s => ?_) (by simpa only [reducedNorm_smul₂, Units.val_mul, Units.val_pow_eq_pow_val, val_unitNrd] using far z))] at this
  · rwa [map_mul, map_pow, inorm_diag, one_pow, one_mul, mul_one, Units.val_mul, map_mul, map_mul] at this
  rw [Units.val_mul, map_mul, norm_mul, val_unitNrd, norm_core o s, Units.val_pow_eq_pow_val, map_pow, norm_pow, diag_val, ev_algebraMap,
    Units.val_inv_eq_inv_val, map_inv₀, norm_inv, unit v s]; simp

def exponents (e : (F →+* ℂ) → Fin n → ℂ) : Multiset ℂ := ∑ σ, ∑ i, {-e σ i}

theorem IsRamified.exists_steps (r : IsRamified f N a) (big : f.IsLarge) (h : IsForm f α φ) (exps : ∀ σ, HasExponents (c σ).emb φ (e σ)) (k : ∀ σ, (c σ).Fits K)
    {γ : Inf → ℝ} (narrow : IsNarrow K (γ ·)) (z : φ x ≠ 0) (ne : ∫ g in core f, term (test f N a γ) (fun g => φ (x * g)) (n + 2) g ≠ 0) :
    ∃ L, Steps L (stepPoly (exponents e)) ∧ ∀ s : ℂ, 1 < s.re → L s = euler f.S α s := by
  have C := h.direct (narrow.isBruhat (f := f) (a := a) r.ne) x
  have step {γ} (narrow : IsNarrow K γ) := exists_step (a := a) k r.ne narrow C.2 C.3 (fun σ => Factor.translate (exps σ) x) r.near
  obtain ⟨δ, d, ⟨κ, zκ, p⟩, q⟩ := step narrow
  obtain ⟨δ, d, ⟨κ', zκ', p'⟩, q'⟩ := step d
  simp only [p, bump_real] at p' q
  have b : IsBalanced (test f N a γ) := ⟨bump_real γ ▸ narrow.isBruhat r.ne, bump_real γ ▸ mul_eq_zero_of_left r.zero _, r.dual γ⟩
  have b' : IsBalanced (bump f N a δ) := ⟨d.isBruhat r.ne, mul_eq_zero_of_left r.zero _, by simp only [p', r.dual, mul_zero]⟩
  have u : IsUsual f (test f N a γ) := isUsual_test r.unit
  have w := u.transform big.different
  have w' : IsUsual f (transform (bump f N a δ)) := (isUsual_bump r.unit).transform big.different
  obtain ⟨L, diff, eq⟩ := h.entire z
  have val {s : ℂ} (l : n + 1 < s.re) := eq s ((le_add_of_nonneg_left n.cast_nonneg).trans_lt l)
  have direct {s : ℂ} (l : n + 1 < s.re) := (zeta_eq h.1 b x l).trans (val l ▸ h.euler_direct l x b.1 u)
  have l : n + 1 < (n + 2 : ℂ).re := by simp
  have zL := (val l).trans_ne (Complex.exp_ne_zero _)
  obtain ⟨t, zt, far⟩ := r.far
  refine ⟨L, steps_of_zeta (σ := n + 1) (κ := κ * κ' / t ^ 2) (fun s => ∫ g in core f, term (test f N a γ) (fun g => φ (x * g)) s g)
    (fun s => covolume * ∫ g in core f, term (transform (test f N a γ)) (fun g => φ (x * g⁻¹)) s g) ⟨diff, _, zL⟩
    ⟨differentiable_zeta h.1 b x, _, (direct l).trans_ne (mul_ne_zero zL ne)⟩ (differentiable_zeta h.1 b' x) (by simp [zκ, zκ', zt])
    (fun s l => ⟨direct l, ?_⟩) fun s l => ?_, eq⟩
  · have l' : n + 1 < (s + 2).re := l.trans (by simp)
    rw [zeta_eq h.1 b' x l', h.euler_direct l' x b'.1 (isUsual_bump r.unit), val l', show s + 2 = s + 1 + 1 by ring, q' _ (l.trans (by simp)), q s l, ← mul_assoc (Finset.prod ..)]
    congr 2
    simp only [exponents, FiniteCoverTheory.Forms.stepPoly_sum, Polynomial.eval_prod, ← Finset.prod_mul_distrib]
    congr! 2; simp [stepPoly]; ring
  rw [val (s := conj s) l, ← euler_inv h.norm, Complex.conj_conj, zeta_one_sub h.1 b x l, zeta_one_sub h.1 b' x l, h.euler_dual l x b.1 w, h.euler_dual l x b'.1 w']
  refine ⟨mul_left_comm .., ?_⟩
  rw [mul_left_comm, mul_left_comm (_ / _), ← integral_const_mul (_ / _)]
  refine congrArg _ (congrArg _ (setIntegral_congr_fun (isOpen_core f).measurableSet fun g o => ?_))
  simp only [term, p']
  by_cases z : transform (test f N a γ) g = 0; simp [z]
  rw [add_right_comm, Complex.cpow_add _ 2 (mod_cast (size_pos g).ne'), Complex.cpow_two, far γ g o z]
  have : (t : ℂ) ≠ 0 := mod_cast zt
  push_cast; field_simp

variable (c) in
theorem exists_bump : ∃ (K : _) (γ : Inf → ℝ), (∀ σ, (c σ).Fits K) ∧ (∀ u, 0 ≤ γ u) ∧ γ 0 = 1 ∧ ∀ t, IsNarrow K fun u => (gauss t u * γ u : ℝ) := by
  obtain ⟨K, m, fits⟩ := (eventually_all.2 fun σ => (c σ).eventually_fits).exists_mem_of_smallSets
  obtain ⟨γ, supp, cpt, smooth, range, o⟩ := exists_contDiff_tsupport_subset (n := ⊤) m
  exact ⟨K, γ, fits, fun u => (range ⟨u, rfl⟩).1, o, fun _ =>
    ⟨Complex.ofRealCLM.contDiff.comp (contDiff_gauss.mul smooth), cpt.mono fun _ => by simp, (closure_mono fun _ => by simp).trans supp⟩⟩

theorem twist_char {σ e χ} {c : Factor σ} (h : HasExponents c.emb φ e) (triv : ∀ z : Idele F, (∀ v, ev v z.1 = 1) → (pull χ z : ℂ) = 1) :
    HasExponents c.emb (fun g => φ g * pull χ (det g)) e := by
  simpa only [add_zero] using c.twist h shifts_one (χ := fun g => pull χ (det g)) fun g y => by
    rw [map_mul det, map_mul, Circle.coe_mul, triv (det (c.unit y)) fun v => by rw [val_unitNrd, c.map_reducedNorm_unit_eq_one _ (eval_place_singleAdele_eq_zero ..)]]

theorem hasGamma (h : IsForm f α φ) (ne : φ x ≠ 0) (exps : ∀ σ, HasExponents (c σ).emb φ (e σ)) : HasGamma α (exponents e) := by
  obtain ⟨C, zC, ram⟩ := exists_isRamified
  have good := f.S.eventually_cofinite_notMem.and <| (eventually_whole f).and <| (eventually_unit (Automorphic.Tate.different F)).and (eventually_norm_nat F zC)
  obtain ⟨N, z, bad⟩ := exists_nat_small (eventually_cofinite.1 good).toFinset fun _ => one_pos
  let T := (eventually_cofinite.1 (eventually_norm_nat F (mul_ne_zero two_ne_zero z))).toFinset
  have mem {v} : v ∉ T ↔ (pnorm v).Coprime (2 * N) := (Set.Finite.mem_toFinset _).not_left.trans norm_nat_eq_one
  choose out whole different cop using fun v (s : v ∉ T) =>
    not_not.1 fun k => (bad v ((eventually_cofinite.1 good).mem_toFinset.2 k)).ne (norm_nat_eq_one.2 (mem.1 s).coprime_mul_left_right)
  have sub : f.S ⊆ T := fun v => not_imp_not.1 (out v)
  have big : (f.enlarge sub).IsLarge := ⟨fun v s => whole v s _, different⟩
  obtain ⟨δ, pos, narrow⟩ := (h.enlarge sub).exists_ne ne (n + 2)
  have small {r : ℝ} (p : 0 < r) : ∀ᶠ k in atTop, ∀ v ∈ T, ‖(((2 * N) ^ k : ℕ) : v.adicCompletion F)‖ < r := T.eventually_all.2 fun v s => by
    simp only [Nat.cast_pow, norm_pow]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ((norm_nat_le ..).lt_of_ne ((Set.Finite.mem_toFinset _).1 s))).eventually_lt_const p
  obtain ⟨k, one, p, q⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (r := 2 * N) (by omega)).eventually_gt_atTop 1).and ((small one_pos).and (small pos))).exists
  replace cop (v s) := (norm_nat_eq_one.1 (cop v s)).mul_right ((mem.1 s).pow_right k)
  generalize (2 * N) ^ k = Q at one p q cop
  obtain ⟨N, a, dvd, r, char⟩ := ram big Q one p cop
  obtain ⟨η, χ, u, deep⟩ := exists_deep F (mul_ne_zero zC one.ne_bot)
  have triv (z : Idele F) (e : ∀ v, ev v z.1 = 1) : (pull χ z : ℂ) = 1 := by
    simpa using deep z 0 (by simp [e]) (fun v => by simp only [map_sub, e, map_one, sub_self, norm_zero, norm_nonneg]) fun v => by simp [e, sq_nonneg]
  have k := (h.enlarge sub).twist fun v s => u.ne_zero (cop v s)
  obtain ⟨K, γ, fits, pos, o, isNarrow⟩ := exists_bump c
  have b : IsBruhat (test (f.enlarge sub) N a γ) := by
    rw [← bump_real]; exact IsNarrow.isBruhat (K := K) (by simpa [gauss] using isNarrow 0) r.ne
  have conv := k.direct b x
  obtain ⟨t, -, nz⟩ := narrow N a γ _ (pull χ (det x)) (fun v s => (norm_nat_le_of_dvd v dvd).trans (q v s).le) pos o (Circle.coe_ne_zero _) conv
    (conv.integrable (by simp)).integrableOn fun g o l => by rw [map_mul det, map_mul, Circle.coe_mul, char χ deep g o l]; ring
  obtain ⟨L, steps, eq⟩ := r.exists_steps (x := x) big k (fun σ => twist_char (exps σ) triv) fits (isNarrow t) (mul_ne_zero ne (Circle.coe_ne_zero _)) nz
  exact ⟨T, χ, L, fun z => (triv (archIdele _) (by simp)).trans (by simp), steps, fun s l => by rw [eq s l]; exact (hasProd_euler k.norm l :)⟩

end SteinbergForms.Actual.Infinity
