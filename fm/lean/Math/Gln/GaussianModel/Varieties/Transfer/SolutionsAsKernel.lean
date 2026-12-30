import Gln.GaussianModel.Varieties.Transfer.LinesDetermineVariety
import Gln.GaussianModel.Varieties.Germ.Basic
import Gln.GaussianModel.Varieties.MarkedSpace.Divisor
noncomputable section
namespace GaussianVarieties.Transfer
open MvPolynomial Module Filter Topology GaussianCohomology
open Fintype (card linearCombination linearCombination_apply)
open scoped TensorProduct Matrix
variable {S : Blocks} {X : Factor} {A R I J α Ω : Type} [CommRing A] [Ring R] [Norm R] [Neumann R] [Algebra Qbar R] [Fintype J] [Fintype α] [Fintype Ω]
  {g : S.ι → ℤ} {u : S.ι → ℕ} {m : J → S.Mark} {a : S.ι → ℝ} {l : Ultrafilter I}

theorem forms_eq : S.forms A g = restrictSupport A (monomials S g) := (weightedHomogeneousSubmodule_eq_finsupp_supported ..).trans <|
  congrArg (restrictSupport A) <| Set.ext fun μ => funext_iff.trans <| forall_congr' fun k => by
    rw [Finsupp.weight_eq_sum, Finset.sum_apply, Fintype.sum_sigma, Fintype.sum_eq_single k (by simp +contextual)]
    simp [degrees, Finsupp.degree_eq_sum, Finsupp.split_apply]

theorem mark_eq {m m' : X.Mark} (σ : Qbar →+* Qbar) (l : m.length = m'.length) (h : ∀ t, (m'.get (t.cast l)).1 = MvPolynomial.map σ '' (m.get t).1) (u : ℕ) :
    m'.ideal u = (exps m fun t => ⌈(m'.get (t.cast l)).2 * u⌉₊).map (MvPolynomial.map σ) := by
  refine Eq.trans ?_ (@map_sat _ _ _ _ _ σ.toAlgebra _ _).symm
  rw [RingHom.algebraMap_toAlgebra, Ideal.map_sup, map_ideal, ← Ideal.mapHom_apply, map_prod]
  refine (Ideal.ext fun _ => Factor.Mark.mem_ideal.trans mem_sat.symm).trans (congrArg (sat <| · ⊔ _) ?_)
  rw [Factor.Mark.product, ← Fin.prod_univ_fun_getElem, ← Fin.prod_congr' _ l]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [map_pow, Ideal.mapHom_apply, gen, Ideal.map_span, ← List.get_eq_getElem, h]
  congr 2; ext; constructor
  · rintro ⟨⟨f, m, rfl⟩, n, h⟩; exact ⟨f, ⟨m, n, h.of_map σ.injective⟩, rfl⟩
  · rintro ⟨f, ⟨m, n, h⟩, rfl⟩; exact ⟨⟨f, m, rfl⟩, n, h.map _⟩

theorem exists_gen {σ : Type} [Finite σ] (s : Set (MvPolynomial σ Qbar)) : ∃ P : Finset _, (∀ f ∈ P, f ∈ forms σ Qbar) ∧ Ideal.span (P : Set _) = gen s :=
  ((Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (gen s))).imp fun _ h => ⟨fun _ m => (h.1 m).2, h.2.symm⟩

theorem over_bar (m : X.Mark) : Over Qbar m := fun t => (exists_gen (m.get t).1).imp fun _ h => ⟨h.1, by simpa [Ideal.map_span, MvPolynomial.map_id] using h.2⟩

theorem Presents.sol {q : J → Matrix Ω Ω Qbar} (h : Presents (.id _) (monomials S g) (fun j => (m j).ideal u) q) (f : J → α → R) :
    mrank (.of fun (p : α × Ω) (c : J × Ω) => q c.1 p.2 c.2 • f c.1 p.1) = card α * finrank Qbar (S.sections g) - rdim R (Problem.sol (.range fun j => (m j, f j)) u g) := by
  classical
  obtain ⟨s, ms, sp, h⟩ := h
  let N (j) := ((((m j).ideal u).map S.reduce).restrictScalars Qbar).baseChange R
  let Θ : (α → R ⊗[Qbar] S.Ring) →ₗ[R] ∀ j, _ ⧸ N j := .pi fun j => (N j).mkQ ∘ₗ ∑ a, LinearMap.mulRight R (f j a ⊗ₜ 1) ∘ₗ .proj a
  let L : (α × Ω → R) →ₗ[R] α → R ⊗[Qbar] S.Ring := .pi fun a => ∑ ω, .smulRight (.proj (a, ω) : _ →ₗ[R] R) (1 ⊗ₜ S.reduce (s ω))
  have hL (x) : L x = fun a => ∑ ω, x (a, ω) ⊗ₜ S.reduce (s ω) := by ext; simp [L, TensorProduct.smul_tmul']
  have hΘ (x) : x ∈ Θ.ker ↔ ∀ j, ∑ a, x a * f j a ⊗ₜ 1 ∈ N j := by simp [Θ, funext_iff, -map_sum]
  let V := Problem.sol (∅ : Problem S R α) u g
  have hV (x) : x ∈ V ↔ ∀ a, x a ∈ (S.sections g).baseChange R := by simp [V, Problem.mem_sol]
  have a : Problem.sol (.range fun j => (m j, f j)) u g = V ⊓ Θ.ker := by ext; rw [Submodule.mem_inf, hΘ, hV, Problem.mem_sol, Set.forall_mem_range]
  have b : V.map Θ = (Θ ∘ₗ L).range := by
    rw [LinearMap.range_comp]
    refine le_antisymm ((LinearMap.map_le_map_iff _).2 fun x k => ?_) (Submodule.map_mono ?_)
    · rw [← Finset.univ_sum_single x]
      refine sum_mem fun a _ => (show (S.sections g).baseChange R ≤ (L.range ⊔ Θ.ker).comap (.single R _ a) from ?_) ((hV x).1 k a)
      rw [Submodule.baseChange_eq_span, Submodule.span_le]
      rintro _ ⟨_, ⟨F, k, rfl⟩, rfl⟩
      obtain ⟨c, hc⟩ := exists_coords sp (forms_eq.le k)
      simp only [MvPolynomial.map_id] at hc
      refine Submodule.mem_sup.2 ⟨Pi.single a (1 ⊗ₜ S.reduce (linearCombination Qbar s c)), ⟨fun p => if p.1 = a then c p.2 • 1 else 0, ?_⟩,
        Pi.single a (1 ⊗ₜ S.reduce (F - linearCombination Qbar s c)), (hΘ _).2 fun j => ?_, by simp [← Pi.single_add, ← TensorProduct.tmul_add]⟩
      · ext b; by_cases e : b = a <;> simp [hL, e, linearCombination_apply, TensorProduct.tmul_sum, TensorProduct.smul_tmul']
      · simpa [Pi.single_apply, -map_sub] using Submodule.tmul_mem_baseChange_of_mem (p := Submodule.restrictScalars Qbar _) (f j a) (Ideal.mem_map_of_mem S.reduce (hc j))
    · rintro _ ⟨x, rfl⟩
      rw [hV, hL]; exact fun a => sum_mem fun ω _ => Submodule.tmul_mem_baseChange_of_mem _ ⟨_, forms_eq.ge (ms ω), rfl⟩
  set M := Matrix.of fun (p : α × Ω) (c : J × Ω) => q c.1 p.2 c.2 • f c.1 p.1
  have c : (Θ ∘ₗ L).ker = M.vecMulLinear.ker := Submodule.ext fun x => (hΘ _).trans <| Iff.trans (forall_congr' fun j => by
    have cut (φ : R →ₗ[Qbar] Qbar) := ((h j).2 fun ω => φ (∑ a, x (a, ω) * f j a)).trans Blocks.Mark.reduce_mem.symm
    refine Marked.mem_baseChange.trans (Iff.trans (forall_congr' fun φ => Iff.trans ?_ ((cut φ).symm.trans funext_iff)) (forall_comm.trans (forall_congr' fun ω =>
      Iff.trans ?_ (forall_dual_apply_eq_zero_iff Qbar _))))
    · simp [hL, Finset.sum_mul, linearCombination_apply, MvPolynomial.map_id, Finset.sum_smul]; rw [Finset.sum_comm]
    · simp [M, Matrix.vecMul, dotProduct, Fintype.sum_prod_type_right, Finset.mul_sum, mul_comm]) (funext_iff.trans Prod.forall).symm
  have := realModuleDim_inf_ker_add_map Θ V
  rw [← a, b, Problem.rdim_sol_empty_eq_card_mul] at this
  linarith [c ▸ realDim_ker_add_lrank (Θ ∘ₗ L), show _ + mrank M = _ from realDim_ker_add_lrank M.vecMulLinear, show _ + linearMapRealRank (Θ ∘ₗ L) = _ from this]

theorem exists_presents_small (m : J → S.Mark) (u) (l : finrank Qbar (S.sections g) ≤ card Ω) :
    ∃ q : J → Matrix Ω Ω Qbar, Presents (.id _) (monomials S g) (fun j => (m j).ideal u) q := by
  classical
  obtain ⟨i, inj⟩ := finrank_le_iff_exists_linearMap.1 (l.trans_eq (finrank_fintype_fun_eq_card Qbar).symm)
  obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  choose s ms e using fun ω => (p fun ω' => if ω = ω' then 1 else 0).2
  refine exists_presents (B := Qbar) (K := Qbar) s (fun ω => forms_eq.le (ms ω)) fun μ k => ?_
  let x : S.sections g := ⟨_, monomial μ 1, forms_eq.ge (by simpa), rfl⟩
  refine ⟨i x, fun j => Blocks.Mark.reduce_mem.1 ?_⟩
  have := congr(($hp x).1)
  rw [LinearMap.comp_apply, p.pi_apply_eq_sum_univ] at this
  simp [← e, x] at this
  simp [MvPolynomial.map_id, linearCombination_apply, this, x]

theorem rank_kron {V : Type} [Fintype V] [DecidableEq V] {n : V → ℕ} (A : ∀ k, Matrix (Fin (n k)) (Fin (n k)) Qbar) : (kron A).rank = ∏ k, (A k).rank := by
  choose P Q P' Q' a b using fun k => exists_normal (A k)
  refine (congr((kron $(funext a)).rank).trans_le ?_).antisymm (le_trans (by simp [kron_one]) (congr((kron $(funext b)).rank).trans_le ?_)) <;> simp only [← kron_mul]
  · grw [Matrix.rank_mul_le_left, Matrix.rank_le_card_width]; simp
  · grw [Matrix.rank_mul_le_left, Matrix.rank_mul_le_right]

variable (S a) in
theorem exists_sections (pos : ∀ k, S.moving k → 0 < a k) : ∃ v, ∀ {I J : Type} {m : J → S.Mark} {l : Ultrafilter I} (C : Course m a l),
    Tendsto (fun i => finrank Qbar (S.sections (C.g · i)) / S.vol (C.u · i)) l (𝓝 v) := by
  choose n q h using fun k g => exists_presents_self Qbar (fun _ : Unit => ideal Qbar (S.factor k).eqs) (finite_degrees g)
  have eq (g) : finrank Qbar (S.sections g) = ∏ k, ((q k (g k) ()).map (algebraMap Qbar Qbar)).rank := by
    rw [← rank_kron, ← kron_map, (Presents.kron fun k => h k (g k)).rank (), Blocks.sections, forms_eq]
    rw [← show S.ideal Qbar = ⨆ k, (ideal Qbar (S.factor k).eqs).map _ from Blocks.ideal_eq_iSup]; rfl
  choose Λ lim using fun k => exists_volume Qbar (S.factor k)
  refine ⟨∏ k, if S.moving k then Λ k * a k ^ (S.factor k).d else ((q k ⌈a k⌉ ()).map (algebraMap Qbar Qbar)).rank, fun C => ?_⟩
  simp only [eq, Blocks.vol, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine tendsto_finsetProd _ fun k _ => ?_
  split_ifs with mov
  · obtain ⟨hu, hg, -⟩ := C.moving k mov
    have big := tendsto_intCast_atTop_iff.1 (hu.num (pos k mov) hg)
    obtain ⟨g, e⟩ := skolem.1 ((big.eventually_ge_atTop 0).mono fun _ => Int.eq_ofNat_of_zero_le)
    replace big := tendsto_natCast_atTop_iff.1 (big.congr' e)
    refine (((lim k).comp big).mul (hg.pow _)).congr' ?_
    filter_upwards [e, big.eventually_gt_atTop 0] with i e p
    rw [e, (h k _).hilb, Function.comp, div_pow]; exact div_mul_div_cancel₀ (by positivity)
  · exact tendsto_const_nhds.congr fun i => by rw [(C.fixed k mov i).1, (C.fixed k mov i).2.1, one_pow, div_one]

variable (m a) in
@[simps] def Course.real (σ : S.ι → Qbar →+* Qbar) (u : S.ι → I → ℝ) (pos : ∀ k i, 0 ≤ u k i) (big : ∀ k, Tendsto (u k) l atTop) : Course m a l where
  σ k := if S.moving k then σ k else .id _
  u k i := S.units (u k i) k
  g k i := ⌈a k * S.units (u k i) k⌉
  n k j i t := ⌈((m j k).get t).2 * S.units (u k i) k⌉₊
  same k h := by simp [h]
  fixed k h := by simp [Blocks.units, h]
  moving k h := by
    simp only [Blocks.units, h, ite_true]
    refine ⟨big k, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using (big k).inv_tendsto_atTop.const_add (a k)) ?_ ?_, fun j t => ?_⟩
    · filter_upwards [(big k).eventually_gt_atTop 0] with i p using (le_div_iff₀ p).2 (Int.le_ceil _)
    · filter_upwards [(big k).eventually_gt_atTop 0] with i p; grw [Int.ceil_lt_add_one]; field_simp; rfl
    split_ifs with p
    · exact (tendsto_nat_ceil_mul_div_atTop p.le).comp (big k)
    · exact fun i => Nat.ceil_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 p) (pos k i))

end GaussianVarieties.Transfer
