import Gln.GaussianModel.SteinbergForms.Definite.ClassCount.BalancedForms
import Gln.GaussianModel.SteinbergForms.Definite.ClassCount.IndependentPermutations
import Gln.GaussianModel.SteinbergForms.Minors.MatchingRelation
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Hypotheses

noncomputable section
namespace SteinbergForms.Definite.Count
open Minors SteinbergForms.Unitary Building Finset Filter Topology MeasureTheory Module Equiv
open ExteriorAlgebra (algebraMapInv)

variable [Datum] {ι : Type} [DecidableEq ι] (col : ι → Submodule ℝ (LeafGroup → ℝ)) {e : LeafGroup → ℝ} {f : ℕ → LeafGroup → ℝ} {K : LeafGroup × LeafGroup → ℝ} {r : ℕ}

def coreForms (S : Finset ι) : Submodule ℝ ((ι → LeafGroup) → Minors.Forms m (ι × Fin 2)) := .span ℝ {F | ∃ φ ∈ core col S, ∃ α, (φ 1 · • α) = F}

variable {col}

theorem mul_mem_coreForms {S T F F'} (a : F ∈ coreForms col S) (b : F' ∈ coreForms col T) (d : Disjoint S T) : F * F' ∈ coreForms col (S ∪ T) := by
  refine (Submodule.span_mul_span ..).trans_le (Submodule.span_mono ?_) (Submodule.mul_mem_mul a b)
  rintro _ ⟨_, ⟨φ, p, α, rfl⟩, _, ⟨ψ, q, β, rfl⟩, rfl⟩
  exact ⟨_, core_mul d (Submodule.mul_mem_mul p q), α * β, funext fun g => (smul_mul_smul_comm (φ 1 g) α (ψ 1 g) β).symm⟩

theorem exists_local (a b : ι) (p l) (L : Dual ℝ _) : ∃ C : locals true false, ∀ γ, C.1 (mats (Pi.mulSingle true γ)) = L (graphClass a b γ p l) := by
  let d (h : ChamberTranslates (Bool × Fin 2)) (i) := diagonal (m := m) (halves a b i) fun s => h (s, i)
  refine ⟨⟨fun h => L (cup (d h 0 p) (d h 1 p) l), fun x k h => ?_, fun y h => ?_, ?_⟩, fun γ => ?_⟩
  · have e (i) : d (h * x) i = d h i := diagonal_congr fun p s => by
      simpa [ends, mul_smul] using spread_of_faceStabiliser (p := fun j : Bool × Fin 2 => p (halves a b j.2 j.1)) (faceStabiliser_anti (Set.subset_univ _) k) (s, i)
    simp only [e]
  · have e (i) : d (y ∘ Prod.snd * h) i = d h i := diagonal_smul (h := fun s => h (s, i)) (y i)
    simp only [e]
  · obtain ⟨T, t, k⟩ := exists_ratio_le m (ℓ ^ 16)
    refine ⟨_, isCompact_univ_pi fun _ => t, fun h => not_imp_comm.1 fun z i _ => k _ _ (Hs.over_pt (.vertex 0)).mem_region _ (Hs.over_pt (.vertex 0)).mem_region ?_⟩
    have e : diagonal (halves a b i) (fun s => bif s then between true false h i else 1) = d h i :=
      .trans (congrArg _ (funext fun s => by cases s <;> simp [between])) (diagonal_smul (h (false, i))⁻¹)
    simpa [ratioAt, ends] using mt (diagonal_eq_zero (p := fun _ => .vertex 0)) <| e.trans_ne fun e => z <| by
      refine cup_mem (V := L.ker) fun _ _ _ _ => ?_
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals simp [e]
  · have e (i) : d (mats (Pi.mulSingle true γ)) i = diagonal (halves a b i) (chambers γ i) := congrArg (diagonal _) (funext fun s => by cases s <;> simp [mats_apply, chambers])
    simp only [e, graphClass]

theorem series_mem [Fintype ι] (h : IsPair true false f K) {a b : ι} (ne : a ≠ b) (x : col a = columns K) (y : col b = columns (K ∘ Prod.swap)) (p l) :
    (series a b K.curry · p l) ∈ coreForms col {a, b} := by
  have B := finBasis ℝ (Minors.Forms m (ι × Fin 2))
  suffices ∀ i, (fun g => B.coord i (series a b K.curry g p l) • B i) ∈ coreForms col {a, b} by simpa [sum_fn] using sum_mem (t := univ) fun i _ => this i
  intro i
  obtain ⟨C, e⟩ := exists_local a b p l (B.coord i)
  obtain ⟨_, -, mem⟩ := Minors.exists_cosets.choose_spec
  have k := pair_mem_core (col := col) (u := (bif · then a else b)) h (by simp [Function.Injective, ne, ne.symm]) x y C
  refine Submodule.subset_span ⟨_, by simpa using k, B i, funext fun g => congrArg (· • B i) <|
    (congrFun (h.form_one C (t := cosets) fun γ z => (@mem ι a b γ fun o => z (by rw [e, o]; simp)).1) (g ∘ (bif · then a else b))).trans ?_⟩
  simp [e, series, -Basis.coord_apply]

theorem exists_matching (h : IsPair true false f K) {col : Fin r ⊕ Fin r → _} (x : ∀ i, col (.inl i) = columns K) (y : ∀ i, col (.inr i) = columns (K ∘ Prod.swap))
    {M : Mesh _ (Fin (m + 1))} (fits : ∀ e, M.Fits e) (π : Perm (Fin r)) (s : Finset (Fin r)) :
    ∃ z : (Fin r ⊕ Fin r → LeafGroup) → _, (∀ g, IsClass M mats (#s * (2 * m)) fun δ => z (δ • g)) ∧ (∀ p l, (z · p l) ∈ coreForms col (s.disjSum (s.image π))) ∧
      ∀ g p v, algebraMapInv (z g p [v]) = ∏ i ∈ s, algebraMapInv (series (.inl i) (.inr (π i)) K.curry g p [v]) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ l => if l.length = 1 then 1 else 0, fun _ => by simpa using isClass_one, fun _ _ => Submodule.subset_span ⟨1, ?_, _, funext fun _ => one_smul ..⟩, by simp⟩
    refine le_core ((Submodule.span_singleton_le_iff_mem ..).2 ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl, continuous_const⟩, ⟨1, by simp⟩, by simp, by simp, fun _ _ _ _ => rfl⟩)
      (fun s => (Submodule.span_singleton_le_iff_mem ..).2 (Submodule.subset_span (funext fun _ => ?_))) (Submodule.mem_span_singleton_self 1)
    simp only [mean_apply, Pi.one_apply, sum_option_zmod_const]; exact inv_smul_smul₀ (by positivity) _
  | insert i s new ih =>
    obtain ⟨z, a, b, c⟩ := ih
    refine ⟨fun g p => cup (z g p) (series (.inl i) (.inr (π i)) K.curry g p), fun g => ?_, fun p l => cup_mem_fun fun _ t k _ => ?_, by simp [cup, c, new, mul_comm]⟩
    · rw [card_insert_of_notMem new, add_one_mul]
      exact (a g).cup (isClass_series Sum.inl_ne_inr fits (h.bump · |>.2) (fun g g' => h.lim.tendsto_at (g, g')) g)
    convert mul_mem_coreForms (b p _) (T := {.inl i, .inr (π i)}) ?_ (by simpa) using 2
    · ext (_ | _) <;> simp
    exact series_mem h Sum.inl_ne_inr (x _) (y _) p (t :: k)

def Acts (R : ℕ) (c : Perm (Fin r) → ℝ) : Prop := ∃ a b : Fin r → Fin R, ∑ π, c π * (if a = b ∘ π then 1 else 0) ≠ 0

theorem Approx.exists_negligible (h : Approx e f K) (symm : ∀ u, e u⁻¹ = e u) : ∃ r > 0, ∀ M : Mesh _ (Fin (m + 1)), (∀ e, M.Fits e) →
    ∃ c : Perm (Fin r) → ℝ, Acts (n ^ 2 * finrank ℝ (steinberg e) + 1) c ∧
      (fun g v p => ∑ π, c π * ∏ i, algebraMapInv (series (Sum.inl i) (.inr (π i)) K.curry g p [v])) ∈ negligible M (r * (2 * m)) := by
  obtain ⟨r, many, pos⟩ := ((eventually_relation (n ^ 2 * finrank ℝ (steinberg e))).and (eventually_gt_atTop 0)).exists
  refine ⟨r, pos, fun M fits => ?_⟩
  let W : Fin r ⊕ Fin r → _ := Sum.elim (fun _ => K) fun _ => K ∘ Prod.swap
  obtain ⟨A, faithful, _, onto, harm⟩ := exists_coeffs (e := e) (K := W) (f := Sum.elim (fun _ => f) fun _ i u => f i u⁻¹) <| Sum.rec (fun _ => h) fun _ =>
    ⟨h.swap, h.integrable, h.near.congr fun i => (integral_inv_eq_self ..).symm.trans (by simp [symm])⟩
  choose z cl mem eq using fun π => exists_matching (col := (columns <| W ·)) ⟨h.1, by simp, by simp⟩ (fun _ => rfl) (fun _ => rfl) fits π univ
  simp only [card_univ, Fintype.card_fin, image_univ_equiv, univ_disjSum_univ] at cl mem
  obtain ⟨Y, _, x, le, vert⟩ := faithful.exists_mem_negligible_of_sum_smul_eq_zero (by nlinarith [two_le_m]) harm cl fun π p l => Submodule.span_le.2 (by
    rintro _ ⟨φ, k, α, rfl⟩
    obtain ⟨x, e⟩ := onto φ k
    exact ⟨x ⊗ₜ α, funext (by simp [e])⟩) (mem π p l)
  obtain ⟨c, zero, acts⟩ := many Y x (le.trans_eq (by rw [Fintype.card_sum, Fintype.card_fin]; rw [mul_pow, ← pow_mul, ← mul_two, mul_comm 2 (r * 2), mul_left_comm]))
  exact ⟨c, acts, by simpa only [eq] using vert c zero⟩

theorem exists_relation (h : IsFinite e) (symm : ∀ u, e u⁻¹ = e u) (zero : ∫ u, e u = 0) :
    ∃ r > 0, ∃ c : Perm (Fin r) → ℝ, Acts (n ^ 2 * finrank ℝ (steinberg e) + 1) c ∧ Modules.Relates e c := by
  classical
  obtain ⟨f, K, rank, bump, near, lim⟩ := h.out
  obtain ⟨r, pos, rel⟩ := Approx.exists_negligible ⟨⟨rank, bump, squeeze_zero_norm (fun i => by
    simpa [integral_sub ((bump i).1.integrable_of_hasCompactSupport (bump i).2) h.integrable, zero] using
      norm_integral_le_integral_norm (μ := volume) fun u => f i u - e u) near, lim⟩, h.integrable, near⟩ symm
  obtain ⟨_, le⟩ := (of_finiteRank rank).2.1
  obtain ⟨M, fits⟩ := (eventually_all.2 (eventually_fits m (J := (Fin r ⊕ Fin r) × Fin 2))).exists
  obtain ⟨c, acts, y, vert, small⟩ := rel M fits
  refine ⟨r, pos, c, acts, fun χ k cycle num tame => ?_⟩
  choose 𝒮 has step using fun π => (num π).exists_steps cycle (by simp) fits
  obtain ⟨s, mem, near, lim⟩ := exists_steps (𝒮 := univ.inf 𝒮) (K := K.curry) h.integrable bump near lim
    (inf_induction (p := HasSmall) (.of_eventually (by simp)) (fun _ a _ => a.inter) fun π _ => has π)
  choose x fam fst snd using fun i π => step π (s i) fun U m => (mem i U m).imp_left (inf_le (f := 𝒮) (mem_univ π) ·)
  obtain ⟨d, e⟩ : ∃ d, r * (2 * m) = d + 1 := Nat.exists_eq_add_of_le' (by nlinarith [two_le_m])
  simp only [Fintype.card_fin, e] at fam vert snd
  have t := cycle.bounded.tendsto (L := atTop) (fun i => sub_mem (sum_mem (t := univ) fun π _ => Submodule.smul_mem _ (c π) (fam i π)) (vert i).1) fun v p => by
    have k (π : Perm (Fin r)) := tendsto_prod_sub (l := atTop.comap Prod.fst)
      (a := fun i (q : ℕ × _) => theta (Sum.inl i) (.inr (π i)) (kernel (steps (s q.1))) q.2 v p) (b := fun i q => theta (Sum.inl i) (.inr (π i)) K.curry q.2 v p)
      (fun i => by
        simpa [theta_apply, sub_mul] using tendsto_finsetSum cosets fun q _ => (lim.comp (x := atTop.comap Prod.fst) (f := fun x : ℕ × (Fin r ⊕ Fin r → LeafGroup) =>
          (x.1, x.2 (.inl i), q.out⁻¹ • x.2 (.inr (π i)))) (tendsto_comap_iff.2 tendsto_comap)).mul_const (algebraMapInv (graphClass (Sum.inl i) (.inr (π i)) q.out p [v])))
      (fun i => ⟨_, fun _ => by rw [theta_apply]; exact norm_sum_le_of_le (E := ℝ) _ fun q _ => norm_mul_le_of_le (le _) le_rfl⟩) univ
    simpa [Prod.fst_sum, fst, mul_sub, theta] using (tendsto_finsetSum univ fun π _ => (k π).const_mul (c π)).sub (small v p)
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun π _ => (tendsto_integral_prod (fun i => integrable_steps fun U m => (mem i U m).2) h.integrable near
    (tame π).1 (tame π).2).const_mul (c π)) (mul_zero ((-1 : ℝ) ^ r) ▸ (t.const_mul _).congr fun i => ?_)
  simp [cycle.eq_zero_of_mem_verticalIdeal (vert i).2, Prod.snd_sum, mul_sum, mul_left_comm _ (c _), snd, integral_steps (fun U m => (mem i U m).2) (tame _).1 (tame _).2]

end SteinbergForms.Definite.Count
