import Gln.GaussianModel.SteinbergForms.Deformation.Grid.EtaleCover
import Gln.GaussianModel.SteinbergForms.Lamination.Lists.FundamentalDomain
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.Defs

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology SteinbergRankThree.Half Module Submodule
open SteinbergRankThree.Half.Vertex (κ res)
open SteinbergForms.Lam.Vertex (Plane ev red Red HasRed)
open scoped NNReal

variable [Datum]

def pole (z : Hs m) : ℝ≥0 := Lam.canon z ^ Lam.peakDeg m / ‖Lam.standardVertexPeak z‖₊

theorem polar : Lam.Vertex.Polar (Lam.peakDeg m) Lam.standardVertexPeak pole := Lam.Vertex.polar_standardVertexPeak m

theorem card_var : Fintype.card (Var Hs₂) = 2 * m := (Fintype.card_sigma (α := fun _ : Fin 2 => Fin m)).trans (by simp)

theorem finrank_pow_le {M : Submodule (⊥ : Coef).int (Hs m → Cl)} {W} (h : HasRed M W) (l : M ≤ Sec ⊥ .univ pole) {χ : ℝ} (p : Lam.chi < χ) :
    ∀ᶠ k : ℕ in atTop, finrank κ ↥(W ^ k) ≤ χ * (Lam.peakDeg m * k) ^ m := by
  classical
  obtain ⟨R, C, s⟩ := Lam.Lists.spans_chi
  obtain ⟨χ', a, b⟩ := exists_between p
  have t := ((tendsto_natCast_div_add_atTop (C : ℝ)).pow m).const_mul χ
  filter_upwards [(tendsto_id.const_mul_atTop' polar.pos).eventually ((s _ (sub_pos.2 a) ⊥).and ((t.eventually_const_le (by simpa using b)).and (eventually_gt_atTop 0)))]
    with k ⟨s, c, o⟩
  obtain ⟨t, i, e, s⟩ := s 1
  have v : span (⊥ : Coef).int (t : Set (Hs m → Cl)) ≤ Sec ⊥ (region _ 0) 1 := span_le.2 fun g h => (i g h).2
  have u : HasRed ((⊥ : Coef).int ∙ Lam.standardVertexPeak ^ k) (κ ∙ red (𝔪 := m) (Lam.standardVertexPeak ^ k)) :=
    ⟨by simpa using polar.pow_mem ⊥ k, by rw [Lam.Vertex.Red_span (by simpa using polar.pow_mem ⊥ k), Set.image_singleton]⟩
  have x := Lam.Vertex.Red_le_of_small v (pow_lt_one₀ zero_le (inv_lt_one_of_one_lt₀ one_lt_ell) one_ne_zero) <| s.trans' <| le_inf (by
    intro f hf
    obtain ⟨g, m, rfl⟩ := mem_span_singleton_mul.1 hf
    replace m := Lam.Vertex.Sec_pow_le k (pow_le_pow_left' l k m)
    refine ⟨(polar.isFn.pow k).mul m.1, fun z _ => ?_⟩
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, nnnorm_mul, nnnorm_pow, smul_eq_mul, pow_mul, ← polar.eq, id]
    grw [m.2 z trivial, ← one_lt_ell.le]; simp [mul_pow]) (u.mul (h.pow k)).le
  rw [(u.mul (h.pow k)).eq, Lam.Vertex.Red_span (span_le.1 v), ← Finset.coe_image] at x
  have y := (equivMapOfInjective (LinearMap.mulLeft κ (red (Lam.standardVertexPeak ^ k))) (polar.isUnit k).mul_right_injective (W ^ k)).finrank_eq.trans_le <|
    (finrank_mono (x.trans' (Submodule.map_le_iff_le_comap.2 fun _ => Submodule.mul_mem_mul (mem_span_singleton_self _)))).trans
      ((finrank_span_finset_le_card _).trans Finset.card_image_le)
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)] at c
  grw [y, e]; simpa using c

theorem exists_generates {χ : ℝ} (p : Lam.chi < χ) (j : Fin 2) : ∃ W, Generates W (fun z : Hs₂ => pole (z j)) ∧
    (∀ i, (bar fun z : Hs₂ => coord (z j) i) ∈ W) ∧ ∀ᶠ k : ℕ in atTop, finrank κ ↥(W ^ k) ≤ χ * (Lam.peakDeg m * k) ^ m := by
  obtain ⟨s, l, g, one, x, -⟩ := polar.exists_finset
  have int (f) (h : f ∈ s) : f ∈ Sec ⊥ (region (Hs m) 0) 1 := (polar.hasRed ⊥).le (l f h)
  let W := span κ (red '' (s : Set (Hs m → Cl)))
  have fg : W.FG := fg_span (Set.toFinite _)
  let ψ (j : Fin 2) : Plane m →ₐ[κ] region Hs₂ 0 → κ := .pi fun z => ev ⟨z.1 j, mem_region_pi.1 z.2 j⟩
  obtain ⟨z, v⟩ := Lam.Lists.exists_vertices
  have k (j f) (h : f ∈ s) : (fun z : Hs₂ => f (z j)) ∈ Tame Hs₂ ∧ (bar fun z : Hs₂ => f (z j)) = ψ j (red f) :=
    ⟨Tame.of_le_one v ((l f h).1.comp (isFn_apply j)) fun z m => (int f h).2 _ (mem_region_pi.1 m j), funext fun z => (Lam.Vertex.ev_red (int f h) ⟨_, _⟩).symm⟩
  refine ⟨W.map (ψ j).toLinearMap, ⟨fg.map _, one_le.2 ⟨1, subset_span ⟨1, one, by simp⟩, by simp⟩, fun _ => polar.one_le _,
    Submodule.map_le_iff_le_comap.2 (span_le.2 (Set.forall_mem_image.2 fun f h => ⟨_, (k j f h).1, fun z => (l f h).2 _ trivial, (k j f h).2⟩)),
    (fun (f : Hs m → Cl) (z : Hs₂) => f (z j)) '' s, Set.toFinite _, fun z m => ?_⟩, fun i => ⟨_, subset_span (x i), funext fun _ => Lam.Vertex.ev_xy ..⟩,
    (finrank_pow_le ⟨span_le.2 int, Lam.Vertex.Red_span int⟩ (span_le.2 l) p).mono fun k h => ?_⟩
  · obtain ⟨f, h, e⟩ := s.exists_mem_eq_sup ⟨1, one⟩ (‖· (z j)‖₊)
    exact ⟨_, ⟨f, h, rfl⟩, (k j f h).1, ⟨_, subset_span ⟨f, h, rfl⟩, (k j f h).2.symm⟩, ((g (mem_region_pi.1 m j)).symm.trans e).le⟩
  · have := Module.Finite.of_fg (fg.pow k)
    rw [← Submodule.map_pow]; exact (Nat.cast_le.2 (finrank_map_le _ (W ^ k))).trans h

theorem exists_cover {χ : ℝ} (p : Lam.chi < χ) {a : Fin 2 → ℕ} (o : ∀ j, 0 < a j) (d : ∀ j, ℓ ∣ a j) :
    ∃ t : Hs₂ → _, IsCover t ∧ (∀ᶠ z in nearVertex Hs₂, ∏ j, pole (z j) ^ a j ≤ 1 ⊔ ‖t z‖₊) ∧
      ∀ Z : Finset Hs₂, (∀ z ∈ Z, z ∈ region Hs₂ 0 ∧ ‖t z‖₊ < 1) → (∀ y ∈ Z, ∀ z ∈ Z, t y = t z) →
        Z.card ≤ (2 * m).factorial * ∏ j, χ * (Lam.peakDeg m * a j) ^ m := by
  choose a' e using d
  obtain rfl := funext e
  replace o (j) := Nat.pos_of_mul_pos_left (o j)
  obtain ⟨z, v⟩ := Lam.Lists.exists_vertices
  choose W gen x r using exists_generates p
  have top (j) : W j ≤ ∏ j, W j ^ a' j := (le_self_pow (gen j).one_le (o j).ne').trans <|
    Finset.single_le_prod (fun j _ => ((gen j).pow (a' j)).one_le) (Finset.mem_univ j)
  have c := Lam.Lists.chi_pos.trans p
  have one (z : Hs₂) (j) (_ : j ∈ Finset.univ) : 1 ≤ pole (z j) ^ a' j := one_le_pow₀ (polar.one_le _)
  obtain ⟨t, c, b, n⟩ := Generates.exists_cover (W := ∏ j, W j ^ a' j) (ω := fun z : Hs₂ => ∏ j, pole (z j) ^ a' j)
    (E := ∏ j, χ * (Lam.peakDeg m * a' j) ^ m) v (by simp only [Fin.prod_univ_two]; exact ((gen 0).pow _).mul ((gen 1).pow _))
    (fun i => top i.1 (x i.1 i.2)) (fun z => height_pi_le.2 ⟨Finset.one_le_prod (one z), fun j =>
      ((polar.height_le _).trans (le_self_pow₀ (polar.one_le _) (o j).ne')).trans (Finset.single_le_prod (one z) (Finset.mem_univ j))⟩) (by
    filter_upwards [eventually_all.2 fun j => (tendsto_id.const_mul_atTop' (o j)).eventually (r j)] with k h
    have := fun j k => Module.Finite.of_fg ((gen j).fg.pow k)
    rw [Fin.prod_univ_two, mul_pow, ← pow_mul, ← pow_mul]
    refine (Nat.cast_le.2 (Vertex.finrank_mul_le ..)).trans ((Nat.cast_mul ..).trans_le ((mul_le_mul (h 0) (h 1) (by positivity) (by positivity)).trans_eq ?_))
    simp only [card_var, Fin.prod_univ_two, id, Nat.cast_mul, mul_pow]; ring) (Fact.out : ℓ.Prime).pos dvd_rfl
  refine ⟨t, c, by simpa only [pow_mul', Finset.prod_pow] using b, fun Z a b => (n Z a b).trans_eq ?_⟩
  simp only [card_var, Fin.prod_univ_two, Nat.cast_mul, mul_pow]; ring

theorem onChambers_pole (c d : ℝ) : Length.OnChambers fun z => c - d * Real.log (pole z) := fun γ => by
  let A : Submodule ℝ (Hs m → ℝ) := {
    carrier := {ψ | ∃ (c : ℝ) (b : Fin (m + 1) → ℝ), ∀ z ∈ Lam.chamber, ψ z = c + ∑ i, b i * Real.log ‖z.vec i‖}
    zero_mem' := ⟨0, 0, by simp⟩
    add_mem' := fun ⟨c, b, h⟩ ⟨c', b', k⟩ => ⟨c + c', b + b', fun z m => by simp [h z m, k z m, add_mul, Finset.sum_add_distrib]; ring⟩
    smul_mem' r _ := fun ⟨c, b, h⟩ => ⟨r * c, r • b, fun z m => by simp [h z m, mul_add, Finset.mul_sum, mul_assoc]⟩ }
  have con (c : ℝ) : (fun _ => c) ∈ A := ⟨c, 0, by simp⟩
  have congr {φ ψ} (h : φ ∈ A) (e : ∀ z ∈ Lam.chamber, ψ z = φ z) : ψ ∈ A := let ⟨c, b, h⟩ := h; ⟨c, b, fun z m => (e z m).trans (h z m)⟩
  have form (δ : GL (Fin n) ℚ_[ℓ]) (j) : (fun z : Hs m => Real.log ‖z.form (δ j)‖) ∈ A := by
    obtain ⟨i, h⟩ := Lam.exists_form_eq_term (δ j)
    refine ⟨Real.log ‖δ j i‖, Pi.single i 1, fun z m => ?_⟩
    have e : ‖z.form (δ j)‖ = ‖δ j i‖ * ‖z.vec i‖ := congrArg NNReal.toReal (h z m)
    have := mul_ne_zero_iff.1 (e ▸ (show 0 < ‖z.form (δ j)‖ from z.row_pos δ j).ne')
    simp [e, Real.log_mul this.1 this.2, Pi.single_apply]
  have log (δ) : (fun z : Hs m => Real.log ‖Lam.logForm δ z‖) ∈ A := congr (sub_mem (con (Real.log ‖δ.1.det‖)) (sum_mem (t := .univ) fun j _ => form δ j)) fun z _ => by
    rw [← coe_nnnorm, Lam.nnnorm_logForm, NNReal.coe_div, Real.log_div (mod_cast (Hs.det_pos δ).ne') (mod_cast (z.prod_row_pos δ).ne'), NNReal.coe_prod,
      Real.log_prod fun j _ => mod_cast (z.row_pos δ j).ne']
    simp
  obtain ⟨δ, e⟩ := Lam.exists_bump_eq m 1
  refine congr (sub_mem (con c) (A.smul_mem d (sum_mem (t := .univ) fun i _ => sub_mem (log 1) (log (δ i * γ))))) fun z h => ?_
  have k : pole (γ • z) = ∏ i, ‖Lam.logForm 1 z‖₊ / ‖Lam.logForm (δ i * γ) z‖₊ := by
    have := fun i => congrArg (·⁻¹) (Lam.nnnorm_slash_div (γ := γ) 1 (Lam.logForm (δ i)) z)
    simp only [Lam.slash_logForm, pow_one, inv_div] at this
    simp only [Hs.orth_iff.1 h.1, this]; simp [pole, Lam.standardVertexPeak, e]
  have n (δ) : ‖Lam.logForm δ z‖ ≠ 0 := (show 0 < ‖Lam.logForm δ z‖ from Lam.logForm_pos δ z).ne'
  simp only [k]; push_cast; rw [Real.log_prod fun _ _ => div_ne_zero (n _) (n _)]
  simp [Real.log_div (n _) (n _)]

end SteinbergForms.Deform
