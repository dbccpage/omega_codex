import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
section

open scoped Topology
open PadicHodge Filter Ideal

namespace PhiModuleTheory.T.ConvergentSequenceRing
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def fam (L : Option ℕ → PadicCoeffField p) : Subalgebra ℤ_[p] (Option ℕ → Qp p) where
  carrier := {f | (∀ i, f i ∈ OE (L i)) ∧ Tendsto (fun j => f (some j)) atTop (𝓝 (f none))}
  mul_mem' := fun a b => ⟨fun i => mul_mem (a.1 i) (b.1 i), a.2.mul b.2⟩
  add_mem' := fun a b => ⟨fun i => add_mem (a.1 i) (b.1 i), a.2.add b.2⟩
  algebraMap_mem' := fun a => ⟨fun i => (OE (L i)).algebraMap_mem a, tendsto_const_nhds⟩

def co (L : Option ℕ → PadicCoeffField p) (i : Option ℕ) : fam L →ₐ[ℤ_[p]] Qp p :=
  (Pi.evalAlgHom ℤ_[p] (fun _ => Qp p) i).comp (fam L).val
def ev (L : Option ℕ → PadicCoeffField p) (i : Option ℕ) : fam L →ₐ[ℤ_[p]] OE (L i) :=
  (co L i).codRestrict (OE (L i)) fun f => f.2.1 i
def cst (L : Option ℕ → PadicCoeffField p) (h : ∀ i, L none ≤ L i) : OE (L none) →ₐ[ℤ_[p]] fam L :=
  ((Pi.constAlgHom ℤ_[p] (Option ℕ) (Qp p)).comp (OE (L none)).val).codRestrict (fam L)
    fun x => ⟨fun i => ⟨h i x.2.1, x.2.2⟩, tendsto_const_nhds⟩

theorem co_apply (L : Option ℕ → PadicCoeffField p) (i) (f : fam L) : co L i f = f.1 i := rfl
theorem ev_apply (L : Option ℕ → PadicCoeffField p) (i) (f : fam L) : (ev L i f : Qp p) = f.1 i := rfl
theorem ev_cst (L : Option ℕ → PadicCoeffField p) (h : ∀ i, L none ≤ L i) (i) :
    (ev L i).comp (cst L h) = inc (h i) := by
  ext x
  rfl

theorem norm_prime_pos₆ : 0 < ‖(p : Qp p)‖ :=
  norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
theorem norm_prime_lt_one₉ : ‖(p : Qp p)‖ < 1 := by
  have e : (p : Qp p) = (((p : ℚ_[p])) : Qp p) := by simp
  rw [e, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem le_one (L : Option ℕ → PadicCoeffField p) (f : fam L) (i) : ‖f.1 i‖ ≤ 1 := (f.2.1 i).2

theorem prime_pow_mul_family_apply (L : Option ℕ → PadicCoeffField p) (g : fam L) (k : ℕ) (i) :
    ((p : fam L) ^ k * g).1 i = (p : Qp p) ^ k * g.1 i := by
  rw [← co_apply, map_mul, map_pow, map_natCast, co_apply]

theorem dvd_iff (L : Option ℕ → PadicCoeffField p) (f : fam L) (k : ℕ) :
    (p : fam L) ^ k ∣ f ↔ ∀ i, ‖f.1 i‖ ≤ ‖(p : Qp p)‖ ^ k := by
  constructor
  · rintro ⟨g, rfl⟩ i
    rw [prime_pow_mul_family_apply, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (le_one L g i)
  · intro h
    have hp : (0 : ℝ) < ‖(p : Qp p)‖ ^ k := pow_pos norm_prime_pos₆ k
    have hn : (p : Qp p) ^ k ≠ 0 := by
      rw [← norm_pos_iff, norm_pow]; exact hp
    refine ⟨⟨fun i => f.1 i / (p : Qp p) ^ k, fun i => ⟨div_mem (f.2.1 i).1
      (pow_mem (natCast_mem _ _) _), ?_⟩, f.2.2.div_const _⟩, Subtype.ext (funext fun i => ?_)⟩
    · rw [norm_div, norm_pow, div_le_one hp]; exact h i
    · rw [prime_pow_mul_family_apply]
      exact (mul_div_cancel₀ _ hn).symm

theorem lim_mem (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (u : ℕ → Qp p) (hu : ∀ n, u n ∈ E)
    (hc : CauchySeq u) : ∃ l ∈ E, Tendsto u atTop (𝓝 l) := by
  let S : Submodule ℚ_[p] (Qp p) := E.toSubalgebra.toSubmodule
  have : FiniteDimensional ℚ_[p] S := inferInstanceAs (FiniteDimensional ℚ_[p] E)
  have hcl : IsClosed (S : Set (Qp p)) := Submodule.closed_of_finiteDimensional S
  have : CompleteSpace S := FiniteDimensional.complete ℚ_[p] S
  let v : ℕ → S := fun n => ⟨u n, hu n⟩
  have hv : CauchySeq v := by
    rw [Metric.cauchySeq_iff] at hc ⊢
    exact hc
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hv
  exact ⟨l, l.2, (continuous_subtype_val.tendsto l).comp hl⟩

theorem coef (L : Option ℕ → PadicCoeffField p) (hf : ∀ i, FiniteDimensional ℚ_[p] (L i)) : Coef p (fam L) := by
  have hp0 : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : Qp p)) norm_prime_lt_one₉
  have hmem : ∀ (n : ℕ) (x : fam L), x ∈ (span {(p : fam L)}) ^ n ↔ (p : fam L) ^ n ∣ x := by
    intro n x
    rw [span_singleton_pow, mem_span_singleton]
  refine ⟨fun a h => Subtype.ext (funext fun i => ?_), ?_⟩
  · have := congrArg (co L i) h
    rw [map_mul, map_natCast, map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hp0
  refine { haus' := fun x hx => ?_, prec' := fun x hx => ?_ }
  · simp only [SModEq.zero, smul_eq_mul, mul_top, hmem, dvd_iff] at hx
    refine Subtype.ext (funext fun i => ?_)
    have := ge_of_tendsto' hq fun n => hx n i
    exact norm_le_zero_iff.1 this
  · simp only [SModEq.sub_mem, smul_eq_mul, mul_top, hmem, dvd_iff] at hx
    have hx' : ∀ {m n : ℕ}, m ≤ n → ∀ i, ‖(x m).1 i - (x n).1 i‖ ≤ ‖(p : Qp p)‖ ^ m :=
      fun h i => hx h i
    have hc : ∀ i, CauchySeq fun n => (x n).1 i := fun i =>
      cauchySeq_of_le_tendsto_0' (fun n => ‖(p : Qp p)‖ ^ n)
        (fun n m h => by rw [dist_eq_norm]; exact hx' h i) hq
    have hl : ∀ i, ∃ l ∈ L i, Tendsto (fun n => (x n).1 i) atTop (𝓝 l) := fun i =>
      have := hf i
      lim_mem (L i) _ (fun n => ((x n).2.1 i).1) (hc i)
    choose l hlE hl using hl
    have hb : ∀ m i, ‖(x m).1 i - l i‖ ≤ ‖(p : Qp p)‖ ^ m := fun m i => by
      refine le_of_tendsto ((tendsto_const_nhds (x := (x m).1 i)).sub (hl i)).norm ?_
      filter_upwards [Filter.eventually_ge_atTop m] with n hn
      exact hx' hn i
    have hlim : Tendsto (fun j => l (some j)) atTop (𝓝 (l none)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨m, hm⟩ := ((tendsto_order.1 hq).2 (ε / 3) (by positivity)).exists
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (x m).2.2 (ε / 3) (by positivity)
      refine ⟨N, fun j hj => ?_⟩
      have h1 := hb m (some j)
      have h2 := hb m none
      have h3 := hN j hj
      rw [dist_eq_norm] at h3 ⊢
      have e : l (some j) - l none = -((x m).1 (some j) - l (some j)) +
        ((x m).1 (some j) - (x m).1 none) + ((x m).1 none - l none) := by ring
      rw [e]
      refine (norm_add₃_le).trans_lt ?_
      rw [norm_neg]
      linarith
    have hmemA : l ∈ fam L := ⟨fun i => ⟨hlE i, le_of_tendsto' (hl i).norm
      fun n => le_one L (x n) i⟩, hlim⟩
    refine ⟨⟨l, hmemA⟩, fun n => ?_⟩
    simp only [SModEq.sub_mem, smul_eq_mul, mul_top, hmem, dvd_iff]
    exact fun i => hb n i

end
end PhiModuleTheory.T.ConvergentSequenceRing
end
section

open scoped Topology Matrix
open PadicHodge Filter

namespace PhiModuleTheory.T.ConvergentRepresentationFamily
open PhiModuleTheory.T.ConvergentSequenceRing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

structure IsUniformlyConvergentRepFamily (H : Subgroup (Γ p)) (L : Option ℕ → PadicCoeffField p) (R : Option ℕ → LRep p n) (e : ℕ → ℝ) :
    Prop where
  rep : ∀ i, IsRepL H (R i)
  int : ∀ i, ∀ g ∈ H, ∀ a b, (R i g).val a b ∈ OE (L i)
  lim : Tendsto e atTop (𝓝 0)
  near : ∀ j, ∀ g ∈ H, ∀ a b, ‖(R (some j) g).val a b - (R none g).val a b‖ ≤ e j

variable {H : Subgroup (Γ p)} {L : Option ℕ → PadicCoeffField p} {R : Option ℕ → LRep p n} {e : ℕ → ℝ}

theorem IsUniformlyConvergentRepFamily.tend (h : IsUniformlyConvergentRepFamily H L R e) {g : Γ p} (hg : g ∈ H) (a b : Fin n) :
    Tendsto (fun j => (R (some j) g).val a b) atTop (𝓝 ((R none g).val a b)) :=
  tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun j => h.near j g hg a b) h.lim)

def mat (h : IsUniformlyConvergentRepFamily H L R e) (g : Γ p) (hg : g ∈ H) : Matrix (Fin n) (Fin n) (fam L) :=
  Matrix.of fun a b => ⟨fun i => (R i g).val a b, fun i => h.int i g hg a b, h.tend hg a b⟩

theorem mat_map (h : IsUniformlyConvergentRepFamily H L R e) (g : Γ p) (hg : g ∈ H) (i) :
    (mat h g hg).map (co L i) = (R i g).val := by
  ext a b
  rfl

theorem mat_ext {M N : Matrix (Fin n) (Fin n) (fam L)}
    (hh : ∀ i, M.map (co L i) = N.map (co L i)) : M = N := by
  exact Matrix.ext fun a b => Subtype.ext (funext fun i => congrFun (congrFun (hh i) a) b)

theorem mat_mul (h : IsUniformlyConvergentRepFamily H L R e) {g g' : Γ p} (hg : g ∈ H) (hg' : g' ∈ H) :
    mat h g hg * mat h g' hg' = mat h (g * g') (H.mul_mem hg hg') :=
  mat_ext fun i => by
    rw [Matrix.map_mul, mat_map, mat_map, mat_map, (h.rep i).2.1 g hg g' hg', Units.val_mul]

theorem rep_one (h : IsUniformlyConvergentRepFamily H L R e) (i) : R i 1 = 1 := by
  have := (h.rep i).2.1 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  simpa using this

theorem mat_one (h : IsUniformlyConvergentRepFamily H L R e) : mat h 1 H.one_mem = 1 :=
  mat_ext fun i => by
    rw [mat_map, rep_one h, Matrix.map_one _ (map_zero _) (map_one _), Units.val_one]

theorem mat_congr (h : IsUniformlyConvergentRepFamily H L R e) {g g' : Γ p} (hg : g ∈ H) (hg' : g' ∈ H) (hh : g = g') :
    mat h g hg = mat h g' hg' := by
  subst hh
  rfl

open Classical in
def rA (h : IsUniformlyConvergentRepFamily H L R e) : Γ p → GL (Fin n) (fam L) := fun g =>
  if hg : g ∈ H then
    ⟨mat h g hg, mat h g⁻¹ (H.inv_mem hg),
      by rw [mat_mul]; exact (mat_congr h _ _ (mul_inv_cancel g)).trans (mat_one h),
      by rw [mat_mul]; exact (mat_congr h _ _ (inv_mul_cancel g)).trans (mat_one h)⟩
  else 1

theorem rA_val_eq_mat (h : IsUniformlyConvergentRepFamily H L R e) {g : Γ p} (hg : g ∈ H) : (rA h g).val = mat h g hg := by
  simp only [rA, dif_pos hg]

theorem hom_of_isUniformlyConvergentRepFamily (h : IsUniformlyConvergentRepFamily H L R e) : BreuilKisin.Hom H (rA h) := fun a ha b hb =>
  Units.ext (by rw [Units.val_mul, rA_val_eq_mat h ha, rA_val_eq_mat h hb, rA_val_eq_mat h (H.mul_mem ha hb), mat_mul])

theorem spc_ev_rA (h : IsUniformlyConvergentRepFamily H L R e) {g : Γ p} (hg : g ∈ H) (i) : spc (ev L i) (rA h) g = R i g := by
  refine Units.ext ?_
  ext a b
  change (ev L i ((rA h g).val a b) : Qp p) = _
  rw [rA_val_eq_mat h hg]
  rfl

theorem exists_open_subgroup_norm_sub_one_le {ρ : LRep p n} (hr : IsRepL H ρ) {r : ℝ} (hr0 : 0 < r) (h1 : ρ 1 = 1) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H → ∀ a b,
      ‖((ρ g).val - 1) a b‖ ≤ r := by
  have hc : ContinuousAt (fun g => (ρ g).val) 1 :=
    (hr.2.2 1 H.one_mem).continuousAt (hr.1.mem_nhds H.one_mem)
  have hev : ∀ᶠ g in 𝓝 (1 : Γ p), ∀ a b, ‖((ρ g).val - 1) a b‖ < r := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    have h2 : Tendsto (fun g => ((ρ g).val - 1) a b) (𝓝 (1 : Γ p)) (𝓝 0) := by
      have hcont : Continuous fun m : Matrix (Fin n) (Fin n) (Qp p) => m a b :=
        continuous_id.matrix_elem a b
      have hc' : Tendsto (fun g => (ρ g).val) (𝓝 (1 : Γ p)) (𝓝 (1 : Matrix (Fin n) (Fin n) (Qp p))) := by
        simpa [ContinuousAt, h1] using hc
      have h3 : Tendsto (fun g => (ρ g).val a b) (𝓝 (1 : Γ p))
          (𝓝 ((1 : Matrix (Fin n) (Fin n) (Qp p)) a b)) := (hcont.tendsto _).comp hc'
      simpa [Matrix.sub_apply] using h3.sub_const ((1 : Matrix (Fin n) (Fin n) (Qp p)) a b)
    exact (h2.norm.eventually (by simpa using gt_mem_nhds hr0))
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hev
  exact ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, fun g hg _ a b => (hs hg a b).le⟩

theorem fin_inf (V : ℕ → Subgroup (Γ p)) (hV : ∀ j, IsOpen (V j : Set (Γ p))) (J : ℕ) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ j < J, U ≤ V j := by
  induction J with
  | zero => exact ⟨⊤, isOpen_univ, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ J ih =>
    obtain ⟨U, hU, hj⟩ := ih
    refine ⟨U ⊓ V J, hU.inter (hV J), fun j hlt => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | rfl
    · exact inf_le_left.trans (hj j h)
    · exact inf_le_right

theorem cts_rA (h : IsUniformlyConvergentRepFamily H L R e) : BreuilKisin.IsPadicContinuousAtOne H (rA h) := by
  intro k
  have hq : (0 : ℝ) < ‖(p : Qp p)‖ ^ k := pow_pos norm_prime_pos₆ k
  have hU := fun i => exists_open_subgroup_norm_sub_one_le (h.rep i) hq (rep_one h i)
  choose V hVo hV using hU
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((tendsto_order.1 h.lim).2 _ hq)
  obtain ⟨U, hUo, hU⟩ := fin_inf (fun j => V (some j)) (fun j => hVo _) J
  refine ⟨U ⊓ V none, hUo.inter (hVo none), fun g hg hgH a b => ?_⟩
  rw [dvd_iff]
  intro i
  have e1 : (((rA h g).val - 1) a b).1 i = ((R i g).val - 1) a b := by
    rw [← co_apply, rA_val_eq_mat h hgH, Matrix.sub_apply, map_sub, Matrix.sub_apply]
    congr 1
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [e1]
  rcases i with _ | j
  · exact hV none g hg.2 hgH a b
  by_cases hj : j < J
  · exact hV (some j) g (hU j hj hg.1) hgH a b
  · have h1 := (h.near j g hgH a b).trans (hJ j (not_lt.1 hj)).le
    have h2 := hV none g hg.2 hgH a b
    have e2 : ((R (some j) g).val - 1) a b = ((R (some j) g).val a b - (R none g).val a b) +
        ((R none g).val - 1) a b := by
      simp only [Matrix.sub_apply]; ring
    rw [e2]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

end
end PhiModuleTheory.T.ConvergentRepresentationFamily
end
section

open scoped Topology Matrix Polynomial
open PadicHodge Filter

namespace PhiModuleTheory.T.DeRhamSenConjugation
open PhiModuleTheory.T.ConvergentSequenceRing PhiModuleTheory.T.ConvergentRepresentationFamily
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Subgroup (Γ p)}

theorem rep_congr {ρ ρ' : LRep p n} (hr : IsRepL H ρ) (h : ∀ g ∈ H, ρ' g = ρ g) : IsRepL H ρ' :=
  ⟨hr.1, fun a ha b hb => by rw [h _ (H.mul_mem ha hb), h a ha, h b hb, hr.2.1 a ha b hb],
    hr.2.2.congr fun g hg => by rw [h g hg]⟩

theorem isTauDeRham_of_conj (hD : DeRhamBasisLaws p) {ρ ρ' : LRep p n} (X : GL (Fin n) (Qp p)) (h' : IsRepL H ρ')
    (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) {δ : Γ p} {a b : ℤ} (hd : IsTauDeRham H ρ δ a b) :
    IsTauDeRham H ρ' δ a b := by
  obtain ⟨hr, w, hw, hb⟩ := hd
  refine ⟨h', w, hw, hD.res n H ρ ρ' X 1 δ w hr.1 (fun g hg => ?_) ⟨H, hr⟩ (by rwa [mul_one])⟩
  simpa using h g hg

theorem sen_tr (hS : SenPolynomialLaws p) {ρ ρ' : LRep p n} (X : GL (Fin n) (Qp p)) (hr : IsRepL H ρ)
    (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) {δ : Γ p} {P : (Qp p)[X]} (hd : IsSen ρ δ P) :
    IsSen ρ' δ P :=
  hS.res n H ρ ρ' X 1 δ P hr.1 (fun g hg => by simpa using h g hg) ⟨H, hr⟩ (by rwa [mul_one])

theorem core {L : Option ℕ → PadicCoeffField p} {R : Option ℕ → LRep p n} {e : ℕ → ℝ} (hA : ClA p) (hD : DeRhamBasisLaws p)
    (hS : SenPolynomialLaws p) (δ : Γ p) (hop : IsOpen (H : Set (Γ p)))
    (hf : ∀ i, FiniteDimensional ℚ_[p] (L i)) (hle : ∀ i, L none ≤ L i)
    (hδ : ∀ a : Qp p, (∀ g ∈ H, g a = a) → δ a ∈ L none) (h : IsUniformlyConvergentRepFamily H L R e) :
    (∀ a b, (∀ j, IsTauDeRham H (R (some j)) δ a b) → IsTauDeRham H (R none) δ a b) ∧
    ∀ (P : (Qp p)[X]) (Q : ℕ → (Qp p)[X]), IsSen (R none) δ P →
      (∀ j, IsSen (R (some j)) δ (Q j)) →
      ∀ i, Tendsto (fun j => (Q j).coeff i) atTop (𝓝 (P.coeff i)) := by
  obtain ⟨h1, k, s, h2⟩ := hA n H (L none) δ (fam L) (cst L hle) (rA h) hop (hf none) hδ
    (coef L hf) (hom_of_isUniformlyConvergentRepFamily h) (cts_rA h)
  have hsp : ∀ i, IsRepL H (spc (ev L i) (rA h)) := fun i =>
    rep_congr (h.rep i) fun g hg => spc_ev_rA h hg i
  have hto : ∀ i, ∀ g ∈ H, spc (ev L i) (rA h) g = 1 * R i g * 1⁻¹ := fun i g hg => by
    rw [spc_ev_rA h hg]; simp
  have hfr : ∀ i, ∀ g ∈ H, R i g = 1 * spc (ev L i) (rA h) g * 1⁻¹ := fun i g hg => by
    rw [spc_ev_rA h hg]; simp
  constructor
  · intro a b hj
    obtain ⟨S, hS'⟩ := h1 a b
    have hz : ∀ j, ∀ s ∈ S, ev L (some j) s = 0 := fun j =>
      (hS' _ (hle (some j)) (ev L (some j)) (hf _) (ev_cst L hle _)).1
        (isTauDeRham_of_conj hD 1 (hsp _) (hto _) (hj j))
    have hn : ∀ s ∈ S, ev L none s = 0 := fun s hs => by
      have e1 : (fun j => s.1 (some j)) = fun _ => 0 := funext fun j =>
        congrArg Subtype.val (hz j s hs)
      have e2 := s.2.2
      rw [e1] at e2
      exact Subtype.ext (tendsto_nhds_unique e2 tendsto_const_nhds)
    exact isTauDeRham_of_conj hD 1 (h.rep none) (hfr none)
      ((hS' _ (hle none) (ev L none) (hf _) (ev_cst L hle none)).2 hn)
  · intro P Q hP hQ i
    have hPs := h2 _ (hle none) (ev L none) (hf _) (ev_cst L hle none) P
      (sen_tr hS 1 (h.rep none) (hto none) hP) i
    have hQs := fun j => h2 _ (hle (some j)) (ev L (some j)) (hf _) (ev_cst L hle _) (Q j)
      (sen_tr hS 1 (h.rep _) (hto _) (hQ j)) i
    have hn : ((p : Qp p) ^ k) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have t := (s i).2.2.const_mul ((p : Qp p) ^ k)⁻¹
    have e1 : (fun j => ((p : Qp p) ^ k)⁻¹ * (s i).1 (some j)) = fun j => (Q j).coeff i :=
      funext fun j => by
        rw [← ev_apply, ← hQs j, inv_mul_cancel_left₀ hn]
    rw [e1, ← ev_apply, ← hPs, inv_mul_cancel_left₀ hn] at t
    exact t

end
end PhiModuleTheory.T.DeRhamSenConjugation
end
section

open scoped Topology Matrix Polynomial
open PadicHodge Filter

namespace PhiModuleTheory.T.PointLimitFixedField
open PhiModuleTheory.T.ConvergentRepresentationFamily PhiModuleTheory.T.DeRhamSenConjugation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def nm (X : Matrix (Fin n) (Fin n) (Qp p)) : ℝ := ∑ a, ∑ c, ‖X a c‖

theorem matrixNorm_nonneg₂ (X : Matrix (Fin n) (Fin n) (Qp p)) : 0 ≤ nm X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem row_le (X : Matrix (Fin n) (Fin n) (Qp p)) (a : Fin n) : ∑ c, ‖X a c‖ ≤ nm X :=
  Finset.single_le_sum (f := fun a => ∑ c, ‖X a c‖)
    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)

theorem col_le (X : Matrix (Fin n) (Fin n) (Qp p)) (b : Fin n) : ∑ d, ‖X d b‖ ≤ nm X :=
  Finset.sum_le_sum fun d _ => Finset.single_le_sum (f := fun c => ‖X d c‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ b)

theorem conj_le (X Y D : Matrix (Fin n) (Fin n) (Qp p)) (k : ℝ) (hD : ∀ a b, ‖D a b‖ ≤ k)
    (a b : Fin n) : ‖(X * D * Y) a b‖ ≤ nm X * nm Y * |k| := by
  have h1 : ∀ d, ‖(X * D) a d‖ ≤ nm X * |k| := fun d => by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ c, ‖X a c * D c d‖ ≤ ∑ c, ‖X a c‖ * |k| := Finset.sum_le_sum fun c _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left ((hD c _).trans (le_abs_self k)) (norm_nonneg _)
      _ = (∑ c, ‖X a c‖) * |k| := (Finset.sum_mul _ _ _).symm
      _ ≤ nm X * |k| := mul_le_mul_of_nonneg_right (row_le X a) (abs_nonneg k)
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have h2 : ∑ d, ‖(X * D) a d * Y d b‖ ≤ ∑ d, nm X * |k| * ‖Y d b‖ :=
    Finset.sum_le_sum fun d _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h1 d) (norm_nonneg _)
  refine h2.trans ?_
  rw [← Finset.mul_sum]
  have h3 := mul_le_mul_of_nonneg_left (col_le Y b)
    (mul_nonneg (matrixNorm_nonneg₂ X) (abs_nonneg k))
  linarith

theorem fix_fld (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) (δ : Γ p) :
    ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ a : Qp p, (∀ g ∈ H, g a = a) → δ a ∈ E := by
  obtain ⟨K, fd, hK⟩ := (PadicHodge.trans p).fixed H hH
  have : IsGalois ℚ_[p] (Qp p) := IsAlgClosure.isGalois _ _
  refine ⟨K.map δ.toAlgHom, IntermediateField.finiteDimensional_map _, fun a ha => ?_⟩
  have h : a ∈ K := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
    intro g hg
    exact ha g (hK ▸ hg)
  exact ⟨a, h, rfl⟩

theorem conj_rep {H : Subgroup (Γ p)} (X : GL (Fin n) (Qp p)) {σ : LRep p n} (h : IsRepL H σ) :
    IsRepL H fun g => X * σ g * X⁻¹ := by
  refine ⟨h.1, fun a ha b hb => ?_, ?_⟩
  · simp only [h.2.1 a ha b hb]
    group
  · have : (fun g => ((X * σ g * X⁻¹ : GL (Fin n) (Qp p))).val) =
        fun g => X.val * (σ g).val * (X⁻¹).val := by
      funext g
      rw [Units.val_mul, Units.val_mul]
    simp only [this]
    have hm : Continuous fun M : Matrix (Fin n) (Fin n) (Qp p) => X.val * M * (X⁻¹).val :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact hm.comp_continuousOn h.2.2

end
end PhiModuleTheory.T.PointLimitFixedField

namespace PhiModuleTheory.T
open PhiModuleTheory.T.PointLimitFixedField PhiModuleTheory.T.ConvergentRepresentationFamily PhiModuleTheory.T.DeRhamSenConjugation

theorem clP (p : ℕ) [Fact p.Prime] : ClA p → DeRhamBasisLaws p → SenPolynomialLaws p → LimitsOfPointsProperty p := by
  intro hA hD hS n H ρ r ε δ hρ hr hε hn
  obtain ⟨X, hX⟩ := (PadicHodge.trans p).lat n H ρ hρ
  let cj : LRep p n → LRep p n := fun σ g => X * σ g * X⁻¹
  have hcj : ∀ σ, IsRepL H σ → IsRepL H (cj σ) := fun σ h => conj_rep X h
  let e : ℕ → ℝ := fun j => nm X.val * nm (X⁻¹).val * |ε j|
  have he : Tendsto e atTop (𝓝 0) := by
    have := hε.abs.const_mul (nm X.val * nm (X⁻¹).val)
    rw [abs_zero, mul_zero] at this
    exact this
  have near : ∀ j, ∀ g ∈ H, ∀ a b, ‖(cj (r j) g).val a b - (cj ρ g).val a b‖ ≤ e j := by
    intro j g hg a b
    have e1 : (cj (r j) g).val a b - (cj ρ g).val a b =
        (X.val * ((r j g).val - (ρ g).val) * (X⁻¹).val) a b := by
      simp only [cj, Units.val_mul, mul_sub, sub_mul, Matrix.sub_apply]
    rw [e1]
    exact conj_le _ _ _ _ (fun c d => hn j g hg c d) a b
  obtain ⟨j0, hj0⟩ := eventually_atTop.1 ((tendsto_order.1 he).2 1 one_pos)
  have hint : ∀ j ≥ j0, IsIntegralRepOn H (cj (r j)) := fun j hj g hg a b => by
    have e1 : (cj (r j) g).val a b =
        ((cj (r j) g).val a b - (cj ρ g).val a b) + (cj ρ g).val a b := by ring
    rw [e1]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((near j g hg a b).trans (hj0 j hj).le) (hX g hg a b))
  obtain ⟨E₀, fd0, h0⟩ := fix_fld H hρ.1 δ
  obtain ⟨E, w, hE, fdE, hw⟩ := (PadicHodge.trans p).fld n H (cj ρ) (hcj ρ hρ) hX E₀ fd0
  have hF : ∀ j, ∃ (F : PadicCoeffField p) (v : Γ p → GL (Fin n) (OE F)), E ≤ F ∧ FiniteDimensional ℚ_[p] F ∧
      ∀ g ∈ H, toL v g = cj (r (j + j0)) g := fun j =>
    (PadicHodge.trans p).fld n H _ (hcj _ (hr _)) (hint _ (Nat.le_add_left _ _)) E fdE
  choose F v hEF fdF hv using hF
  let L : Option ℕ → PadicCoeffField p := fun i => i.elim E F
  let R : Option ℕ → LRep p n := fun i => i.elim (cj ρ) fun j => cj (r (j + j0))
  have hy : IsUniformlyConvergentRepFamily H L R fun j => e (j + j0) := by
    refine ⟨?_, ?_, (tendsto_add_atTop_iff_nat j0).2 he, fun j g hg a b => near _ g hg a b⟩
    · rintro (_ | j)
      · exact hcj _ hρ
      · exact hcj _ (hr _)
    · rintro (_ | j) g hg a b
      · change (cj ρ g).val a b ∈ OE E
        rw [← hw g hg]
        exact ((w g).val a b).2
      · change (cj (r (j + j0)) g).val a b ∈ OE (F j)
        rw [← hv j g hg]
        exact ((v j g).val a b).2
  have hc := core (L := L) (R := R) hA hD hS δ hρ.1
    (by rintro (_ | j); exacts [fdE, fdF j])
    (by rintro (_ | j); exacts [le_rfl, hEF j]) (fun a ha => hE (h0 a ha)) hy
  have back : ∀ g ∈ H, ρ g = X⁻¹ * cj ρ g * X⁻¹⁻¹ := fun g _ => by
    simp only [cj]
    group
  refine ⟨fun a b hd => ?_, fun P Q hP hQ i => ?_⟩
  · exact isTauDeRham_of_conj hD X⁻¹ hρ back
      (hc.1 a b fun j => isTauDeRham_of_conj hD X (hcj _ (hr _)) (fun g _ => rfl) (hd (j + j0)))
  · exact (tendsto_add_atTop_iff_nat j0).1 (hc.2 P (fun j => Q (j + j0))
      (sen_tr hS X hρ (fun g _ => rfl) hP)
      (fun j => sen_tr hS X (hr _) (fun g _ => rfl) (hQ (j + j0))) i)

end PhiModuleTheory.T
end
