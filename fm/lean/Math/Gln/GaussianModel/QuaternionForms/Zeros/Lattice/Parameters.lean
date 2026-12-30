import Gln.GaussianModel.QuaternionForms.Zeros.Lattice.Quotient
import Gln.GaussianModel.QuaternionForms.Zeros.Lattice.Divisibility

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology Resultant
open scoped ENNReal NNReal PowerSeries

variable {k A B B' R ι κ : Type} [OpField k] [NRing A] [NRing B] [NRing B'] [NRing R] [Fintype ι] [Fintype κ] {n m : ℝ≥0}
  {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ}

namespace Resultant
open PowerSeries
variable {f f' : k⟦X⟧}

theorem corank_eq {e : κ → k} {β} (h : Division f e β) : Rk.along (C (R := k)) ⊤ (img f) = (∑ i, ‖e i‖₊ : ℝ≥0) := by
  have := colen_eq_sum Rk (C := C) (a := fun _ : Unit => f) (t := ∅) (by simpa using h.1) (by simp)
  simp only [colen, union_empty, imgs_range_eq_iSup_img, imgs_insert_eq_img_sup] at this
  simpa [rank_one_sub (h.idem _), enorm_eq_nnnorm] using! this

theorem variable_division (h : IsVariable n f) : ∃ (m : ℕ) (e : Fin (m + 1) → k) (β : _), Division f e β ∧ ∑ i, ‖e i‖₊ = n := by
  obtain ⟨m, d⟩ := h.dvd
  obtain ⟨e, -, -, D⟩ := exists_division (z := ()) (d.trans (pow_dvd_pow _ m.le_succ)) apart_unit
  exact ⟨m, e, _, D, ENNReal.coe_injective ((corank_eq D).symm.trans h.corank)⟩

theorem variable_smul (h : IsVariable n f) (g : 𝔖) : IsVariable n (g • f) := by
  obtain ⟨_, e, β, D, s⟩ := variable_division h
  refine ⟨h.dvd.imp fun _ d => ?_, h.nilpotent.imp fun _ d => ?_,
    (corank_eq (D.map_of_dvd (MulSemiringAction.toRingHom 𝔖 k g) h.dvd.choose_spec)).trans ?_⟩
  iterate 2 simpa using map_dvd (MulSemiringAction.toRingHom 𝔖 _ g) d
  rw [← s]; congr 2; ext; simp

theorem variable_mul (h : IsVariable n f) (h' : IsVariable m f') (c : Commute f f') : IsVariable (n + m) (f * f') := by
  obtain ⟨_, e, β, D, rfl⟩ := variable_division h
  obtain ⟨_, e', β', D', rfl⟩ := variable_division h'
  obtain ⟨a, d⟩ := h.dvd; obtain ⟨b, d'⟩ := h'.dvd
  refine ⟨⟨b + a, (mul_dvd_mul_left f d').trans ?_⟩, h.nilpotent.imp fun _ d => c.mul_pow _ ▸ d.mul_right _, by simp [corank_eq (D.times D')]⟩
  rw [commute_X_pow, pow_add]; exact mul_dvd_mul_left _ d

theorem variable_pos (h : IsVariable n f) : 0 < n := pos_iff_ne_zero.2 fun o => by
  obtain ⟨_, e, β, D, rfl⟩ := variable_division h
  have z (i) : β i = 0 := by rw [← D.mul]; simp_all
  obtain ⟨_, d⟩ := D.span 1
  obtain ⟨m, x⟩ := h.nilpotent
  obtain ⟨c, u⟩ : f ∣ 1 := by simpa [z, mem_img] using d
  exact ((IsUnit.of_mul_eq_one (a := constantCoeff f) (constantCoeff c) (by rw [← map_mul, ← u, map_one])).pow m).ne_zero (by simpa using X_dvd_iff.1 x)

variable {ρ : Act A k⟦X⟧} {t : Pt A → ℝ≥0∞} {a b : A}

theorem param_variable (h : IsParam ρ t n a) (p : a ⫫ ρ) : IsVariable n (ρ a) := by
  obtain ⟨g, q, s⟩ := h.isVariable
  obtain ⟨j, e, f⟩ := p.exists_glue (g := g) (h := 1) (by simpa)
  simpa [← e, Act.smul_eq_iff.1 (f.trans (one_smul ..))] using variable_smul s j⁻¹

theorem param_smul (h : IsParam ρ t n a) (g : 𝔖) : IsParam ρ t n (g • a) :=
  let ⟨j, s⟩ := h.isVariable
  ⟨⟨j * g⁻¹, by simpa [mul_smul] using s⟩, by simpa using h.len⟩

theorem param_mul (h : IsParam ρ t n a) (k : IsParam ρ t m b) (p : a ⫫ b) : IsParam ρ t (n + m) (a * b) := by
  obtain ⟨g, q⟩ := exists_apart_copy (a, b) ρ
  obtain ⟨q, r⟩ := prod_apart.1 q
  refine ⟨⟨g, ?_⟩, by simp [h.len, k.len, add_mul]⟩
  rw [smul_mul', map_mul]
  exact ⟨mul_apart q r, variable_mul (param_variable (param_smul h g) q) (param_variable (param_smul k g) r) ((p.smul g).comm.map ρ)⟩

def IsVar (n : ℝ≥0) (f : B⟦X⟧) : Prop := ∃ (k : Type) (_ : OpField k) (c : k →ᵣ B) (f₀ : k⟦X⟧), IsVariable n f₀ ∧ c.series f₀ = f

namespace IsVar
variable {f : B⟦X⟧}

theorem smul (g : 𝔖) : IsVar n f → IsVar n (g • f) := fun ⟨k, _, c, _, h, e⟩ => ⟨k, _, c, _, variable_smul h g, by simp [e]⟩
theorem map (φ : B →ᵣ B') : IsVar n f → IsVar n (φ.series f) := fun ⟨k, _, c, _, h, e⟩ => ⟨k, _, φ.comp c, _, h, by simp [← e]⟩
theorem dvd : IsVar n f → ∃ m, f ∣ X ^ m := fun ⟨_, _, c, _, h, e⟩ => h.dvd.imp fun _ d => by simpa [e] using map_dvd c.series d
theorem nilpotent : IsVar n f → ∃ m, X ∣ f ^ m := fun ⟨_, _, c, _, h, e⟩ => h.nilpotent.imp fun _ d => by simpa [e] using map_dvd c.series d

end IsVar

theorem exists_basis {f : ι → B⟦X⟧} {n : ι → ℝ≥0} (h : ∀ i, IsVar (n i) (f i)) (p : Pairwise fun i j => f i ⫫ f j) (q : ∀ i, f i ⫫ z) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (e : κ → B) (β : _), IsWeierstrass (fun i => Series.inVar i (f i)) e β ∧
      (∀ j, e j ⫫ z ∧ β j ⫫ z) ∧ ∀ (E : Type) [VField E] (φ : B →ᵣ 𝒪 E), ∑ j, ‖(φ (e j) : E)‖ = ∏ i, n i := by
  classical
  have d (i) := (h i).dvd
  choose k _ c f₀ h ef using h
  choose m e₀ β₀ D s using fun i => variable_division (h i)
  obtain ⟨w, D, p, q⟩ := exists_witnesses (β := fun i => (Fin (m i + 1) → B) × (Fin (m i + 1) → B⟦X⟧))
    (P := fun i w => Division (f i) w.1 w.2 ∧ ∀ (E : Type) [VField E] (φ : B →ᵣ 𝒪 E), ∑ j, ‖(φ (w.1 j) : E)‖ = n i) p q
    (fun i => ⟨(_, _), ef i ▸ (D i).map_of_dvd (c i).toRingHom (h i).dvd.choose_spec, fun E _ φ => by
      simp [← s, ← (φ.comp (c i)).rank_coe_map, -NHom.rank_coe_map]⟩)
    fun i g w e D => ⟨e ▸ D.1.map_of_dvd (MulSemiringAction.toRingHom 𝔖 B g) (d i).choose_spec, by simpa using D.2⟩
  refine ⟨_, _, inferInstance, _, _, isWeierstrass_inVar (fun i => (D i).1) d p, fun j => ⟨orderedProd₂_apart fun i => (prod_apart.1 (q i)).1.apply _,
    orderedProd₂_apart fun i => Series.inVar_apart ((prod_apart.1 (q i)).2.apply _)⟩, fun E _ φ => ?_⟩
  simp only [NNReal.coe_prod, ← (D _).2 E φ, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun j _ => (congrArg norm (map_lprod ((𝒪.incl E).comp φ) _)).trans (rank_orderedProd₂ fun a b n => ?_)
  have := ((apart_prod.1 (apart_prod.1 ((prod_apart.1 (prod_apart.1 (p n)).2).1.apply (j a))).2).1.symm.apply (j b)).symm
  beta_reduce; apart

end Resultant

namespace Variety
variable {Z : Variety B R ι} {i j : ι} {a b ξ : R} {N : ℕ}

theorem Param.len_eq (h : Z.Param i n ξ) (x : Pt R) : x.len ξ = n * Z.depth i x := let ⟨_, p, e⟩ := h; e ▸ p.len (x.comap _)
theorem Param.pos (h : Z.Param i n ξ) : 0 < n := let ⟨_, ⟨⟨_, _, p⟩, _⟩, _⟩ := h; variable_pos p
theorem Param.smul (h : Z.Param i n ξ) (g : 𝔖) : Z.Param i n (g • ξ) := let ⟨_, p, e⟩ := h; ⟨_, param_smul p g, by simp [e]⟩

theorem Param.exists_apart (h : Z.Param i n ξ) (p : ξ ⫫ z) : ∃ a, (IsParam (Z.line i).act (Z.line i).depth n a ∧ Z.incl i a = ξ) ∧ a ⫫ z :=
  p.exists_fresh h fun g e _ q => ⟨param_smul q.1 g, by simp [q.2, e]⟩

theorem Param.mul (h : Z.Param i n a) (k : Z.Param i m b) (p : a ⫫ b) : Z.Param i (n + m) (a * b) := by
  obtain ⟨a, ⟨s, rfl⟩, q⟩ := h.exists_apart p
  obtain ⟨b, ⟨t, rfl⟩, r⟩ := k.exists_apart q.symm
  exact ⟨_, param_mul s t r.symm, map_mul ..⟩

theorem Param.isPow (h : Z.Param i n ξ) (p : IsPow ξ N a) (q : N ≠ 0) : Z.Param i (N * n) a := by
  induction p with
  | zero => simp at q
  | @succ N b g p r I =>
    obtain rfl | o := eq_or_ne N 0
    · simpa [IsPow.zero_iff.1 p] using h.smul g
    · simpa [add_mul] using (I o).mul (h.smul g) r

variable (Z i) in
theorem exists_params : ∃ (ξ : ℕ → R) (n : ℕ → ℝ≥0), Tendsto n atTop (𝓝 1) ∧ ∀ j, Z.Param i (n j) (ξ j) ∧
    (∀ y, Z.Divides y (ξ j) (ξ (j + 1))) ∧ ∀ x : Pt R, Precedes (x (ξ j)) (x (ξ (j + 1))) := by
  obtain ⟨ξ, n, t, h⟩ := (Z.line i).exists_divisor
  choose h p q d s using h
  refine ⟨fun j => Z.incl i (ξ j), n, t, fun j => ⟨⟨_, h j, rfl⟩, fun y => ?_, fun x => by simpa [Precedes] using s j (x.comap (Z.incl i))⟩⟩
  obtain ⟨g, z, -, e⟩ := Z.act_incl
  obtain ⟨k, f, r⟩ := (((p j).prod (p (j + 1))).smul (g i)).exists_away (z, Z.act)
  simp only [Prod.smul_mk, prod_apart, apart_prod] at r; casesm* _ ∧ _
  have := ((q j).smul (g i)).smul k
  use k * g i, k * g i; simp only [mul_smul, ← map_smul]
  refine ⟨by apart, by apart, by apart, fun E _ φ _ => Nearly.of_dvd (map_dvd _ ?_)⟩
  rw [e _ _ ‹_›, e _ _ ‹_›]
  simp only [Act.smul_eq_iff.1 f, Act.smul_apply_smul]; simp only [smul_smul]
  exact map_dvd _ (map_dvd _ (map_dvd (MulSemiringAction.toRingHom 𝔖 _ (k * g i)) (d j)))

theorem Param.exists_isVar (h : Z.Param i n ξ) (p : ξ ⫫ Z.act) : ∃ f, IsVar n f ∧ Z.act ξ = Series.inVar i f := by
  obtain ⟨g, z, -, e⟩ := Z.act_incl
  obtain ⟨k, f, r⟩ := p.exists_away (z, g i • (Z.line i).act)
  obtain ⟨a, ⟨h, c⟩, r⟩ := (h.smul k).exists_apart r
  rw [apart_prod] at r
  refine ⟨_, .smul k⁻¹ ⟨_, _, Z.const i, _, variable_smul (param_variable (param_smul h _) (inv_apart_iff.2 r.2)) (g i), rfl⟩, ?_⟩
  rw [← Series.copy_inVar, ← Act.smul_apply, ← e i a r.1, c, Act.smul_eq_iff.1 f, inv_smul_smul]

theorem Param.act_apart (h : Z.Param i n a) (k : Z.Param j m b) (o : i ≠ j) (p : a ⫫ b) (q : a ⫫ Z.act) (r : b ⫫ Z.act) : Z.act a ⫫ Z.act b := by
  obtain ⟨g, z, s, e⟩ := Z.act_incl
  obtain ⟨l, f, r⟩ := (q.prod r).exists_away (z, g i • (Z.line i).act, g j • (Z.line j).act)
  obtain ⟨q, r⟩ := prod_apart.1 r
  obtain ⟨a', ⟨-, c⟩, t⟩ := (h.smul l).exists_apart (apart_prod.2 ⟨p.smul l, q⟩)
  obtain ⟨b', ⟨-, d⟩, u⟩ := (k.smul l).exists_apart (apart_prod.2 ⟨(apart_prod.1 t).1.symm, r⟩)
  simp only [apart_prod] at t u; casesm* _ ∧ _
  have := s o
  rw [← smul_apart_smul (g := l), ← Act.smul_eq_iff.1 f, ← Act.smul_eq_iff.1 f, ← c, ← d, e _ _ ‹_›, e _ _ ‹_›]
  apart

theorem exists_vars (l : κ ↪ ι) {S : B → Prop} (inv : ∀ (g : 𝔖) ϖ, S ϖ → S (g • ϖ)) {a : κ → R} {n : κ → ℝ≥0}
    (h : ∀ i, ∃ ξ ϖ c, Z.Param (l i) (n i) ξ ∧ S ϖ ∧ a i = ξ + Z.alg ϖ * c) (p : Pairwise fun i j => a i ⫫ a j) (q : ∀ i, a i ⫫ (Z.act, z)) :
    ∃ (f : κ → B⟦X⟧) (ϖ : κ → B), (Pairwise fun i j => f i ⫫ f j) ∧ ∀ i, IsVar (n i) (f i) ∧ S (ϖ i) ∧ ϖ i ⫫ z ∧
      .C (ϖ i) ∣ Z.act (a i) - Series.inVar (l i) (f i) ∧ ∃ ξ, Z.Param (l i) (n i) ξ ∧ ξ ⫫ (Z.act, z) ∧ Z.act ξ = Series.inVar (l i) (f i) := by
  obtain ⟨w, h, p, q⟩ := exists_witnesses (β := fun _ => R × B) (P := fun i w => Z.Param (l i) (n i) w.1 ∧ S w.2 ∧ Z.alg w.2 ∣ a i - w.1) p q
    (fun i => let ⟨ξ, ϖ, c, r, s, e⟩ := h i; ⟨(ξ, ϖ), r, s, by simp [e]⟩)
    fun i g w e r => ⟨r.1.smul g, inv g _ r.2.1, by simpa [e, smul_sub] using map_dvd (MulSemiringAction.toRingHom 𝔖 _ g) r.2.2⟩
  have r (i) := apart_prod.1 (prod_apart.1 (q i)).1
  have s (i) := apart_prod.1 (prod_apart.1 (q i)).2
  choose f k e using fun i => (h i).1.exists_isVar (r i).1
  refine ⟨f, fun i => (w i).2, fun i j o => ?_, fun i => ⟨k i, (h i).2.1, (s i).2, ?_, _, (h i).1, apart_prod.2 (r i), e i⟩⟩
  · have := (h i).1.act_apart (h j).1 (l.injective.ne o) (apart_prod.1 (apart_prod.1 (prod_apart.1 (prod_apart.1 (p o)).2).1).2).1 (r i).1 (r j).1
    rw [e, e] at this
    exact (NHom.apart_iff (φ := Series.inVarHom (l i)) (Series.rename_injective _)).1
      ((NHom.apart_iff (φ := Series.inVarHom (l j)) (Series.rename_injective _)).1 this.symm).symm
  · simpa [e, Z.act_alg (s i).1] using map_dvd Z.act (h i).2.2

end Variety
end QuaternionForms
