import Gln.Results.Clauses.AutomorphicForms.NewformSatoTate.HeckeLaw

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter FontaineMazurTheory.SatoTate Matrix
open GeneralLinearForms.MainStatements₂ (AllFieldsComplements ComplexUnitaryGroup₂ unitaryMatrixEigenvalues CuspidalRep expImaginaryMul₂)
open GeneralLinearForms.MainStatements₂.Sato2

namespace MainClauses.ArithmeticGeometry.Joint
open Law Law.Forms

variable {K : Type} [Field K] [NumberField K]

theorem twist_zero (a : RamanujanSelberg.Pl K → Multiset ℂ) : twist a 0 = a := funext fun v => by simp [twist, expImaginaryMul₂]

theorem eig_spec {n : ℕ} (U : ComplexUnitaryGroup₂ n) : (unitaryMatrixEigenvalues U).card = n ∧ (unitaryMatrixEigenvalues U).sum = U.val.trace ∧ (unitaryMatrixEigenvalues U).prod = U.val.det ∧ ‖U.val.det‖ = 1 :=
  ⟨IsAlgClosed.card_roots_eq_natDegree.trans (Indep.degree_eq _), (trace_eq_sum_roots_charpoly _).symm, (det_eq_prod_roots_charpoly _).symm,
    CStarRing.norm_of_mem_unitary (det_of_mem_unitary U.2)⟩

theorem roots_spec (M : AllFieldsComplements) (π : CuspidalRep K) : ∀ᶠ v in cofinite, (π.roots v).card = π.n ∧ ‖(π.roots v).prod‖ = 1 := by
  obtain ⟨t, Γ, -, ⟨-, g, root, -⟩, -⟩ := (M.fields K).sato.law Unit fun _ => π
  refine root.mono fun v m => ?_
  obtain ⟨c, -, p, n⟩ := eig_spec ((g v).val ())
  replace m : _ = twist π.roots (t ()) v := m ()
  rw [← p, m, twist, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', norm_mul, norm_pow, expImaginaryMul₂,
    Complex.norm_exp_ofReal_mul_I, one_pow, one_mul] at n
  rw [m, twist, Multiset.card_map] at c
  exact ⟨c, n⟩

theorem character (M : AllFieldsComplements) {η : CuspidalRep K} (one : η.n = 1) : ∀ᶠ v in cofinite, ∃ z : ℂ, ‖z‖ = 1 ∧ η.roots v = {z} := (roots_spec M η).mono fun v m => by
  obtain ⟨z, e⟩ := Multiset.card_eq_one.1 (m.1.trans one)
  exact ⟨z, by simpa [e] using m.2, e⟩

theorem of_isTwist (M : AllFieldsComplements) {π π' η : CuspidalRep K} (h : IsTwist π π' η) : ∀ᶠ v in cofinite, ∃ z : ℂ, ‖z‖ = 1 ∧ η.roots v = {z} ∧
    (π.roots v).sum = z * (π'.roots v).sum ∧ (π.roots v).prod = z ^ π'.n * (π'.roots v).prod := by
  filter_upwards [character M h.1, h.2, roots_spec M π'] with v ⟨z, n, e⟩ t c
  rw [e, GeneralLinearForms.SatakeSystemBackground.ten, Multiset.singleton_bind] at t
  refine ⟨z, n, e, ?_, ?_⟩
  · rw [t, Multiset.sum_map_mul_left (f := fun x => x), Multiset.map_id']
  · rw [t, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', c.1]

theorem mean_det (M : AllFieldsComplements) (η : CuspidalRep K) (fin : FiniteDet η.roots) (ne : ∃ᶠ v in cofinite, (η.roots v).prod ≠ 1) : HasNaturalMean (fun v => (η.roots v).prod) 0 := by
  obtain ⟨t, Γ, ht, ⟨_, g, root, law⟩, -⟩ := (M.fields K).sato.law Unit fun _ => η
  let T : Γ →* Matrix (Fin η.n) (Fin η.n) ℂ := (Submonoid.subtype _).comp ((Pi.evalMonoidHom (fun _ : Unit => ComplexUnitaryGroup₂ η.n) ()).comp Γ.subtype)
  have hT : Continuous T := continuous_subtype_val.comp ((continuous_apply ()).comp continuous_subtype_val)
  have val : ∀ᶠ v in cofinite, (T (g v)).det = (η.roots v).prod := root.mono fun v m => by
    have : _ = twist η.roots (t ()) v := m ()
    rw [ht () fin, twist_zero] at this
    rw [← this, (eig_spec _).2.2.1]
    rfl
  obtain ⟨ν, _, _⟩ := Indep.exists_haar Γ
  obtain ⟨v, n, e⟩ := (ne.and_eventually val).exists
  have z := integral_mul_left_eq_self (μ := ν) (fun y => (T y).det) (g v)
  simp only [map_mul, det_mul, integral_const_mul, e] at z
  have := (mean_trace_det ν law T hT Prod.snd continuous_snd).congr val
  rwa [(mul_left_eq_self₀.1 z).resolve_left n] at this

open Classical in
theorem dihedral_lacunary (M : AllFieldsComplements) (π : CuspidalRep K) : Dihedral π → Lacunary π.roots := fun ⟨η, ne, tw⟩ d => by
  have t := of_isTwist M tw
  have fin : FiniteDet η.roots := ⟨π.n, π.pos, (t.and (roots_spec M π)).mono fun v ⟨⟨z, _, e, _, p⟩, _, n⟩ => by
    rw [e, Multiset.prod_singleton]
    exact mul_right_cancel₀ (norm_ne_zero_iff.1 (n.trans_ne one_ne_zero)) (p.symm.trans (one_mul _).symm)⟩
  have z := mean_det M η fin ((ne.and_eventually t).mono fun v ⟨n, z, _, e, _⟩ => by simpa [e] using n)
  have := re_nonneg ((((hasMean_iff.1 d).const_mul 2).add z).add (.const (-1))) (t.mono fun v ⟨z, n, e, s, _⟩ => ?_)
  · norm_num at this
  · by_cases b : (π.roots v).sum = 0
    · have := (abs_le.1 ((Complex.abs_re_le_norm z).trans n.le)).1
      simp [b, e]
      linarith
    · simp [b, e, mul_right_cancel₀ b (s.symm.trans (one_mul _).symm)]

end MainClauses.ArithmeticGeometry.Joint
