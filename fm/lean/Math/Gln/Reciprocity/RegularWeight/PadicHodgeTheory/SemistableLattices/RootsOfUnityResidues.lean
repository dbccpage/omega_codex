import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfWithCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.FrobeniusFlagSummand
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
section

open PadicHodge PadicHodge.O

namespace SemistableCompatibility.RootsOfUnityResidueClasses
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem open_fix {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    ∃ K : PadicCoeffField p, FiniteDimensional ℚ_[p] K ∧ K.fixingSubgroup ≤ H := by
  obtain ⟨K, hK, h⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (Qp p) (H : Set (Γ p))).1
    (hH.mem_nhds H.one_mem)
  exact ⟨K, hK, fun g hg => h hg⟩

theorem ex_root (m : ℕ) (hm : 0 < m) : ∃ η : Qp p, IsPrimitiveRoot η m := by
  have : NeZero (m : Qp p) := ⟨by exact_mod_cast hm.ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) m

theorem norm_root {η : Qp p} {m : ℕ} (hη : IsPrimitiveRoot η m) (hm : 0 < m) : ‖η‖ = 1 := by
  have := congrArg norm hη.pow_eq_one
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 this

def adjoinElement (E : PadicCoeffField p) (η : Qp p) : PadicCoeffField p := E ⊔ IntermediateField.adjoin ℚ_[p] {η}

theorem E1_fin (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {η : Qp p} {m : ℕ} (hη : IsPrimitiveRoot η m)
    (hm : 0 < m) : FiniteDimensional ℚ_[p] (adjoinElement E η) := by
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {η}) :=
    IntermediateField.adjoin.finiteDimensional (hη.isIntegral hm).tower_top
  exact IntermediateField.finiteDimensional_sup _ _

theorem le_E1 (E : PadicCoeffField p) (η : Qp p) : E ≤ adjoinElement E η := le_sup_left
theorem mem_E1 (E : PadicCoeffField p) (η : Qp p) : η ∈ adjoinElement E η :=
  (le_sup_right : IntermediateField.adjoin ℚ_[p] {η} ≤ adjoinElement E η) (IntermediateField.mem_adjoin_simple_self _ _)


section J
variable {E : PadicCoeffField p} {F : ℕ}

theorem ker_same (ψ ψ' : SpecialFibreComponents E) {a : OE E} (h : ψ a = 0) : ψ' a = 0 := by
  by_cases ha : ‖(a : Qp p)‖ < 1
  · exact J_small ψ' ha
  · exact absurd h ((O_unit ha).map ψ).ne_zero

theorem cast_m {F : ℕ} (hF : 0 < F) : ((p ^ F - 1 : ℕ) : Fl p) = -1 := by
  have h1 : 1 ≤ p ^ F := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have : ((p ^ F - 1 : ℕ) : Fl p) + 1 = 0 := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1, Nat.cast_pow, CharP.cast_eq_zero,
      zero_pow hF.ne']
  exact eq_neg_of_add_eq_zero_left this

theorem ne_one (hF : 0 < F) {ω : OE E} (hω : IsPrimitiveRoot (ω : Qp p) (p ^ F - 1)) (ψ : SpecialFibreComponents E) {k : ℕ} (h0 : 0 < k)
    (h1 : k < p ^ F - 1) : ψ ω ^ k ≠ 1 := by
  set m := p ^ F - 1
  set u := ω ^ k
  have hu : u ≠ 1 := fun e => hω.pow_ne_one_of_pos_of_lt h0.ne' h1 (by
    have := congrArg (fun x : OE E => (x : Qp p)) e; simpa [u] using this)
  have hum : u ^ m = 1 := by
    apply Subtype.ext
    simp only [u, SubmonoidClass.coe_pow, OneMemClass.coe_one]
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hs : ∑ i ∈ Finset.range m, u ^ i = 0 := by
    have := geom_sum_mul u m
    rw [hum, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hu)
  have key : (m : OE E) = (1 - u) * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i, u ^ j := by
    rw [Finset.mul_sum]
    simp only [mul_neg_geom_sum, Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, sub_zero]
  have e := congrArg ψ key
  rw [map_natCast, cast_m hF, map_mul, map_sub, map_one, map_pow] at e
  intro h
  rw [h, sub_self, zero_mul] at e
  exact neg_ne_zero.2 one_ne_zero e

theorem m_pos (hF : 0 < F) : 0 < p ^ F - 1 := by
  have : p ≤ p ^ F := Nat.le_self_pow hF.ne' p
  have := (Fact.out : p.Prime).two_le
  omega

theorem pow_p_pow_eq_self_of_isPrimitiveRoot {E : PadicCoeffField p} {ω : OE E} (hω : IsPrimitiveRoot (ω : Qp p) (p ^ F - 1)) :
    ω ^ p ^ F = ω := by
  have h1 : 1 ≤ p ^ F := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have : ω ^ (p ^ F - 1) = 1 := Subtype.ext (by simpa using hω.pow_eq_one)
  calc ω ^ p ^ F = ω ^ (p ^ F - 1) * ω := by rw [← pow_succ, Nat.sub_add_cancel h1]
  _ = ω := by rw [this, one_mul]

theorem root_per (_hF : 0 < F) {ω : OE E} (hω : IsPrimitiveRoot (ω : Qp p) (p ^ F - 1)) (ψ : SpecialFibreComponents E) :
    ψ ω ^ p ^ F = ψ ω := by rw [← map_pow, pow_p_pow_eq_self_of_isPrimitiveRoot hω]

theorem root_ne (hF : 0 < F) {ω : OE E} (hω : IsPrimitiveRoot (ω : Qp p) (p ^ F - 1)) (ψ : SpecialFibreComponents E) :
    ψ ω ≠ 0 := fun h => by
  have := root_per hF hω ψ
  rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at this
  exact absurd this (by
    intro e
    have := congrArg ψ (Subtype.ext (by simpa using hω.pow_eq_one) : ω ^ (p ^ F - 1) = 1)
    rw [map_pow, map_one, h, zero_pow (m_pos hF).ne'] at this
    exact zero_ne_one this)

theorem pow_per {ζ : Fl p} (hζ : ζ ^ p ^ F = ζ) (a q : ℕ) : ζ ^ p ^ (a + F * q) = ζ ^ p ^ a := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show a + F * (q + 1) = a + F * q + F by ring, pow_add, pow_mul, ih, ← pow_mul, mul_comm, pow_mul, hζ]

theorem pow_mod {ζ : Fl p} (hζ : ζ ^ p ^ F = ζ) (a : ℕ) : ζ ^ p ^ a = ζ ^ p ^ (a % F) := by
  conv_lhs => rw [← Nat.mod_add_div a F]
  exact pow_per hζ _ _

theorem conj (hF : 0 < F) {ω : OE E} (hω : IsPrimitiveRoot (ω : Qp p) (p ^ F - 1)) (ψ ψ' : SpecialFibreComponents E) :
    ∃ i < F, ψ' ω = ψ ω ^ p ^ i := by
  set ζ := ψ ω
  have hζ : ζ ^ p ^ F = ζ := root_per hF hω ψ
  set f : ℕ → Polynomial (Fl p) := fun i => Polynomial.X - Polynomial.C (ζ ^ p ^ i)
  set Q : Polynomial (Fl p) := ∏ i ∈ Finset.range F, f i
  have hQ : Q.map (frobenius (Fl p) p) = Q := by
    have e1 : Q.map (frobenius (Fl p) p) = ∏ i ∈ Finset.range F, f (i + 1) := by
      simp only [Q, f, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        frobenius_def, ← pow_mul, ← pow_succ]
    rw [e1]
    apply mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero (ζ ^ p ^ 0))
    have e2 : f F = f 0 := by simp only [f, hζ, pow_zero, pow_one]
    rw [← Finset.prod_range_succ', Finset.prod_range_succ, e2]
  have hc : ∀ n, Q.coeff n ^ p = Q.coeff n := fun n => by
    have := congrArg (fun P : Polynomial (Fl p) => P.coeff n) hQ
    simpa [Polynomial.coeff_map, frobenius_def] using this
  choose z hz using fun n => PadicHodge.fix_dom (hc n)
  set vP : OE E := ∑ n ∈ Finset.range (Q.natDegree + 1), ((z n).val : OE E) * ω ^ n
  have hv : ∀ χ : SpecialFibreComponents E, χ vP = Q.eval (χ ω) := fun χ => by
    simp only [vP, map_sum, map_mul, map_natCast, map_pow]
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← hz n, ZMod.castHom_apply, ZMod.natCast_val]
  have e0 : Q.eval ζ = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.2 hF) (by simp [f])
  have e1 := ker_same ψ ψ' (a := vP) (by rw [hv]; exact e0)
  rw [hv, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at e1
  obtain ⟨i, hi, e⟩ := e1
  exact ⟨i, Finset.mem_range.1 hi, by simpa [f, sub_eq_zero] using e⟩

theorem coprime_m (hF : 0 < F) (x : ℕ) : Nat.Coprime (p ^ x) (p ^ F - 1) := by
  have pp : p.Prime := Fact.out
  refine Nat.Coprime.pow_left x ((Nat.Prime.coprime_iff_not_dvd pp).2 fun h => ?_)
  have h1 : 1 ≤ p ^ F := Nat.one_le_pow _ _ pp.pos
  have h2 : p ∣ p ^ F := dvd_pow_self p hF.ne'
  have := Nat.dvd_sub h2 h
  rw [show p ^ F - (p ^ F - 1) = 1 by omega] at this
  exact pp.one_lt.ne' (Nat.dvd_one.1 this)

theorem prim_pow (hF : 0 < F) {ω : OE E} (hω : IsPrimitiveRoot (ω : Qp p) (p ^ F - 1)) (x : ℕ) :
    IsPrimitiveRoot ((ω ^ p ^ x : OE E) : Qp p) (p ^ F - 1) := by
  rw [SubmonoidClass.coe_pow]; exact hω.pow_of_coprime _ (coprime_m hF x)

theorem inj_aux (hF : 0 < F) {ω : OE E} (hω : IsPrimitiveRoot (ω : Qp p) (p ^ F - 1)) (ψ₀ : SpecialFibreComponents E)
    {x y : ℕ} (hxy : x < y) (hy : y < F) (h : ψ₀ ω ^ p ^ x = ψ₀ ω ^ p ^ y) : False := by
  set u := ψ₀ (ω ^ p ^ x)
  have hu : u = ψ₀ ω ^ p ^ x := map_pow _ _ _
  set d := y - x
  have e : ψ₀ ω ^ p ^ y = u ^ p ^ d := by
    rw [hu, ← pow_mul, ← pow_add, show x + d = y by omega]
  have hp := (Fact.out : p.Prime).two_le
  have h1 : p ≤ p ^ d := Nat.le_self_pow (by omega) p
  have h2 : p ^ d < p ^ F := Nat.pow_lt_pow_right (by omega) (by omega)
  have u0 : u ≠ 0 := by rw [hu]; exact pow_ne_zero _ (root_ne hF hω ψ₀)
  have e2 : u ^ (p ^ d - 1) = 1 := by
    apply mul_right_cancel₀ u0
    rw [← pow_succ, Nat.sub_add_cancel (by omega), ← e, ← h, ← hu, one_mul]
  exact ne_one hF (prim_pow hF hω x) ψ₀ (k := p ^ d - 1) (by omega) (by omega) e2

theorem inj_exp (hF : 0 < F) {ω : OE E} (hω : IsPrimitiveRoot (ω : Qp p) (p ^ F - 1)) (ψ₀ : SpecialFibreComponents E)
    {x y : ℕ} (hx : x < F) (hy : y < F) (h : ψ₀ ω ^ p ^ x = ψ₀ ω ^ p ^ y) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact (inj_aux hF hω ψ₀ hxy hy h).elim
  · exact hxy
  · exact (inj_aux hF hω ψ₀ hxy hx h.symm).elim

def residueMapFrobeniusClass (F : ℕ) (ω : OE E) (ψ₀ ψ : SpecialFibreComponents E) : ZMod F :=
  open Classical in if h : ∃ i, ψ ω = ψ₀ ω ^ p ^ i then (Nat.find h : ZMod F) else 0

theorem cl_spec (hF : 0 < F) {ω : OE E} (hω : IsPrimitiveRoot (ω : Qp p) (p ^ F - 1)) (ψ₀ ψ : SpecialFibreComponents E) :
    ψ ω = ψ₀ ω ^ p ^ (residueMapFrobeniusClass F ω ψ₀ ψ).val := by
  classical
  have h : ∃ i, ψ ω = ψ₀ ω ^ p ^ i := let ⟨i, _, e⟩ := conj hF hω ψ₀ ψ; ⟨i, e⟩
  rw [residueMapFrobeniusClass, dif_pos h, ZMod.val_natCast, ← pow_mod (root_per hF hω ψ₀)]
  exact Nat.find_spec h

theorem cl_uniq (hF : 0 < F) {ω : OE E} (hω : IsPrimitiveRoot (ω : Qp p) (p ^ F - 1)) (ψ₀ ψ : SpecialFibreComponents E)
    (a : ℕ) (h : ψ ω = ψ₀ ω ^ p ^ a) : residueMapFrobeniusClass F ω ψ₀ ψ = a := by
  have : NeZero F := ⟨hF.ne'⟩
  have e := inj_exp hF hω ψ₀ (ZMod.val_lt (residueMapFrobeniusClass F ω ψ₀ ψ)) (Nat.mod_lt a hF)
    (by rw [← cl_spec hF hω ψ₀ ψ, h, ← pow_mod (root_per hF hω ψ₀)])
  rw [← ZMod.natCast_zmod_val (residueMapFrobeniusClass F ω ψ₀ ψ), e, ZMod.natCast_mod]

theorem prevResidueMap_pow_p (ψ : SpecialFibreComponents E) (a : OE E) : frobeniusInvComponent ψ a ^ p = ψ a := by
  show ((frobeniusEquiv (Fl p) p).symm (ψ a)) ^ p = ψ a
  rw [← frobenius_def, ← frobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem cl_prev (hF : 0 < F) {ω : OE E} (hω : IsPrimitiveRoot (ω : Qp p) (p ^ F - 1)) (ψ₀ ψ : SpecialFibreComponents E) :
    residueMapFrobeniusClass F ω ψ₀ (frobeniusInvComponent ψ) = residueMapFrobeniusClass F ω ψ₀ ψ - 1 := by
  have : NeZero F := ⟨hF.ne'⟩
  set k := residueMapFrobeniusClass F ω ψ₀ ψ
  rw [← ZMod.natCast_zmod_val (k - 1)]
  apply cl_uniq hF hω ψ₀ (frobeniusInvComponent ψ) (k - 1).val
  apply (frobeniusEquiv (Fl p) p).injective
  rw [frobeniusEquiv_apply, frobeniusEquiv_apply, frobenius_def, frobenius_def, prevResidueMap_pow_p,
    cl_spec hF hω ψ₀ ψ, ← pow_mul, ← pow_succ, pow_mod (root_per hF hω ψ₀) ((k - 1).val + 1)]
  congr 2
  rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, sub_add_cancel]

def teichmullerRoot (F : ℕ) {E₁ : PadicCoeffField p} (ω₁ : OE E₁) (h' : E₁ ≤ E) (ψ₀ : SpecialFibreComponents E) (k : ZMod F) (x : Fl p) : OE E₁ :=
  open Classical in
  if h : ∃ b, (ψ₀ (inc h' ω₁) ^ p ^ k.val) ^ b = x then ω₁ ^ Nat.find h else 0

theorem teichmullerRoot_spec (hF : 0 < F) {E₁ : PadicCoeffField p} {ω₁ : OE E₁} (hω : IsPrimitiveRoot (ω₁ : Qp p) (p ^ F - 1))
    (h' : E₁ ≤ E) (ψ₀ ψ : SpecialFibreComponents E) {x : Fl p} (hx : x ^ p ^ F = x) :
    ψ (inc h' (teichmullerRoot F ω₁ h' ψ₀ (residueMapFrobeniusClass F (inc h' ω₁) ψ₀ ψ) x)) = x ∧
      teichmullerRoot F ω₁ h' ψ₀ (residueMapFrobeniusClass F (inc h' ω₁) ψ₀ ψ) x ^ p ^ F = teichmullerRoot F ω₁ h' ψ₀ (residueMapFrobeniusClass F (inc h' ω₁) ψ₀ ψ) x := by
  classical
  set ω := inc h' ω₁
  have hω' : IsPrimitiveRoot (ω : Qp p) (p ^ F - 1) := hω
  set k := residueMapFrobeniusClass F ω ψ₀ ψ
  set ζ := ψ₀ ω ^ p ^ k.val
  have hζ : ζ = ψ₀ (ω ^ p ^ k.val) := (map_pow _ _ _).symm
  by_cases hx0 : x = 0
  · have : ¬ ∃ b, ζ ^ b = x := by
      rintro ⟨b, hb⟩
      rw [hx0] at hb
      exact pow_ne_zero _ (pow_ne_zero _ (root_ne hF hω' ψ₀)) hb
    rw [teichmullerRoot, dif_neg this, hx0, map_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    exact ⟨map_zero _, rfl⟩
  · have h1 : 1 ≤ p ^ F := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have xm : x ^ (p ^ F - 1) = 1 := by
      apply mul_right_cancel₀ hx0
      rw [← pow_succ, Nat.sub_add_cancel h1, hx, one_mul]
    have prim : IsPrimitiveRoot ζ (p ^ F - 1) := by
      refine IsPrimitiveRoot.mk_of_lt ζ (m_pos hF) ?_ fun l hl0 hl1 => ?_
      · rw [hζ, ← map_pow, (Subtype.ext (by simpa using (prim_pow hF hω' k.val).pow_eq_one) :
          (ω ^ p ^ k.val) ^ (p ^ F - 1) = 1), map_one]
      · rw [hζ]; exact ne_one hF (prim_pow hF hω' k.val) ψ₀ hl0 hl1
    have : NeZero (p ^ F - 1) := ⟨(m_pos hF).ne'⟩
    obtain ⟨i, -, hi⟩ := prim.eq_pow_of_pow_eq_one xm
    have h : ∃ b, ζ ^ b = x := ⟨i, hi⟩
    rw [teichmullerRoot, dif_pos h]
    refine ⟨?_, ?_⟩
    · rw [map_pow, map_pow, cl_spec hF hω' ψ₀ ψ]
      exact Nat.find_spec h
    · rw [← pow_mul, mul_comm, pow_mul, pow_p_pow_eq_self_of_isPrimitiveRoot hω]
end J
end
end SemistableCompatibility.RootsOfUnityResidueClasses
end
section

open PadicHodge PadicHodge.O SemistableCompatibility.RootsOfUnityResidueClasses
open scoped TensorProduct

namespace SemistableCompatibility.OrthogonalTeichmullerIdempotents
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem eps_ortho {ψ ψ' : SpecialFibreComponents E} (h : ψ ≠ ψ') : eps ψ * eps ψ' = 0 :=
  idem_eq ((eps_idem ψ).mul (eps_idem ψ')) IsIdempotentElem.zero fun χ => by
    rw [map_mul, red_eps, red_eps, map_zero]; split_ifs with a b <;> simp_all

theorem eps_orth : OrthogonalIdempotents (eps : SpecialFibreComponents E → IntegersTensorAinf E) := ⟨eps_idem, fun _ _ h => eps_ortho h⟩

variable {F : ℕ} {E₁ : PadicCoeffField p}

def frobeniusClassIdempotent (F : ℕ) (ω₁ : OE E₁) (h' : E₁ ≤ E) (ψ₀ : SpecialFibreComponents E) (k : ZMod F) : IntegersTensorAinf E :=
  open Classical in
  haveI := Fintype.ofFinite (SpecialFibreComponents E)
  ∑ ψ with residueMapFrobeniusClass F (inc h' ω₁) ψ₀ ψ = k, eps ψ

variable (ω₁ : OE E₁) (h' : E₁ ≤ E) (ψ₀ : SpecialFibreComponents E)

theorem isIdempotentElem_frobeniusClassIdempotent (k : ZMod F) : IsIdempotentElem (frobeniusClassIdempotent F ω₁ h' ψ₀ k) := by
  classical
  have := Fintype.ofFinite (SpecialFibreComponents E)
  unfold frobeniusClassIdempotent
  convert eps_orth.isIdempotentElem_sum

theorem residue_frobeniusClassIdempotent (k : ZMod F) (χ : SpecialFibreComponents E) :
    red χ (frobeniusClassIdempotent F ω₁ h' ψ₀ k) = if residueMapFrobeniusClass F (inc h' ω₁) ψ₀ χ = k then 1 else 0 := by
  classical
  have := Fintype.ofFinite (SpecialFibreComponents E)
  unfold frobeniusClassIdempotent
  rw [map_sum]
  simp only [red_eps]
  convert Finset.sum_ite_eq _ χ (fun _ => (1 : Fl p)) using 1
  simp

theorem theta_classIdempotent_eq_ite (k : ZMod F) (σ : Sg E) :
    thS σ (frobeniusClassIdempotent F ω₁ h' ψ₀ k) = if residueMapFrobeniusClass F (inc h' ω₁) ψ₀ (jS σ) = k then 1 else 0 := by
  classical
  have := Fintype.ofFinite (SpecialFibreComponents E)
  unfold frobeniusClassIdempotent
  rw [map_sum]
  simp only [thetaEmbedding_idempotent]
  convert Finset.sum_ite_eq _ (jS σ) (fun _ => (1 : ℂ_[p])) using 1
  simp

theorem epsK_mem_NT (k : ZMod F) : frobeniusClassIdempotent F ω₁ h' ψ₀ k ∈ NiceElementSubalgebra E := by
  classical
  have := Fintype.ofFinite (SpecialFibreComponents E)
  unfold frobeniusClassIdempotent
  exact Subalgebra.sum_mem _ fun ψ _ => eps_mem_NT ψ

theorem classIdempotent_mul_eq_zero_of_ne {k k' : ZMod F} (h : k ≠ k') : frobeniusClassIdempotent F ω₁ h' ψ₀ k * frobeniusClassIdempotent F ω₁ h' ψ₀ k' = 0 :=
  idem_eq ((isIdempotentElem_frobeniusClassIdempotent ω₁ h' ψ₀ k).mul (isIdempotentElem_frobeniusClassIdempotent ω₁ h' ψ₀ k')) IsIdempotentElem.zero fun χ => by
    rw [map_mul, residue_frobeniusClassIdempotent, residue_frobeniusClassIdempotent, map_zero]; split_ifs with a b <;> simp_all

theorem classIdempotent_completeOrthogonal [NeZero F] : CompleteOrthogonalIdempotents (frobeniusClassIdempotent F ω₁ h' ψ₀) := by
  have o : OrthogonalIdempotents (frobeniusClassIdempotent F ω₁ h' ψ₀) := ⟨isIdempotentElem_frobeniusClassIdempotent ω₁ h' ψ₀, fun _ _ h => classIdempotent_mul_eq_zero_of_ne ω₁ h' ψ₀ h⟩
  refine ⟨o, idem_eq o.isIdempotentElem_sum IsIdempotentElem.one fun χ => ?_⟩
  rw [map_sum, map_one]
  simp only [residue_frobeniusClassIdempotent]
  simp

theorem cmap_piA_classIdempotent (k : ZMod F) : coeffTensorMap _ (piA p) (frobeniusClassIdempotent F ω₁ h' ψ₀ k) = frobeniusClassIdempotent F ω₁ h' ψ₀ k :=
  idem_eq ((isIdempotentElem_frobeniusClassIdempotent ω₁ h' ψ₀ k).map _) (isIdempotentElem_frobeniusClassIdempotent ω₁ h' ψ₀ k) fun χ => by
    rw [red_π, residue_frobeniusClassIdempotent]; split_ifs <;> simp

theorem frobenius_classIdempotent_eq_succ (hF : 0 < F) (hω : IsPrimitiveRoot (ω₁ : Qp p) (p ^ F - 1)) (k : ZMod F) :
    coeffTensorMap _ φA (frobeniusClassIdempotent F ω₁ h' ψ₀ k) = frobeniusClassIdempotent F ω₁ h' ψ₀ (k + 1) :=
  idem_eq ((isIdempotentElem_frobeniusClassIdempotent ω₁ h' ψ₀ k).map _) (isIdempotentElem_frobeniusClassIdempotent ω₁ h' ψ₀ (k + 1)) fun χ => by
    rw [red_φ, residue_frobeniusClassIdempotent, residue_frobeniusClassIdempotent, cl_prev hF (ω := inc h' ω₁) hω ψ₀ χ]
    have hp := (Fact.out : p.Prime).ne_zero
    split_ifs with a b b <;> simp_all [sub_eq_iff_eq_add]

theorem teichmuller_mul_idempotent_eq (hF : 0 < F) (hω : IsPrimitiveRoot (ω₁ : Qp p) (p ^ F - 1)) (ψ : SpecialFibreComponents E) {x : Fl p}
    (hx : x ^ p ^ F = x) : iT E (tm x) * eps ψ =
      algebraMap _ (IntegersTensorAinf E) (inc h' (teichmullerRoot F ω₁ h' ψ₀ (residueMapFrobeniusClass F (inc h' ω₁) ψ₀ ψ) x)) * eps ψ := by
  obtain ⟨h1, h2⟩ := teichmullerRoot_spec hF hω h' ψ₀ ψ hx
  set t := inc h' (teichmullerRoot F ω₁ h' ψ₀ (residueMapFrobeniusClass F (inc h' ω₁) ψ₀ ψ) x)
  have htN : t ^ p ^ F = t := by rw [← map_pow, h2]
  set y := iT E (tm x) * eps ψ
  set y' := algebraMap _ (IntegersTensorAinf E) t * eps ψ
  set N := p ^ F
  have hN : N ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have epN : eps ψ ^ N = eps ψ := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN
    rw [hn, (eps_idem ψ).pow_succ_eq]
  have ey : y ^ N = y := by
    rw [mul_pow, ← map_pow, ← map_pow (WittVector.teichmuller p), hx, epN]
  have ey' : y' ^ N = y' := by rw [mul_pow, ← map_pow, htN, epN]
  have hr : ∀ χ, red χ y' = red χ y := fun χ => by
    simp only [y, y', map_mul, reduction_ainfInclusion, red_aT, coeffZero_teichmuller, red_eps]
    split_ifs with hc
    · rw [hc, h1]
    · rw [mul_zero, mul_zero]
  have key : (y - y') * (1 - ∑ i ∈ Finset.range N, y ^ i * y' ^ (N - 1 - i)) = 0 := by
    have := geom_sum₂_mul y y' N
    rw [ey, ey'] at this
    linear_combination -this
  have hu : IsUnit (1 - ∑ i ∈ Finset.range N, y ^ i * y' ^ (N - 1 - i)) := unit_of_red _ fun χ => by
    rw [map_sub, map_one, map_sum]
    simp only [map_mul, map_pow, hr]
    rw [Finset.sum_congr rfl fun i hi => (pow_add (red χ y) i (N - 1 - i)).symm]
    rw [Finset.sum_congr rfl fun i hi => congrArg (red χ y ^ ·)
      (show i + (N - 1 - i) = N - 1 by have := Finset.mem_range.1 hi; omega)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (N : Fl p) = 0 := by
      simp only [N, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hF.ne']
    rw [this, zero_mul, sub_zero]
    exact isUnit_one
  exact sub_eq_zero.1 (hu.mul_left_eq_zero.1 key)

theorem iT_tm_mul_epsK (hF : 0 < F) (hω : IsPrimitiveRoot (ω₁ : Qp p) (p ^ F - 1)) (k : ZMod F) {x : Fl p}
    (hx : x ^ p ^ F = x) : iT E (tm x) * frobeniusClassIdempotent F ω₁ h' ψ₀ k =
      algebraMap _ (IntegersTensorAinf E) (inc h' (teichmullerRoot F ω₁ h' ψ₀ k x)) * frobeniusClassIdempotent F ω₁ h' ψ₀ k := by
  classical
  have := Fintype.ofFinite (SpecialFibreComponents E)
  unfold frobeniusClassIdempotent
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ hψ => ?_
  rw [teichmuller_mul_idempotent_eq ω₁ h' ψ₀ hF hω ψ hx, (Finset.mem_filter.1 hψ).2]

end
end SemistableCompatibility.OrthogonalTeichmullerIdempotents
end
section

open PadicHodge PadicHodge.O SemistableCompatibility.RootsOfUnityResidueClasses SemistableCompatibility.OrthogonalTeichmullerIdempotents BreuilKisin.GaloisInvariantsOfPeriods
open scoped TensorProduct

namespace SemistableCompatibility.WittIdempotentDecomposition
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ex_F (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] {F₀ : ℕ} (h0 : 0 < F₀) :
    ∃ F, 0 < F ∧ F₀ ∣ F ∧ ∀ x ∈ kS K, x ^ p ^ F = x := by
  have := fin_k K
  have := Fintype.ofFinite (kS K)
  let _ : Field (kS K) := (Finite.isField_of_domain (kS K)).toField
  have : CharP (kS K) p := (kS K).subtype.charP (kS K).subtype_injective p
  obtain ⟨n, -, hn⟩ := FiniteField.card (kS K) p
  refine ⟨n * F₀, Nat.mul_pos n.pos h0, dvd_mul_left _ _, fun x hx => ?_⟩
  have := congrArg Subtype.val (FiniteField.pow_card_pow F₀ (⟨x, hx⟩ : kS K))
  rwa [hn, ← pow_mul, SubmonoidClass.coe_pow] at this

theorem dec_W {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {w : Ainf p} (hw : w ∈ WittResidueFieldSet K) :
    ∃ x ∈ kS K, ∃ w' ∈ WittResidueFieldSet K, w = tm x + (p : Ainf p) * w' := by
  obtain ⟨S, hS, -, -, -, -, -, hsat⟩ := BreuilKisin.wkR K inferInstance
  have hx : w.coeff 0 ∈ kS K := mem_wittResidue_iff_coeff_mem.1 hw 0
  have h1 : (w - tm (w.coeff 0)).coeff 0 = 0 := by
    change c0 (w - tm (c0 w)) = 0
    rw [map_sub, coeffZero_teichmuller, sub_self]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1
    ((WittVector.mem_span_p_iff_coeff_zero_eq_zero _).2 h1)
  have hm : w - tm (w.coeff 0) ∈ WittResidueFieldSet K := by
    rw [← hS] at hw ⊢
    exact S.sub_mem hw (show tm _ ∈ (S : Set (Ainf p)) by rw [hS]; exact BreuilKisin.FreenessAndGeneration.tm_mem_Wk₂ hx)
  exact ⟨_, hx, b, hsat _ hm b (by rw [← hb, mul_comm]), by linear_combination -hb⟩

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {F : ℕ} {E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₁]
  (ω₁ : OE E₁) (h' : E₁ ≤ E) (ψ₀ : SpecialFibreComponents E)

theorem exists_witt_mul_classIdempotent_eq (hF : 0 < F) (hω : IsPrimitiveRoot (ω₁ : Qp p) (p ^ F - 1)) {K : PadicCoeffField p}
    [FiniteDimensional ℚ_[p] K] (hK : ∀ x ∈ kS K, x ^ p ^ F = x) (k : ZMod F) {w : Ainf p}
    (hw : w ∈ WittResidueFieldSet K) : ∃ t : OE E₁,
      iT E w * frobeniusClassIdempotent F ω₁ h' ψ₀ k = algebraMap _ (IntegersTensorAinf E) (inc h' t) * frobeniusClassIdempotent F ω₁ h' ψ₀ k := by
  have hd : ∀ v : {v // v ∈ WittResidueFieldSet K}, ∃ x : kS K, ∃ v' : {v // v ∈ WittResidueFieldSet K},
      v.1 = tm x.1 + (p : Ainf p) * v'.1 :=
    fun v => let ⟨x, hx, v', hv', e⟩ := dec_W v.2; ⟨⟨x, hx⟩, ⟨v', hv'⟩, e⟩
  choose X nx hX using hd
  let ws : ℕ → {v // v ∈ WittResidueFieldSet K} := fun n => Nat.rec ⟨w, hw⟩ (fun _ v => nx v) n
  have obj609 : ws 0 = ⟨w, hw⟩ := rfl
  have hseqSucc : ∀ n, ws (n + 1) = nx (ws n) := fun n => rfl
  set T : ℕ → OE E₁ := fun i => teichmullerRoot F ω₁ h' ψ₀ k (X (ws i)).1
  set ts : ℕ → OE E₁ := fun n => ∑ i ∈ Finset.range n, (p : OE E₁) ^ i * T i
  set epsK' := frobeniusClassIdempotent F ω₁ h' ψ₀ k
  have hw_n : ∀ n, w = ∑ i ∈ Finset.range n, (p : Ainf p) ^ i * tm (X (ws i)).1 +
      (p : Ainf p) ^ n * (ws n).1 := by
    intro n
    induction n with
    | zero => simp [obj609]
    | succ n ih => rw [ih, Finset.sum_range_succ, hX (ws n), hseqSucc]; ring
  have := (integers_isCoefficientRing E₁).2
  obtain ⟨L, hL⟩ := prec_dvd (p : OE E₁) ts fun n => ⟨T n, by simp [ts, Finset.sum_range_succ]⟩
  refine ⟨L, ?_⟩
  have := isAdicComplete_TO_span_of_dvd_p (E := E) (a := p) dvd_rfl (by simpa [npQ] using norm_p_lt (p := p))
  rw [← sub_eq_zero]
  refine haus_dvd (algebraMap (OE E) (IntegersTensorAinf E) p) fun n => ?_
  have e1 : iT E w * epsK' = algebraMap _ (IntegersTensorAinf E) (inc h' (ts n)) * epsK' +
      (p : IntegersTensorAinf E) ^ n * iT E (ws n).1 * epsK' := by
    conv_lhs => rw [hw_n n]
    simp only [ts, map_add, map_sum, map_mul, map_pow, map_natCast, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, iT_tm_mul_epsK ω₁ h' ψ₀ hF hω k (hK _ (X (ws i)).2), ← mul_assoc]
  obtain ⟨c, hc⟩ := hL n
  have hL' : L = ts n + (p : OE E₁) ^ n * c := by rw [← hc]; ring
  rw [e1, hL']
  simp only [map_add, map_mul, map_pow, map_natCast]
  exact ⟨iT E (ws n).1 * epsK' - algebraMap _ (IntegersTensorAinf E) (inc h' c) * epsK', by ring⟩

end
end SemistableCompatibility.WittIdempotentDecomposition
end
section

open PadicHodge PadicHodge.O PadicHodge.G SemistableCompatibility.RootsOfUnityResidueClasses SemistableCompatibility.OrthogonalTeichmullerIdempotents
open scoped TensorProduct

namespace SemistableCompatibility.IdempotentThetaCompat
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

omit [FiniteDimensional ℚ_[p] E] in
theorem R_alg (m : Mor p (OE E) (OE E)) (h : ∀ a, m.x a = a) (r : IntegersTensorAinf E) :
    m.R (algebraMap _ (AinfWithCoefficients p (OE E)) r) = algebraMap _ _ (coeffTensorMap _ m.f r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul a b => rw [coeffTensorMap_tmul, Mor.R_tmul, h]

variable {F : ℕ} {E₁ : PadicCoeffField p} (ω₁ : OE E₁) (h' : E₁ ≤ E) (ψ₀ : SpecialFibreComponents E)

omit [FiniteDimensional ℚ_[p] E] in
theorem cl_iter (hF : 0 < F) (hω : IsPrimitiveRoot (ω₁ : Qp p) (p ^ F - 1)) (ψ : SpecialFibreComponents E) (i : ℕ) :
    residueMapFrobeniusClass F (inc h' ω₁) ψ₀ (frobeniusInvComponent^[i] ψ) = residueMapFrobeniusClass F (inc h' ω₁) ψ₀ ψ - i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', cl_prev hF (ω := inc h' ω₁) hω, ih]
    push_cast; ring

theorem cl_surj (hF : 0 < F) (hω : IsPrimitiveRoot (ω₁ : Qp p) (p ^ F - 1)) (k : ZMod F) :
    ∃ ψ, residueMapFrobeniusClass F (inc h' ω₁) ψ₀ ψ = k := by
  have : NeZero F := ⟨hF.ne'⟩
  refine ⟨frobeniusInvComponent^[(-k).val] ψ₀, ?_⟩
  rw [cl_iter ω₁ h' ψ₀ hF hω, cl_uniq hF (ω := inc h' ω₁) hω ψ₀ ψ₀ 0 (by rw [pow_zero, pow_one]),
    ZMod.natCast_zmod_val, Nat.cast_zero, zero_sub, neg_neg]

abbrev epR (F : ℕ) (ω₁ : OE E₁) (h' : E₁ ≤ E) (ψ₀ : SpecialFibreComponents E) (k : ZMod F) : AinfWithCoefficients p (OE E) :=
  algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) (frobeniusClassIdempotent F ω₁ h' ψ₀ k)

theorem eq_zero_of_p_pow_mul_eq_zero (N : ℕ) (x : IntegersTensorAinf E) (h : (p : IntegersTensorAinf E) ^ N * x = 0) : x = 0 := by
  induction N generalizing x with
  | zero => simpa using h
  | succ N ih => exact coeffAinf_eq_zero_of_p_mul_eq_zero x (ih _ (by rw [← mul_assoc, ← pow_succ]; exact h))

theorem classIdempotent_ne_zero (hF : 0 < F) (hω : IsPrimitiveRoot (ω₁ : Qp p) (p ^ F - 1)) (k : ZMod F) :
    frobeniusClassIdempotent F ω₁ h' ψ₀ k ≠ 0 := fun h => by
  obtain ⟨ψ, hψ⟩ := cl_surj ω₁ h' ψ₀ hF hω k
  have := residue_frobeniusClassIdempotent ω₁ h' ψ₀ k ψ
  rw [h, map_zero, if_pos hψ] at this
  exact zero_ne_one this

theorem theta_deRham_projection_algebraMap (τ : Sg E) (r : IntegersTensorAinf E) :
    thD p (piD τ (coeffAinfToBdRPlus p _ (algebraMap _ (AinfWithCoefficients p (OE E)) r))) = thS τ r := by
  have := T_ext (f := (thD p).comp ((piD τ).comp ((coeffAinfToBdRPlus p _).comp (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E))))))
    (g := thS τ) (fun a => ?_) (fun b => ?_)
  · exact RingHom.congr_fun this r
  · change thD p (piD τ (coeffAinfToBdRPlus p _ (aR p _ a))) = _
    rw [deRhamProj_coeff, thetaBdR_algClosureToBdRPlus, thetaEmbedding_algebraMap]; rfl
  · change thD p (piD τ (coeffAinfToBdRPlus p _ (iR p _ b))) = _
    rw [← jD_aD_eq_rD_iR, deRhamProj_inclusion, thetaBdR_ainfToBdRPlus, thetaEmbedding_ainfInclusion]

theorem eps_R (hF : 0 < F) [NeZero F] (hω : IsPrimitiveRoot (ω₁ : Qp p) (p ^ F - 1)) :
    Eps E F (epR F ω₁ h' ψ₀) where
  idem := (classIdempotent_completeOrthogonal ω₁ h' ψ₀).map (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)))
  phi k := by rw [R_alg _ (fun _ => rfl)]; exact congrArg _ (frobenius_classIdempotent_eq_succ ω₁ h' ψ₀ hF hω k)
  pi k := by rw [O.mπ_eq, R_alg _ (fun _ => rfl)]; exact congrArg _ (cmap_piA_classIdempotent ω₁ h' ψ₀ k)
  sm k := by
    obtain ⟨H, hH, h⟩ := (mem_niceTensor_iff_nice.1 (epsK_mem_NT ω₁ h' ψ₀ k)).2
    refine ⟨H, hH, fun g hg => ?_⟩
    change (mσ (OE E) g).R (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) (frobeniusClassIdempotent F ω₁ h' ψ₀ k)) = _
    rw [R_alg _ (fun _ => rfl)]
    have := h g hg
    rw [cmap_piA_classIdempotent] at this
    exact congrArg _ this
  ne k a h := by
    by_contra ha
    have h1 : frobeniusClassIdempotent F ω₁ h' ψ₀ k * algebraMap _ (IntegersTensorAinf E) a = 0 :=
      (integersTensorAinf_to_completedAinf_bijective E).1 (by rw [map_mul, map_zero]; exact h)
    have hp : ‖(p : Qp p)‖ < 1 := by simpa [npQ] using norm_p_lt (p := p)
    have ha' : (0 : ℝ) < ‖(a : Qp p)‖ := norm_pos_iff.2 fun e => ha (Subtype.ext e)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one ha' hp
    obtain ⟨b, hb⟩ := (O_dvd ha ((p : OE E) ^ N)).2 (by simpa using hN.le)
    have h2 : (p : IntegersTensorAinf E) ^ N * frobeniusClassIdempotent F ω₁ h' ψ₀ k = 0 := by
      have := congrArg (algebraMap (OE E) (IntegersTensorAinf E)) hb
      rw [map_pow, map_natCast, map_mul] at this
      rw [this]
      linear_combination (algebraMap _ (IntegersTensorAinf E) b) * h1
    exact classIdempotent_ne_zero ω₁ h' ψ₀ hF hω k (eq_zero_of_p_pow_mul_eq_zero N _ h2)
  dR := ⟨fun σ => residueMapFrobeniusClass F (inc h' ω₁) ψ₀ (jS σ), fun k => deRhamProj_ext fun τ => by
    rw [map_sum, Finset.sum_eq_single τ (fun σ _ hne => by
      split_ifs <;> simp [deRhamProj_embeddingIdempotent, Ne.symm hne]) (by simp)]
    have hid : IsIdempotentElem (piD τ (coeffAinfToBdRPlus p _ (epR F ω₁ h' ψ₀ k))) :=
      (isIdempotentElem_frobeniusClassIdempotent ω₁ h' ψ₀ k).map ((piD τ).comp ((coeffAinfToBdRPlus p _).comp (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)))))
    have hth := theta_deRham_projection_algebraMap τ (frobeniusClassIdempotent F ω₁ h' ψ₀ k)
    rw [theta_classIdempotent_eq_ite] at hth
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 hid with h0 | h0 <;> rw [h0] at hth ⊢ <;>
      split_ifs at hth ⊢ with hc <;> simp_all [deRhamProj_embeddingIdempotent]⟩

end
end SemistableCompatibility.IdempotentThetaCompat
end
section

open PadicHodge PadicHodge.O BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods SemistableCompatibility.RootsOfUnityResidueClasses SemistableCompatibility.OrthogonalTeichmullerIdempotents SemistableCompatibility.WittIdempotentDecomposition SemistableCompatibility.IdempotentThetaCompat
open scoped TensorProduct

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace CoefficientDecompositionTarget
variable {E E' E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] [FiniteDimensional ℚ_[p] E₁] {F : ℕ}

theorem exists_iB_eq_sum_epR [NeZero F] (hF : 0 < F) {ω₁ : OE E₁} (hω : IsPrimitiveRoot (ω₁ : Qp p) (p ^ F - 1)) (h' : E₁ ≤ E')
    (ψ₀ : SpecialFibreComponents E') {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] (hK : ∀ x ∈ kS K, x ^ p ^ F = x) {w : Ainf p}
    (hw : w ∈ WittResidueFieldSet K) : ∃ t : ZMod F → OE E₁,
      iB (OE E') w = ∑ k, rB p _ (epR F ω₁ h' ψ₀ k) * aB _ (inc h' (t k)) := by
  choose t ht using fun k => exists_witt_mul_classIdempotent_eq ω₁ h' ψ₀ hF hω hK k hw
  refine ⟨t, ?_⟩
  have e : iT E' w = ∑ k : ZMod F, algebraMap _ (IntegersTensorAinf E') (inc h' (t k)) * frobeniusClassIdempotent F ω₁ h' ψ₀ k := by
    rw [← mul_one (iT E' w), ← (classIdempotent_completeOrthogonal (F := F) ω₁ h' ψ₀).complete, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => ht k
  have := congrArg (fun r => rB p _ (algebraMap (IntegersTensorAinf E') (AinfWithCoefficients p (OE E')) r)) e
  simp only [map_sum, map_mul] at this
  refine this.trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)

def classIdempotentSums (F : ℕ) [NeZero F] (ω₁ : OE E₁) (h' : E₁ ≤ E') (ψ₀ : SpecialFibreComponents E') : AddSubgroup (BmaxPlusWithCoefficients p (OE E')) where
  carrier := {z | ∃ a : ZMod F → OE E₁, z = ∑ k, rB p _ (epR F ω₁ h' ψ₀ k) * aB _ (inc h' (a k))}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by
    simp only [ha, hb, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]⟩
  neg_mem' := fun ⟨a, ha⟩ => ⟨-a, by simp only [ha, Pi.neg_apply, map_neg, mul_neg, Finset.sum_neg_distrib]⟩

theorem coeff_mul_witt_mem_classIdempotentSums [FiniteDimensional ℚ_[p] E] [NeZero F] (hF : 0 < F) {ω₁ : OE E₁}
    (hω : IsPrimitiveRoot (ω₁ : Qp p) (p ^ F - 1)) (h : E ≤ E₁) (h' : E₁ ≤ E') (ψ₀ : SpecialFibreComponents E')
    {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] (hK : ∀ x ∈ kS K, x ^ p ^ F = x) (a : OE E) {w : Ainf p}
    (hw : w ∈ WittResidueFieldSet K) : (mx (inc (h.trans h'))).B (aB _ a * iB _ w) ∈ classIdempotentSums F ω₁ h' ψ₀ := by
  obtain ⟨t, ht⟩ := exists_iB_eq_sum_epR hF hω h' ψ₀ hK hw
  refine ⟨fun k => inc h a * t k, ?_⟩
  have e1 : (mx (inc (h.trans h'))).B (aB _ a) = aB _ (inc h' (inc h a)) := by
    rw [aB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl
  have e2 : (mx (inc (h.trans h'))).B (iB _ w) = iB _ w := by
    rw [iB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]; rfl
  rw [map_mul, e1, e2, ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul]; ring

end CoefficientDecompositionTarget
open CoefficientDecompositionTarget

theorem smoothElementsInWittProduct_holds : SemistableCompatibility.T.SmoothElementsInWittProduct p := by
  intro E _ S F₀ hF₀ hS
  obtain ⟨U, hU, hUs⟩ := open_fin (ι := S) (P := fun s g => (mσ _ g).B s.1 = s.1)
    fun s => hS s.1 s.2
  obtain ⟨K, hK, hKU⟩ := open_fix hU
  obtain ⟨F, hF, hdvd, hkF⟩ := ex_F K hF₀
  obtain ⟨η, hη⟩ := RootsOfUnityResidueClasses.ex_root (p := p) (p ^ F - 1) (m_pos hF)
  have := E1_fin E hη (m_pos hF)
  have : NeZero F := ⟨hF.ne'⟩
  let ω₁ : OE (adjoinElement E η) := ⟨η, mem_E1 E η, (norm_root hη (m_pos hF)).le⟩
  refine ⟨adjoinElement E η, le_E1 E η, F, inferInstance, inferInstance, hdvd, fun E' _ h' => ?_⟩
  let ψ₀ : SpecialFibreComponents E' := jS E'.val
  refine ⟨epR F ω₁ h' ψ₀, eps_R ω₁ h' ψ₀ hF hη, fun s hs => ?_⟩
  have hff : FF p (OE E) := ⟨inferInstance, inferInstance⟩
  obtain ⟨b', ⟨c, hc⟩, e⟩ := (iv' p (OE E) K hff hK).B 0 s fun g hg => by
    rw [pow_zero, one_mul]; exact hUs g (hKU hg) ⟨s, hs⟩
  rw [pow_zero, one_mul] at e
  subst e
  have hle : AddSubgroup.closure {y | ∃ a, ∃ w ∈ WittResidueFieldSet K, y = aB (OE E) a * iB (OE E) w} ≤
      (classIdempotentSums F ω₁ h' ψ₀).comap (mx (inc ((le_E1 E η).trans h'))).B.toAddMonoidHom := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨a, w, hw, rfl⟩
    exact coeff_mul_witt_mem_classIdempotentSums hF hη (le_E1 E η) h' ψ₀ hkF a hw
  obtain ⟨a, ha⟩ := hle hc
  refine ⟨c, a, ?_⟩
  have : (mx (inc ((le_E1 E η).trans h'))).B ((p : BmaxPlusWithCoefficients p (OE E)) ^ c * s) =
      (p : BmaxPlusWithCoefficients p (OE E')) ^ c * (mx (inc ((le_E1 E η).trans h'))).B s := by
    rw [map_mul, map_pow, map_natCast]
  rw [← this]
  exact ha

end
end SemistableCompatibility
end
