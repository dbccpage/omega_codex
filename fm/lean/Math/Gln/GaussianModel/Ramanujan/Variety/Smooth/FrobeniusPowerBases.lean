import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.Cone
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.TranscendenceDegree
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties

noncomputable section
namespace RamanujanBound.Variety

section
variable {k : Type} [CommRing k] (X : Variety k) (p d : ℕ)

variable {X d} in
def Form.monomial (s : X.Form) (u : Fin d → X.A) {Q : ℕ} (α : Fin d → Fin Q) : X.A := ∏ i, u i ^ (α i : ℕ) * s.val ^ (Q - α i)

structure PBasis where
  s : X.Form
  u : Fin d → X.A
  u_mem (i : Fin d) : u i ∈ X.deg s.deg
  b : ℕ
  θ {n : ℕ} (α : Fin d → Fin (p ^ n)) : X.A →+ X.A
  θ_mul {n : ℕ} (α : Fin d → Fin (p ^ n)) (a f : X.A) : θ α (a ^ p ^ n * f) = a * θ α f
  θ_mem {n : ℕ} (α : Fin d → Fin (p ^ n)) {g : X.G} {f : X.A} : f ∈ X.deg (p ^ n • g) → θ α f ∈ X.deg (g + b • s.deg)
  θ_monomial {n : ℕ} (α β : Fin d → Fin (p ^ n)) : θ α (s.monomial u β) = if α = β then s.val ^ (b + d) else 0
  sum_θ (n : ℕ) {g : X.G} {f : X.A} : f ∈ X.deg (p ^ n • g) →
    ∑ α : Fin d → Fin (p ^ n), θ α f ^ p ^ n * s.monomial u α = (s.val ^ (b + d)) ^ p ^ n * f

variable {X p d} in
theorem PBasis.monomial_mem (B : X.PBasis p d) {Q : ℕ} (α : Fin d → Fin Q) : B.s.monomial B.u α ∈ X.deg (Q • d • B.s.deg) := by
  have := SetLike.prod_mem_graded X.deg (fun _ : Fin d => Q • B.s.deg) (fun i => B.u i ^ (α i : ℕ) * B.s.val ^ (Q - α i)) (F := .univ)
    fun i _ => X.mul_mem (X.pow_mem (B.u_mem i) _) (X.pow_mem B.s.mem _) (by rw [← add_smul, Nat.add_sub_cancel' (α i).2.le])
  simpa [smul_comm Q d, Form.monomial] using this

structure ConeBasis where
  s : X.Form
  v : Fin d → X.Form
  dual (n : ℕ) : FrobDual (p ^ n) (smallMonomial (Q := p ^ n) fun i => (v i).val) s.val
  θ_mem {n : ℕ} (α : Fin d → Fin (p ^ n)) {g : X.G} {f : X.A} : f ∈ X.deg (p ^ n • g + ∑ i, (α i : ℕ) • (v i).deg) →
    (dual n).θ α f ∈ X.deg (g + s.deg)
  θ_zero {n : ℕ} (α : Fin d → Fin (p ^ n)) {l : X.G} {f : X.A} : f ∈ X.deg l → (∀ g, p ^ n • g + ∑ i, (α i : ℕ) • (v i).deg ≠ l) →
    (dual n).θ α f = 0

variable {X} [hp : Fact p.Prime] [CharDvd k p]

open Finset in
theorem PBasis.isPBasis (B : X.PBasis p d) (T : Submonoid X.A) (L : Type) [CommRing L] [Algebra X.A L] [Algebra k L] [IsScalarTower k X.A L]
    [IsLocalization T L] (h : IsUnit (algebraMap X.A L B.s.val)) :
    ∃ v : Fin d → X.ratios L, (∀ i, v i * algebraMap X.A L B.s.val = algebraMap X.A L (B.u i)) ∧ IsPBasis p v := by
  have := CharDvd.map p (algebraMap k (X.ratios L))
  have ratio {g a b} (ha : a ∈ X.deg g) (hb : b ∈ X.deg g) (u : IsUnit (algebraMap X.A L b)) :
      ∃ z : X.ratios L, z * algebraMap X.A L b = algebraMap X.A L a :=
    let ⟨z, e⟩ := dvd_iff_exists_eq_mul_left.1 (u.dvd (a := algebraMap X.A L a))
    ⟨⟨z, g, a, ha, b, hb, u, e.symm⟩, e.symm⟩
  choose v hv using fun i => ratio (B.u_mem i) B.s.mem h
  refine ⟨v, hv, ?_⟩
  have mon (α : Fin d → Fin (p ^ 1)) :
      algebraMap X.A L (B.s.monomial B.u α) = (algebraMap X.A L B.s.val ^ d) ^ p ^ 1 * (smallMonomial v α).1 := by
    refine (map_ratioMonomial _ B.u (fun _ => B.s.val) α).trans ?_
    simpa [Pi.mul_def, hv, smallMonomial] using ratioMonomial_mul (fun i => (v i).1) (fun _ => algebraMap X.A L B.s.val) α
  rw [← pow_one p]
  refine isFrobBasis_iff.2 ⟨fun c z => funext fun α => ?_, fun z => ?_⟩
  · obtain ⟨t, ht, a, ha, H⟩ := exists_frobComb (Q := p ^ 1) (e := B.s.monomial (Q := p ^ 1) B.u) (c := fun α => (c α).1) (a := 0) T (by
      simp only [mon, mul_left_comm _ ((_ ^ d) ^ _), ← mul_sum]
      norm_cast
      rw [z]; simp)
    have := congrArg (B.θ α) H
    simp only [map_sum, B.θ_mul, B.θ_monomial] at this
    have := congrArg (algebraMap X.A L) this
    simpa [ha, (h.pow _).mul_left_eq_zero, (IsLocalization.map_units L ⟨t, ht⟩).mul_right_eq_zero] using this
  · obtain ⟨g, a, ha, b, hb, u, e⟩ := z.2
    have pos := pow_ne_zero 1 hp.out.ne_zero
    have m : a * b ^ (p ^ 1 - 1) ∈ X.deg (p ^ 1 • g) := X.mul_mem ha (X.pow_mem hb _) (by rw [← succ_nsmul', Nat.sub_one_add_one pos])
    choose c hc using fun α : Fin d → Fin (p ^ 1) =>
      ratio (B.θ_mem α m) (X.mul_mem hb (X.pow_mem B.s.mem B.b)) (by rw [map_mul, map_pow]; exact u.mul (h.pow _))
    refine ⟨c, Subtype.ext ((((h.pow (B.b + d)).mul u).pow (p ^ 1)).mul_left_cancel ?_)⟩
    have := congrArg (algebraMap X.A L) (B.sum_θ 1 m)
    simp only [map_sum, map_mul, map_pow, ← hc, mon, ← e, mul_assoc z.1, mul_pow_sub_one pos] at this
    push_cast
    rw [mul_sum]
    exact (sum_congr rfl fun _ _ => by ring).trans (this.trans (by ring))

variable [FFinite k p] [X.Projective] (x : X.Point)

open Finset in
theorem Point.exists_pBasis (h : IsRegularLocalRing x.Ring) : ∃ (d : ℕ) (B : X.PBasis p d), B.s.val ∉ x.ideal ∧ B.s.IsChart := by
  have := x.regular_local_iff.2 h
  obtain ⟨d, v, hv⟩ := RamanujanBound.exists_pBasis p x.Local
  obtain ⟨r, γ, u, s, ns, du, basis⟩ := Frob.exists_ratios x p hv
  obtain ⟨z, nz, ⟨D⟩⟩ := basis.exists_dual x.ideal.primeCompl
  obtain ⟨z, nz, ⟨D⟩⟩ := exists_frobDual_form (ratioMonomial_mem du) D nz
  choose E mem zero using fun n => exists_frobDual_graded (s := (∏ i, s i) * z ^ 2) (ratioMonomial_mem du) ((D.iterate n).some.mul 1 (by simp))
  have nZ : ((∏ i, s i) * z ^ 2 * ((∏ i, s i) * z ^ 2)).val ∉ x.ideal := by
    simp [x.isPrime.mul_mem_iff_mem_or_mem, sq, Ideal.IsPrime.prod_mem_iff, ns, nz]
  generalize (∏ i, s i) * z ^ 2 * ((∏ i, s i) * z ^ 2) = Z at *
  obtain ⟨c, nc, chart⟩ := x.exists_chart
  let P := ∏ i, s (.inl i)
  let W := ∏ j, s (.inr j)
  let S := c * (Z * P)
  have (i : Fin d) : ∃ y, S = s (.inl i) * y := ((dvd_prod_of_mem (fun i => s (.inl i)) (mem_univ i)).mul_left Z).mul_left c
  choose y hy using this
  have total : S.val ^ (1 + d) = c.val * P.val ^ 2 * (∏ i, (y i).val) * Z.val := by
    have : S ^ d = P * ∏ i, y i := by simp [P, ← prod_mul_distrib, ← hy]
    rw [pow_add, ← Form.val_pow S d, this]
    simp only [S, Form.val_mul, Form.val_prod]; ring
  have mon {n} (α : Fin d → Fin (p ^ n)) : W.val ^ p ^ n * S.monomial (fun i => (u (.inl i) * y i).val) α =
      (∏ i, (y i).val) ^ p ^ n * ratioMonomial (fun i => (u i).val) (fun i => (s i).val) (Sum.elim α 0) := by
    rw [ratioMonomial, Fintype.prod_sum_type, ← mul_assoc, ← prod_pow, ← prod_mul_distrib, mul_comm]
    refine congrArg₂ _ (prod_congr rfl fun i _ => ?_) (by simp [W, prod_pow])
    rw [hy i, ← pow_mul_pow_sub (y i).val (α i).2.le]
    simp only [Form.val_mul, Sum.elim_inl]; ring
  refine ⟨d, ⟨S, fun i => (u (.inl i) * y i).val, fun i => by simpa [hy i, du] using (u (.inl i) * y i).mem, 1,
    fun {n} α => (c * P ^ 2 * W).val • (E n).θ (Sum.elim α 0), fun α a f => by simp [FrobDual.θ_mul, mul_left_comm],
    fun {n} α g f m => ?_, fun {n} α β => ?_, fun n g f m => ?_⟩, ?_, chart.mul _⟩
  · refine X.mul_mem (c * P ^ 2 * W).mem (mem n _ (g - ∑ i, (s i).deg) f (by simpa [smul_sub] using m)) ?_
    simp only [S, P, W, Form.deg_mul, Form.deg_pow, Form.deg_prod, Fintype.sum_sum_type]; module
  · rw [AddMonoidHom.smul_apply, smul_eq_mul, Form.val_mul, mul_assoc, ← FrobDual.θ_mul, mon, FrobDual.θ_mul, total]
    split_ifs with e
    · rw [e, FrobDual.θ_self]; simp [mul_assoc]
    · rw [(E n).θ_ne (i := Sum.elim α 0) (j := Sum.elim β 0) fun h => e (funext fun i => congrFun h (.inl i))]; simp
  · rw [total, mul_pow _ Z.val, mul_assoc _ _ f, ← (E n).sum_θ, mul_sum]
    refine Fintype.sum_of_injective (fun α : Fin d → Fin (p ^ n) => Sum.elim α (0 : Fin r → _))
      (fun _ _ h => funext fun i => congrFun h (.inl i)) _ _ (fun α N => ?_) fun α => ?_
    · rw [zero n α _ f m fun g' e => N ⟨α ∘ .inl, ?_⟩]
      · simp [hp.out.ne_zero]
      · rw [← Frob.digits_unique γ (β := α ∘ .inr) (β' := 0) (g := g' + ∑ i, (s i).deg - g) (by rw [smul_sub, ← e]; simp)]
        exact Sum.elim_comp_inl_inr α
    · simp only [AddMonoidHom.smul_apply, smul_eq_mul, Form.val_mul (c * _), Form.val_mul c, Form.val_pow]
      linear_combination (c.val * P.val ^ 2 * (E n).θ (Sum.elim α 0) f) ^ p ^ n * mon α
  · exact x.isPrime.mul_notMem nc (x.isPrime.mul_notMem nZ (by simp [P, Ideal.IsPrime.prod_mem_iff, ns]))

open Finset in
theorem Point.exists_coneBasis (h : IsRegularLocalRing x.Ring) : ∃ (d : ℕ) (B : X.ConeBasis p d), B.s.val ∉ x.ideal := by
  have := x.regular_local_iff.2 h
  obtain ⟨d, v, hv⟩ := RamanujanBound.exists_pBasis p x.Local
  obtain ⟨v, basis⟩ := Frob.exists_forms x p hv
  obtain ⟨z, nz, ⟨D⟩⟩ := IsFrobBasis.exists_dual (S := x.Ring) (p := p) (e := smallMonomial (Q := p) fun i => (v i).val) x.ideal.primeCompl
    (by simpa only [map_smallMonomial] using basis)
  obtain ⟨z, nz, ⟨D⟩⟩ := exists_frobDual_form (smallMonomial_mem v) D nz
  rw [← ratioMonomial_one] at D
  choose E mem zero using fun n => exists_frobDual_graded (Q := p ^ n) (s := z ^ 2) (smallMonomial_mem (Q := p ^ n) v)
    (Nonempty.some (by simpa using D.iterate n))
  exact ⟨_, ⟨_, v, E, fun α => mem _ α _ _, fun α => zero _ α _ _⟩, by simp [x.isPrime.mul_mem_iff_mem_or_mem, sq, nz]⟩

theorem Point.flat_frob (h : IsRegularLocalRing x.Ring) (n : ℕ) : (frob x.Ring p n).Flat :=
  let ⟨_, _, hv⟩ := RamanujanBound.exists_pBasis p x.Ring
  (hv.pow n).flat

end

variable {k : Type} [Field k] [PerfectField k] {p d : ℕ} [Fact p.Prime] [CharP k p] {X : Variety k} [X.Projective]

theorem Point.dim_of_isPBasis {η : X.Point} (m : IsMin η) {v : Fin d → η.Local} (hv : IsPBasis p v) : d = η.dim := by
  have := Algebra.EssFiniteType.comp k X.A η.ideal.ResidueField
  obtain ⟨v, hv⟩ := Frob.exists_forms η p hv
  have := hv.isReduced
  have := Ring.KrullDimLE.of_isLocalization η.ideal ⟨⟨η.isPrime, bot_le⟩, fun q ⟨_, _⟩ l =>
    le_trans (α := Ideal X.A) (m (b := .of q fun a => η.relevant (a.trans l)) (core_le.trans l)) core_le⟩ η.Ring
  have := hv.map (RingEquiv.ofBijective (IsLocalRing.residue η.Ring) ⟨(RingHom.injective_iff_ker_eq_bot _).2
    (IsLocalRing.ker_residue.trans (IsLocalRing.isField_iff_maximalIdeal_eq.1 Ring.KrullDimLE.isField_of_isReduced)), IsLocalRing.residue_surjective⟩)
  simp only [map_smallMonomial] at this
  simpa using Nat.cast_injective ((IsPBasis.trdeg_eq k this).symm.trans η.trdeg_residueField)

theorem PBasis.eq_dim_of_isMin (B : X.PBasis p d) {η : X.Point} (m : IsMin η) (h : B.s.val ∉ η.ideal) : d = η.dim :=
  let ⟨_, _, hv⟩ := B.isPBasis p d η.ideal.primeCompl η.Ring (Frob.isUnit η h)
  η.dim_of_isPBasis m hv

theorem Form.IsChart.dim_eq [X.Integral] {s : X.Form} (h : s.IsChart) {x : X.Point} (hx : s.val ∉ x.ideal) {y : Fin d → s.Chart}
    (b : IsPBasis p y) : X.dim = d := by
  have n : s.val ∉ X.generic.ideal := fun m => hx (generic_le x m)
  let := (X.generic.germ n).toAlgebra
  have := h.isAffine.isLocalization n
  rw [X.generic.dim_of_isPBasis (fun y _ => generic_le y) (b.localization (Form.prime n).asIdeal.primeCompl), dim_generic]

theorem PBasis.eq_dim [X.Integral] (B : X.PBasis p d) {x : X.Point} (h : B.s.val ∉ x.ideal) : d = X.dim :=
  (B.eq_dim_of_isMin (fun y _ => generic_le y) fun m => h (generic_le x m)).trans dim_generic

end RamanujanBound.Variety
