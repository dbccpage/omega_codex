import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
open scoped Classical
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeProjectionAwayFactor
variable {Λ Λ' 𝒢 : Type} [CommRing Λ] [CommRing Λ'] [Group 𝒢]
structure Idem (e : 𝒢 →* 𝒢) : Prop where
  idem : ∀ g, e (e g) = e g
  comm : ∀ g h, e h = 1 → e g * h = h * e g
variable {e : 𝒢 →* 𝒢} (he : Idem e)
include he
theorem e_inv_e_mul_eq_one (g : 𝒢) : e ((e g)⁻¹ * g) = 1 := by rw [map_mul, map_inv, he.idem, inv_mul_cancel]
def proj : 𝒢 →* 𝒢 where
  toFun g := (e g)⁻¹ * g
  map_one' := by simp
  map_mul' g h := by
    have := he.comm h⁻¹ _ (e_inv_e_mul_eq_one he g)
    rw [map_inv] at this
    rw [map_mul, mul_inv_rev]
    calc (e h)⁻¹ * (e g)⁻¹ * (g * h) = ((e h)⁻¹ * ((e g)⁻¹ * g)) * h := by group
      _ = _ := by rw [this]; group
theorem proj_ap (g : 𝒢) : proj he g = (e g)⁻¹ * g := rfl
theorem e_proj (g : 𝒢) : e (proj he g) = 1 := e_inv_e_mul_eq_one he g
theorem proj_fix {g : 𝒢} (h : e g = 1) : proj he g = g := by rw [proj_ap, h, inv_one, one_mul]
theorem proj_e (g : 𝒢) : proj he (e g) = 1 := by rw [proj_ap, he.idem, inv_mul_cancel]
theorem e_mul (g : 𝒢) : e g * proj he g = g := by rw [proj_ap]; group
theorem mul_e (g : 𝒢) : proj he g * e g = g := by rw [← he.comm g _ (e_proj he g), e_mul]
variable (f : Λ →+* Λ')
def phi : MonoidAlgebra Λ 𝒢 →+* MonoidAlgebra Λ' 𝒢 :=
  (MonoidAlgebra.mapDomainRingHom Λ' (proj he)).comp (MonoidAlgebra.mapRingHom 𝒢 f)
theorem phi_single (g : 𝒢) (c : Λ) : phi he f (MonoidAlgebra.single g c) = MonoidAlgebra.single (proj he g) (f c) := by
  simp [phi]
theorem phi_fix (x : MonoidAlgebra Λ 𝒢) (hx : ∀ g ∈ x.coeff.support, e g = 1) :
    phi he f x = MonoidAlgebra.mapRingHom 𝒢 f x := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single x]
  rw [Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [phi_single, proj_fix he (hx g hg)]
  simp
theorem phi_supp (x : MonoidAlgebra Λ 𝒢) : ∀ g ∈ (phi he f x).coeff.support, g ∈ e.ker := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht =>
    intro g hg
    rw [map_add, MonoidAlgebra.coeff_add] at hg
    rcases Finset.mem_union.1 (Finsupp.support_add hg) with h | h
    exacts [hs g h, ht g h]
  | single h c =>
    intro g hg
    rw [phi_single, MonoidAlgebra.coeff_single] at hg
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hg)]
    exact e_proj he h
theorem phi_comm (g : 𝒢) (x : MonoidAlgebra Λ 𝒢) :
    MonoidAlgebra.single (e g) 1 * phi he f x = phi he f x * MonoidAlgebra.single (e g) 1 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => rw [map_add, mul_add, add_mul, hs, ht]
  | single h c =>
    rw [phi_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, he.comm g _ (e_proj he h), one_mul, mul_one]
structure Fit (K : Subgroup 𝒢) (L : Level Λ' 𝒢) : Prop where
  fw : ∀ k ∈ K, proj he k ∈ L.K
  bw : ∀ k ∈ L.K, proj he k ∈ K
  chi : ∀ k : L.K, e k.1 = 1 → L.χ k = 1
variable {he} {K : Subgroup 𝒢} {L : Level Λ' 𝒢}
omit he in
theorem triv_chi (k : (Level.triv Λ K).K) : ((Level.triv Λ K).χ k).val = 1 := rfl
omit he in
theorem gen_mem (k : L.K) : MonoidAlgebra.single k.1 (1 : Λ') - MonoidAlgebra.single 1 (L.χ k).val ∈ L.ideal :=
  Ideal.subset_span ⟨k, rfl⟩
theorem phi_ideal (h : Fit he K L) {x : MonoidAlgebra Λ 𝒢} (hx : x ∈ (Level.triv Λ K).ideal) : phi he f x ∈ L.ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have := gen_mem (L := L) ⟨proj he k.1, h.fw _ k.2⟩
    rw [h.chi _ (e_proj he _)] at this
    simpa [triv_chi, phi_single] using this
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact L.ideal.mul_mem_left _ hx
theorem phi_hecke (h : Fit he K L) {t : MonoidAlgebra Λ 𝒢} (ht : t ∈ (Level.triv Λ K).hecke) : phi he f t ∈ L.hecke := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have h1 : proj he k.1 ∈ K := h.bw _ k.2
    have h2 : proj he k.1 ∈ L.K := by
      have := h.fw _ h1
      rwa [proj_fix he (e_proj he _)] at this
    have h3 : e k.1 ∈ L.K := by
      have : e k.1 = k.1 * (proj he k.1)⁻¹ := by rw [eq_mul_inv_iff_mul_eq, e_mul]
      rw [this]; exact mul_mem k.2 (inv_mem h2)
    have h4 : L.χ k = L.χ ⟨_, h3⟩ := by
      have : k = ⟨_, h3⟩ * ⟨_, h2⟩ := Subtype.ext (e_mul he k.1).symm
      conv_lhs => rw [this]
      rw [map_mul, h.chi ⟨_, h2⟩ (e_proj he _), mul_one]
    have a1 := phi_ideal f h (ht _ (gen_mem (L := Level.triv Λ K) ⟨_, h1⟩))
    have a2 := gen_mem (L := L) ⟨_, h3⟩
    have e1 : (MonoidAlgebra.single k.1 (1 : Λ') - MonoidAlgebra.single 1 (L.χ k).val) * phi he f t =
        MonoidAlgebra.single (e k.1) 1 * ((MonoidAlgebra.single (proj he k.1) (1 : Λ') - 1) * phi he f t) +
        phi he f t * (MonoidAlgebra.single (e k.1) (1 : Λ') - MonoidAlgebra.single 1 (L.χ ⟨_, h3⟩).val) := by
      rw [mul_sub (phi he f t), ← phi_comm, ← mul_assoc, mul_sub, MonoidAlgebra.single_mul_single, e_mul, h4, mul_one, mul_one,
        sub_mul, sub_mul]
      have : phi he f t * MonoidAlgebra.single 1 (L.χ ⟨_, h3⟩).val = MonoidAlgebra.single 1 (L.χ ⟨_, h3⟩).val * phi he f t :=
        (Algebra.commutes (L.χ ⟨_, h3⟩).val (phi he f t)).symm
      rw [this]; abel
    show _ * _ ∈ _
    rw [e1]
    refine add_mem (L.ideal.mul_mem_left _ ?_) (L.ideal.mul_mem_left _ a2)
    simpa [triv_chi, phi_single, proj_fix he (e_proj he _), MonoidAlgebra.one_def] using a1
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact L.ideal.mul_mem_left _ hx
theorem phi_sub (hK : ∀ g, e g ∈ K) (x : MonoidAlgebra Λ 𝒢) :
    phi he f x - MonoidAlgebra.mapRingHom 𝒢 f x ∈ (Level.triv Λ' K).ideal := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, add_sub_add_comm]; exact add_mem hs ht
  | single h c =>
    have a := (Level.triv Λ' K).ideal.mul_mem_left (MonoidAlgebra.single (proj he h) (f c))
      (gen_mem (L := Level.triv Λ' K) ⟨_, hK h⟩)
    have := neg_mem a
    simpa [triv_chi, phi_single, mul_sub, MonoidAlgebra.single_mul_single, mul_e] using this
variable {T : Type} [CommRing T] [Algebra Λ T]
def projectedHeckeAction {L : Level Λ 𝒢} (h : Fit he K L) (a : (Level.triv Λ K).Act T) : L.Act T where
  op t := phi he (RingHom.id Λ) (a.op t)
  mem t := phi_hecke _ h (a.mem t)
  add s t := by rw [← map_add, ← map_sub]; exact phi_ideal _ h (a.add s t)
  mul s t := by rw [← map_mul, ← map_sub]; exact phi_ideal _ h (a.mul s t)
  alg s := by
    have := phi_ideal (RingHom.id Λ) h (a.alg s)
    rw [map_sub] at this
    have e1 : phi he (RingHom.id Λ) (algebraMap Λ _ s) = algebraMap Λ _ s := by
      show phi he _ (MonoidAlgebra.single 1 s) = MonoidAlgebra.single 1 s
      rw [phi_single, map_one]; rfl
    rwa [e1] at this
theorem exists_projected_polynomial_action (h : Fit he K L) (a : (Level.triv Λ K).Act T) : ∃ a' : L.Act (MvPolynomial T Λ'),
    a'.op = ArithmeticGroupCohomology.polyOp (fun t => phi he f (a.op t)) ∧ ∀ t, a'.op (MvPolynomial.X t) = phi he f (a.op t) :=
  (ArithmeticGroupCohomology.actMk Λ' 𝒢 T L).1 _ (fun t => phi_hecke f h (a.mem t)) fun s t => by
    rw [← map_mul, ← map_mul, ← map_sub]
    refine phi_ideal f h ?_
    have := sub_mem (a.mul t s) (a.mul s t)
    rw [mul_comm t s] at this
    convert this using 1
    abel
theorem phi_op (h : Fit he K L) {y x : MonoidAlgebra Λ 𝒢} (hx : y - x ∈ (Level.triv Λ K).ideal)
    (hs : ∀ g ∈ x.coeff.support, e g = 1) : phi he f y - MonoidAlgebra.mapRingHom 𝒢 f x ∈ L.ideal := by
  rw [← phi_fix he f x hs, ← map_sub]; exact phi_ideal f h hx
end HeckeProjectionAwayFactor
end AutomorphicCohomology
