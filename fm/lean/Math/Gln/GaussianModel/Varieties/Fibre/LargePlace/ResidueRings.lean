import Gln.GaussianModel.Varieties.Fibre.LargePlace.PermutationVanishing
import Gln.GaussianModel.Cohomology.Rank.Action

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Topology RamanujanBound Function Finset GaussianCohomology GaussianFoundations.Laurent Contract MulOpposite

variable {A F R κ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar]

open Classical in
theorem exists_ultrafilter {I : Type} (s : I → Finset ℕ) (prime : ∀ j : Σ i, s i, j.2.1.Prime) (𝔭 : Ideal (I → A)) [h : 𝔭.IsPrime] (mem : (fun i => ∏ p ∈ s i, (p : A)) ∈ 𝔭) :
    ∃ V : Ultrafilter (Σ i, s i), ∀ U, U ∈ V ↔ (fun i => ∏ p : s i with ⟨i, p⟩ ∈ U, (p : A)) ∈ 𝔭 := by
  let f (U : Set (Σ i, s i)) (i) : A := ∏ p : s i with ⟨i, p⟩ ∈ U, (p : A)
  have split (U V : Set _) : f U = f (U ∩ V) * f (U \ V) := funext fun i => by
    simp only [f, Pi.mul_apply, prod_filter, ← prod_mul_distrib]; exact prod_congr rfl fun p _ => by by_cases k : ⟨i, p⟩ ∈ V <;> simp [k]
  have apart {U V} (d : Disjoint U V) (a : f U ∈ 𝔭) (b : f V ∈ 𝔭) : False := by
    choose x y z using fun i => show IsCoprime (f U i) (f V i) from .prod_left fun p m => .prod_right fun q n => Nat.Coprime.cast <|
      (Nat.coprime_primes (prime ⟨i, p⟩) (prime ⟨i, q⟩)).2 fun z => d.ne_of_mem (mem_filter.1 m).2 (mem_filter.1 n).2 (congrArg _ (Subtype.ext z))
    exact 𝔭.one_notMem (Set.mem_of_eq_of_mem (funext z).symm (add_mem (𝔭.mul_mem_left x a) (𝔭.mul_mem_left y b)))
  have all : f .univ ∈ 𝔭 := by simpa [f, prod_attach _ Nat.cast] using mem
  exact ⟨.ofComplNotMemIff ⟨{U | f U ∈ 𝔭}, all, fun {U V} m l => Set.mem_of_eq_of_mem (s := 𝔭) (split V U) (𝔭.mul_mem_right _ (by rwa [Set.inter_eq_right.2 l])),
    fun {U V} a b => (h.mem_or_mem (Set.mem_of_eq_of_mem (s := 𝔭) (split U V).symm a)).resolve_right (apart Set.disjoint_sdiff_left · b)⟩ fun U =>
      ⟨Or.resolve_right (by simpa [← Set.compl_eq_univ_sdiff] using h.mem_or_mem (Set.mem_of_eq_of_mem (s := 𝔭) (split .univ U).symm all)), apart disjoint_compl_right⟩, fun _ => .rfl⟩

variable [OpField R] [Algebra Qbar R] [OpField F] [Algebra Qbar F] {γ : Germs F R} [Ring κ] [Algebra Qbar κ] [Norm κ] [Neumann κ] {v : Place A} (res : v.O →ₐ[Qbar] κᵐᵒᵖ)

def number : (v.I → A) →+* κᵐᵒᵖ := (res.toRingHom.comp (v.mat .one)).comp (RingHom.pi fun i => (algebraMap A _).comp (Pi.evalRingHom _ i))

theorem number_apply (c) : number res c = res (v.mat .one (c · • 1)) := congrArg (res <| v.mat .one ·) (funext fun i => Algebra.algebraMap_eq_smul_one (c i))

set_option maxHeartbeats 600000 in
theorem isLargePrimePlace_of (one : v.q = 1) (scale : Tendsto v.N v.filter (γ.filter.map γ.n)) (kill : res v.π = 0) (coef : R →ₐ[Qbar] v.Coef) (prime : (RingHom.ker (number res)).IsPrime)
    (field : ∀ᶠ p : ℕ in atTop, ∀ _ : Fact p.Prime, ∃ _ : Algebra A (ZMod p), IsResidue (ZMod p) (p : A)) {τ : ℝ} (pos : 0 < τ) (lt : τ < 1)
    (near : ∀ h > 0, number res (fun i => (∏ p ∈ Ioc ⌊(τ - h) * v.N i⌋₊ ⌊(τ + h) * v.N i⌋₊ with p.Prime, p : ℕ)) = 0) : IsLargePrimePlace γ v := by
  classical
  obtain ⟨D, field⟩ := eventually_atTop.1 field
  let s (i) := (Icc D (v.N i)).filter fun p : ℕ => p.Prime ∧ τ / 2 * v.N i ≤ p
  have window {ε : ℝ} (l : 0 < ε) : number res (fun i => ∏ p ∈ s i with |(p : ℕ) / v.N i - τ| ≤ ε, (p : A)) = 0 := by
    obtain ⟨h, ph, l⟩ := exists_between (lt_min l (lt_min (half_pos pos) (sub_pos.2 lt)))
    simp only [lt_min_iff] at l
    obtain ⟨c, eq⟩ := skolem.1 <| (((tendsto_natCast_atTop_atTop.comp v.tendsto_N).const_mul_atTop (half_pos pos)).eventually_ge_atTop D).mono fun i big =>
      prod_dvd_prod_of_subset {p ∈ Ioc ⌊(τ - h) * v.N i⌋₊ ⌊(τ + h) * v.N i⌋₊ | p.Prime} {p ∈ s i | |(p : ℕ) / v.N i - τ| ≤ ε} (Nat.cast : ℕ → A) fun p m => by
        have n : (0 : ℝ) < v.N i := mod_cast v.pos i
        rw [mem_filter, mem_Ioc, Nat.floor_lt (by nlinarith), Nat.le_floor_iff (by positivity)] at m
        simp only [s, mem_filter, mem_Icc, ← Nat.cast_le (α := ℝ), abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ n, div_le_iff₀ n, m.2, true_and, comp_apply] at big ⊢
        and_intros <;> nlinarith
    rw [number_apply, v.mat_congr .one (n := fun i => (_ * c i) • 1) (eq.mono fun _ z => congrArg (· • 1) z), ← number_apply]
    exact ((number res).map_mul _ c).trans (mul_eq_zero_of_left (by simpa using near h ph) _)
  have sure (j : Σ i, s i) := mem_filter.1 j.2.2
  obtain ⟨V, iff⟩ := exists_ultrafilter s (sure · |>.2.1) (RingHom.ker (number res))
    (Ideal.mem_of_dvd _ (pi_dvd_iff.2 fun _ => prod_dvd_prod_of_subset _ _ _ (filter_subset ..)) (window one_pos))
  let W : Primes v.toLocal := ⟨s, (sure · |>.2.1), V, fun U m => V.compl_notMem_iff.1 fun k => (RingHom.ker (number res)).one_notMem <|
    .trans (congrArg res (v.mat_congr .one (Eventually.mono m fun i m => by simp [show i ∈ U from m]))) ((iff _).1 k)⟩
  let left : R →ₐ[Qbar] κ := (AlgHom.opComm (res.comp v.coefs.val)).comp coef
  let B := Subalgebra.centralizer Qbar (.range left)
  let χ : commutant v.toLocal →+* Bᵐᵒᵖ := .mk' ⟨⟨fun x => op ⟨(res x).unop, Set.forall_mem_range.2 fun r => ((Commute.map (x.2 _ (coef r).unop.2) res).unop :)⟩,
    unop_injective (Subtype.ext (by simp))⟩, fun _ _ => unop_injective (Subtype.ext (by simp))⟩ fun _ _ => unop_injective (Subtype.ext (by simp))
  obtain ⟨K, φ, ψ, l, r⟩ := Pairing.exists_wild ⟨left, B.val, fun r b => b.2 _ ⟨r, rfl⟩⟩
  refine ⟨one, scale, W, ⟨⟨K⟩, ⟨K.Joint⟩, K.pair, (φ.op.comp res).toRingHom, ψ.op.toRingHom.comp χ, fun x => (r (χ x).unop).symm, fun r => ⟨(coef r).unop, l r⟩,
    fun c h => ?_, fun a => .trans (congrArg ψ (Subtype.ext ?_)) (ψ.commutes _), fun j => field _ (mem_Icc.1 (sure j).1).1 _⟩, by simp [kill],
    ⟨⌈2 / τ⌉₊, fun j => ⟨(mem_Icc.1 (sure j).1).2, Nat.cast_le (α := ℝ).1 ?_⟩⟩, τ, ⟨pos, lt.le⟩, Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε l => (iff _).2 ?_⟩
  · have : number res c = 0 := by
      refine Ideal.mem_of_dvd (RingHom.ker (number res)) ?_ ((iff _).1 h)
      refine pi_dvd_iff.2 fun i => prod_dvd_of_coprime (fun p _ q _ n => ((Nat.coprime_primes (W.prime ⟨i, p⟩) (W.prime ⟨i, q⟩)).2 (Subtype.coe_ne_coe.2 n)).cast) fun p k => ?_
      simp only [mem_filter] at k; exact k.2
    rw [number_apply] at this
    exact (congrArg ψ.op (show χ (inside _ .one (c · • 1)) = 0 from unop_injective (Subtype.ext (congrArg unop this)))).trans (map_zero _)
  · exact congrArg unop ((congrArg res (.trans (congrArg (v.mat .one) (by ext; simp)) (v.mat_const a))).trans (res.commutes _))
  · push_cast; grw [← Nat.le_ceil, show (W.p j : ℝ) ≥ _ from (sure j).2.2]; exact le_of_eq (by field_simp)
  · exact .trans (congrArg _ (funext fun i => by simp only [prod_filter]; rw [← prod_coe_sort (s i)]; rfl)) (window l)

end GaussianVarieties.Fibre
