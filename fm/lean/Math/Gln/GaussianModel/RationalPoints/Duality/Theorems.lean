import Gln.GaussianModel.RationalPoints.Curves.LFunctionOrders
import Gln.GaussianModel.RationalPoints.Duality.MultiplicityCount
import Gln.GaussianModel.RationalPoints.Duality.DiscreteDecomposition
import Gln.GaussianModel.RationalPoints.Duality.Uniqueness

noncomputable section
namespace GaussianFoundations.Points.H1
open Zeros Integers ComplexConjugate Submodule
open Complex (I)
open scoped InnerProductSpace
variable {k : Type} [Field k] [Ground k] {L : Lin} [World L] [Module k L.M] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (h : H1 k N H)

def zRep : UnitaryFlowRepresentation Z H := ⟨h.U, h.U_mul, h.continuous⟩

theorem copies_eq (π : Irrep Z) : h.copies π = h.zRep.copies π.unitaryFactor₂ π.t :=
  Set.ext fun v => forall₂_congr fun z a => (UnitaryFlowRepresentation.mix_apply (π.matrix z) v a).symm.congr_right

theorem mult_eq (π : Irrep Z) : h.mult π = h.zRep.mult π.unitaryFactor₂ π.t := by rw [mult, copies_eq, span_eq]; rfl

theorem part_eq (π : Irrep Z) : h.part π = h.zRep.part π.unitaryFactor₂ π.t := by rw [part, copies_eq]; rfl

theorem eigen_eq_zero {s : ℂ} (n : s.re ≠ 1 / 2) : h.eigen s = 0 := by
  rw [eigen, Submodule.rank_eq_zero, span_eq_bot]
  intro v e
  simpa [norm_smul, Complex.norm_exp, UnitaryFlowRepresentation.sqrt_exp, -Flow.exp_real, -one_div, n.symm] using congr(‖$(e (Z.real 1))‖)

theorem eigen_eq (t : ℝ) : h.eigen (1 / 2 + t * I) = h.mult (.exponentialCharacter₅ Z t) := by
  rw [eigen, mult, ← (LinearEquiv.funUnique (Fin 1) ℂ H).rank_map_eq, map_span, LinearEquiv.coe_coe, LinearEquiv.image_eq_preimage_symm]
  refine congrArg (fun s : Set H => Module.rank ℂ (span ℂ s)) (Set.ext fun v => forall_congr' fun z => ?_)
  rw [show Complex.exp ((1 / 2 + t * I) * Z.pos z) = √(Z.exp z) • Complex.exp (t * Z.pos z * I) by
    simp [UnitaryFlowRepresentation.sqrt_exp, ← Complex.exp_add]; ring_nf, smul_assoc, smul_right_inj (Real.sqrt_pos.2 (Z.exp_pos z)).ne']
  simp [Irrep.matrix]

variable {h} {S : Spectrum Z} {ω ω' : H →ₗ[ℂ] H →ₗ[ℂ] ℂ} {ε ε' : ℝ}

theorem dense_parts (B : h.zRep.Bessel S) : Dense ((⨆ π, h.part π : Submodule ℂ H) : Set H) :=
  have := h.complete
  B.dense fun σ i t => le_iSup_of_le (σ.irrep i t) (by rw [part_eq, UnitaryFlowRepresentation.part_congr (Irrep.irreducible_unitaryRep _) i (by simp)]; rfl)

variable [Sheaves L] [Places L] [Integers.Large L] (orders : S.Orders N) (cup : h.zRep.Cup S ω ε)

include orders in
theorem eigen_of_mult {r : Cardinal → Cardinal → Prop} (zero : r 0 0) (all : ∀ {π m}, HasOrder N π m → r (h.mult π) m) (s) :
    r (h.eigen s) (analyticOrderNatAt completedRiemannZeta s) := by
  rcases ne_or_eq s.re (1 / 2) with n | e
  · rwa [h.eigen_eq_zero n, order_completedZeta_eq_zero n, Nat.cast_zero]
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, s = 1 / 2 + t * I := ⟨s.im, by simp [Complex.ext_iff, e]⟩
  rw [eigen_eq, order_completedZeta]
  exact all ((orders ..).2 (by simp [S.zeta]))

include orders cup in
theorem theoremB_of_cup (lie : Z.Lie) : h.TheoremB := by
  have := h.complete
  have le {π m} (o : HasOrder N π m) : h.mult π ≤ m := by
    obtain ⟨n, e, le⟩ := cup.mult_le π.irreducible_unitaryRep π.t
    rw [(orders ..).1 o] at le
    rw [mult_eq, e]
    exact mod_cast le
  exact ⟨dense_parts cup.bessel, existsUnique_hasOrder N lie, le, eigen_of_mult orders le_rfl le⟩

include orders cup in
theorem theoremD_of_cup (one : RationalPointsTheorem k N) (sharp : ∀ u, ∃ P, h.Sharp P u) (C : CurveOf k N) (e : Presentation (line (k := k)))
    (vol : h.IsCup ω ε) : h.RationalPointsDuality := by
  have := h.complete
  have all {ω' ε'} (b : h.IsCup ω' ε') : h.zRep.Cup S ω' ε' := ⟨b.sign, by simpa only [vol.eq one sharp C e b] using cup.hodge⟩
  refine ⟨⟨C⟩, sharp, ⟨ω, ε, vol⟩, fun a b => UnitaryFlowRepresentation.form_unique a.sign b.sign (a.eq one sharp C e b), fun b => (all b).translate, fun b => ?_⟩
  obtain ⟨J, star, le, comm⟩ := (all b).exists_star
  refine ⟨J, star, le, comm, fun π π' m c o x y => ?_⟩
  obtain ⟨t, char⟩ := Irrep.isConjugate_iff.1 c
  rw [← URep.bar_char] at char
  rw [mult_eq] at x y
  rw [t, UnitaryFlowRepresentation.mult_congr π'.irreducible_unitaryRep π.irreducible_unitaryRep.bar char] at y
  rw [part_eq, part_eq, t, UnitaryFlowRepresentation.part_congr π'.irreducible_unitaryRep π.irreducible_unitaryRep.bar char]
  exact (all b).quaternions π.irreducible_unitaryRep star le ((orders ..).1 o) x y

include orders cup in
theorem theoremC_of_cup (B : h.TheoremB) (D : h.RationalPointsDuality) (vectors : ∀ χ t, S.m χ t ≠ 0 → ∃ (σ : URep Z) (s : ℝ), σ.Irreducible ∧
    (σ.char = χ ∧ s = t ∨ star σ.char = χ ∧ -s = t) ∧ h.zRep.Attains S σ s) : h.ZerosArePoints₂ := by
  have := h.complete
  have eq {π m} (o : HasOrder N π m) : h.mult π = m := by
    rcases eq_or_ne m 0 with rfl | ne
    · simpa using B.le o
    have o := (orders ..).1 o
    obtain ⟨σ, s, i, same, a⟩ := vectors π.unitaryFactor₂.char π.t (by simpa [o])
    obtain ⟨n, e, x, y⟩ := cup.mult_eq i a
    rw [mult_eq]
    rcases same with ⟨c, t⟩ | ⟨c, t⟩ <;> rw [← c, ← t] at o
    · rw [← UnitaryFlowRepresentation.mult_congr i π.irreducible_unitaryRep c, ← t, x]; exact mod_cast e.symm.trans o
    · rw [S.conj] at o
      rw [← UnitaryFlowRepresentation.mult_congr i.bar π.irreducible_unitaryRep (by simpa), ← t, y]; exact mod_cast e.symm.trans o
  refine ⟨eq, eigen_of_mult orders rfl eq, fun b => ?_⟩
  obtain ⟨J, star, le, -, parts⟩ := D.star b
  have c : Continuous J := AddMonoidHomClass.continuous_of_bound J 1 (by simpa)
  have ker : ⨆ π, h.part π ≤ LinearMap.ker ((J.comp J : H →ₗ[ℂ] H) + .id) := iSup_le fun π u mem => by
    obtain ⟨π', c⟩ := π.exists_isConjugate
    obtain ⟨m, o, -⟩ := B.order π
    have o' : HasOrder N π' m := by rwa [orders, (Irrep.isConjugate_iff.1 c).1, (Irrep.isConjugate_iff.1 c).2, S.conj, ← orders]
    exact add_eq_zero_iff_eq_neg.2 ((parts π π' m c o (eq o) (eq o')).2 u (mem_sup_left mem)).2
  have sq : ∀ u, J (J u) = -u := B.discrete.induction (fun u m => eq_neg_of_add_eq_zero_left (ker m)) (isClosed_eq (c.comp c) continuous_neg)
  exact ⟨.ofSurjective ⟨J, fun u => (le u).antisymm (by simpa [sq] using le (J u))⟩ fun u => ⟨J (-u), (sq _).trans (neg_neg u)⟩, star, sq⟩

end GaussianFoundations.Points.H1
