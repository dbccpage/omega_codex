import Gln.Results.AllFields.AdelicFamilies.Values

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix Topology
open scoped Classical nonZeroDivisors

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Fam
open RamanujanSelberg (G Pl Ad blockScalarDiagonal finitePlaceEmbedding KO Unif)
open AutomorphicRepresentation (InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion rt)

variable {F : Type} [Field F] [NumberField F]

open GeneralLinearForms.MainStatements₂ (HasLevel FiniteLevel)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsSmooth)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)

variable {𝔫 𝔠 𝔠' 𝔞 𝔞' 𝔟 : Ideals F} {I : Ideal (𝓞 F)} {χ : Ideal (𝓞 F) →* ℂ} {k : RealPlace F → ℤ} {μ : InfinitePlace F → ℂ} {f : Ideals F → Pt F → ℂ} {φ : G F 2 → ℂ}

theorem lift_smul (c : ℂ) (u : Pt F → ℂ) (x) : lift k (c • u) x = c * lift k u x := by
  rw [lift, lift]
  split_ifs
  · exact mul_left_comm _ _ _
  · exact (mul_zero c).symm
theorem law_lift (g : Geometry F k) (hn : 𝔫.val = I) (L : IsForm I χ k μ f) {γ} (p : AdelicLinks 𝔫 𝔠 𝔞 𝔟 (fi γ)) (s : Positive (arch γ)) (x) :
    χ (num 𝔠) * lift k (f 𝔞) (arch γ * x) = lift k (f 𝔟) x := by
  rw [← L.law _ 𝔞 𝔟 γ ((links_iff hn p.int.val γ).2 ⟨p, s⟩), lift_smul, g.left _ _ _ s]
theorem well (g : Geometry F k) (hn : 𝔫.val = I) (L : IsForm I χ k μ f) {h y γ γ'} (p : AdelicLinks 𝔫 𝔠 𝔞 1 (fi γ * y)) (s : Positive (arch γ * h))
    (p' : AdelicLinks 𝔫 𝔠' 𝔞' 1 (fi γ' * y)) (s' : Positive (arch γ' * h)) : χ (num 𝔠) * lift k (f 𝔞) (arch γ * h) = χ (num 𝔠') * lift k (f 𝔞') (arch γ' * h) := by
  obtain ⟨m, hm⟩ := approx (𝔠 * 𝔫) ((fi γ * y).val 1 1)
  have a : MemIdealClosure 𝔠 (ιu m).val := ((MemIdealClosure.drop p.lev hm.cast).add p.d).of_eq (sub_add_cancel _ _)
  have c : MemIdealClosure 𝔫 ((ιu m).val - 1) := ((MemIdealClosure.drop p.int hm).add p.one).of_eq (sub_add_sub_cancel _ _ _)
  have P : AdelicLinks 𝔫 (𝔠' * (idealOfIdele (ιu m) / 𝔠)) 𝔞' 𝔞 (fi (blockScalarDiagonal 2 m * γ' * γ⁻¹)) := by
    have e : fi γ' * y * (blockScalarDiagonal 2 (ιu m) * (fi γ * y)⁻¹) = blockScalarDiagonal 2 (ιu m) * fi γ' * (fi γ)⁻¹ := by rw [← mul_assoc, ← scalarDiagonal_mul_comm_two]; group
    rw [map_mul, map_mul, map_inv, generalLinearGroup_map_diagonalUnit, ← e]
    exact p'.mul (p.inv a c)
  have Q : AdelicLinks 𝔫 (idealOfIdele (ιu m)) 𝔞' 𝔞' (fi (blockScalarDiagonal 2 m)) := by rw [generalLinearGroup_map_diagonalUnit]; exact AdelicLinks.scal p.lev c 𝔞'
  have q : Positive (arch (blockScalarDiagonal 2 m : GL (Fin 2) F)) := by rw [arch, generalLinearGroup_map_diagonalUnit]; exact positive_scalarMatrix _
  have e : arch (blockScalarDiagonal 2 m * γ' * γ⁻¹) * (arch γ * h) = arch (blockScalarDiagonal 2 m) * (arch γ' * h) := by
    rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_cancel_left, mul_assoc]
  have n : num (idealOfIdele (ιu m)) = num 𝔠 * num (idealOfIdele (ιu m) / 𝔠) := by rw [← num_mul p.int a.integral, mul_div_cancel]
  rw [← law_lift g hn L P (pos_left (e.symm ▸ pos_of q s') s), ← law_lift g hn L Q q (arch γ' * h), e, num_mul p'.int a.integral, n, map_mul χ, map_mul χ]
  ring
theorem exists_values (b : Basic F 2) (g : Geometry F k) (d : St_dihedral) (hn : 𝔫.val = I) (L : IsForm I χ k μ f) : ∃ φ, Values 𝔫 k f (fun 𝔠 => χ (num 𝔠)) φ := by
  choose γ 𝔠 𝔞 p s using exists_triple d (integral_of hn)
  refine ⟨fun x => χ (num (𝔠 (infPart x) (fin x))) * lift k (f (𝔞 (infPart x) (fin x))) (arch (γ (infPart x) (fin x)) * infPart x), fun h y γ' 𝔠' 𝔞' p' s' => ?_⟩
  simp only [map_mul, inf_jArch b, inf_jAf b, fin_jArch, fin_jAf, mul_one, one_mul]
  exact well g hn L (p h y) (s h y) p' s'

section
variable (b : Basic F 2) (d : St_dihedral) (hn : 𝔫.val = I) (V : Values 𝔫 k f (fun 𝔠 => χ (num 𝔠)) φ)
include b d hn V

theorem Values.inv : Invariant φ := fun δ x => by
  obtain ⟨γ, 𝔠, 𝔞, p, s⟩ := exists_triple d (integral_of hn) (infPart x) (fin x)
  have e : arch (γ * δ⁻¹) * (arch δ * infPart x) = arch γ * infPart x := by rw [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]
  rw [← split b x, rat_mul b, V _ _ γ 𝔠 𝔞 p s, V _ _ (γ * δ⁻¹) 𝔠 𝔞 (by rwa [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]) (e.symm ▸ s), e]
theorem Values.right {κ} (P : AdelicLinks 𝔫 𝔠 1 1 κ) (x) : φ (x * finiteAdelicInclusion κ) = χ (num 𝔠) * φ x := by
  obtain ⟨γ, 𝔡, 𝔞, p, s⟩ := exists_triple d (integral_of hn) (infPart x) (fin x)
  rw [← split b x, mul_assoc, ← map_mul, V _ _ γ 𝔡 𝔞 p s, V _ _ γ _ 𝔞 (by rw [← mul_assoc]; exact p.mul P) s]
  show χ (num (𝔡 * 𝔠)) * _ = _ * (χ (num 𝔡) * _)
  rw [num_mul p.int P.int, map_mul χ]
  ring
theorem Values.fixed : Fixed 𝔫 φ := fun κ P x => by rw [V.right b d hn P, num_one, map_one, one_mul]
theorem Values.adelises : Adelises I k f φ := ⟨((fixed_iff b hn φ).1 (V.fixed b d hn)).2, fun 𝔞 t ht x s => by
  have := V x (blockScalarDiagonal 1 t) 1 1 𝔞 (by rw [map_one, one_mul]; exact AdelicLinks.diag (integral_of hn) t (by rw [fractionalIdeal_iff.2 ht, div_one])) (by rwa [map_one, one_mul])
  simpa only [num_one, map_one, one_mul] using this⟩
theorem Values.centre_fin {c : (FiniteAdeleRingOf F)ˣ} (hc : MemIdealClosure 𝔫 (c.val - 1)) (x) : φ (blockScalarDiagonal 2 (zf c) * x) = χ (num (idealOfIdele c)) * φ x := by
  rw [scalarDiagonal_mul_comm_two, scalar_finiteIdele b, V.right b d hn (AdelicLinks.scal (integral_of hn) hc 1)]
theorem Values.centre_inf (g : Geometry F k) (z : (Ad F)ˣ) (x) :
    φ (blockScalarDiagonal 2 z * x) = (∏ w, (SignType.sign ((fs z.val).1 w) : ℂ) ^ k w) * φ (blockScalarDiagonal 2 (zf (Units.map sn.toMonoidHom z)) * x) := by
  rw [scalar_eq_arch_mul_finite b z, mul_assoc, ← scalar_finiteIdele b]
  generalize blockScalarDiagonal 2 (zf (Units.map sn.toMonoidHom z)) * x = x
  obtain ⟨γ, 𝔠, 𝔞, p, s⟩ := exists_triple d (integral_of hn) (infPart x) (fin x)
  have e (u : (InfiniteAdeleSpace F)ˣ) : arch γ * (blockScalarDiagonal 2 u * infPart x) = blockScalarDiagonal 2 u * (arch γ * infPart x) := by rw [← mul_assoc, ← scalarDiagonal_mul_comm_two, mul_assoc]
  rw [← split b x, ← mul_assoc, ← map_mul, V _ _ γ 𝔠 𝔞 p s, V _ _ γ 𝔠 𝔞 p ((e _).symm ▸ pos_of (positive_scalarMatrix _) s), e, (g.weighted _).2.2, mul_left_comm]
  rfl

theorem Values.eigen {𝕜 : Type} [RCLike 𝕜] {j : GL (Fin 2) 𝕜 →* G F 2} {S : Submodule ℂ (G F 2 → ℂ)} (T : Module.End ℂ S) (hT : ∀ ψ, (T ψ).1 = laplacian j ψ.1)
    (hS : ∀ 𝔞 y, (fun x => up (lift k (f 𝔞)) (y * x)) ∈ S) (hj : ∀ y, laplacian j (up (slice φ y)) = up (slice (laplacian j φ) y)) {c : ℂ}
    (h : ∀ 𝔞, laplacian j (up (lift k (f 𝔞))) = c • up (lift k (f 𝔞))) : laplacian j φ = c • φ := funext fun x => by
  obtain ⟨γ, a, 𝔞, s⟩ := V.sum d (integral_of hn) (fin x)
  let ψ (i : Set (RealPlace F)) : S := ⟨_, hS (𝔞 i) (jArch (arch (γ i)))⟩
  have e (i) : T (ψ i) = c • ψ i := Subtype.ext ((hT _).trans (funext fun z => by
    refine Eq.trans ?_ (congrFun (h (𝔞 i)) (jArch (arch (γ i)) * z))
    simp only [ψ, laplacian, RamanujanSelberg.lie, mul_assoc]))
  have u : up (slice φ (fin x)) = (∑ i, a i • ψ i : S).1 := funext fun z => by
    rw [s, up, Function.comp_apply, Finset.sum_apply, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = a i * lift k (f (𝔞 i)) (infPart (jArch (arch (γ i)) * z))
    rw [map_mul, inf_jArch b]; rfl
  have t : T (∑ i, a i • ψ i) = c • ∑ i, a i • ψ i := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, e, smul_comm]
  have := hj (fin x)
  rw [u, ← hT, t, Submodule.coe_smul, ← u] at this
  have r : c * φ (jArch (infPart x) * finiteAdelicInclusion (fin x)) = laplacian j φ (jArch (infPart x) * finiteAdelicInclusion (fin x)) := congrFun this x
  rw [split b] at r
  exact r.symm

theorem Values.aut (s : Slices F 2) (g : Geometry F k) (r : St_group) (L : IsForm I χ k μ f) : Aut φ ∧ Eigen μ φ := by
  have M (𝔞) := ((r F k μ _).1 (L.maass 𝔞)).2
  obtain ⟨S, hS, tr, ⟨T, hT⟩, pl⟩ := b.linear
  have m (𝔞 y) : (fun x => up (lift k (f 𝔞)) (y * x)) ∈ S := (tr _ ((hS _).2 ((b.smooth _).1.1 (M 𝔞).1.finite).1) y).2
  have E : Eigen μ φ := ⟨fun w => ((b.named _ pl).1 w).2.1.elim fun T hT => V.eigen b d hn T hT m (fun y => (slice_laplace b φ y).1 w) fun 𝔞 => (M 𝔞).2.1 w,
    fun w => ((b.named _ pl).2 w).2.1.elim fun T hT => V.eigen b d hn T hT m (fun y => (slice_laplace b φ y).2 w) fun 𝔞 => (M 𝔞).2.2 w⟩
  have sl (y) : Slice (slice φ y) := by
    obtain ⟨U, hU⟩ := s.space
    obtain ⟨γ, a, 𝔞, e⟩ := V.sum d (integral_of hn) y
    rw [e]
    exact (hU _).1 (U.sum_mem fun i _ => U.smul_mem _ ((hU _).2 (s.left _ _ (M _).1)))
  refine ⟨s.glue φ (V.inv b d hn) ((fixed_iff b hn φ).1 (V.fixed b d hn)).1 sl (g.finite φ (V.weighted b g d (integral_of hn))) ?_, E⟩
  have sm : φ ∈ S := (hS φ).2 ((b.smooth φ).2.2.2.2 fun y => (sl y).smooth)
  have t : total φ ∈ Submodule.span ℂ {φ} := add_mem
    (sum_mem fun w _ => by rw [E.1]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self φ))
    (sum_mem fun w _ => by rw [E.2]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self φ))
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {φ}) (Submodule.span_le.2 (Set.range_subset_iff.2 fun n => ?_))
  induction n with
  | zero => exact Submodule.mem_span_singleton_self φ
  | succ n ih =>
    obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 ih
    have : total (c • φ) = c • total φ := by rw [← hT ⟨φ, sm⟩, ← Submodule.coe_smul, ← map_smul, hT]; rfl
    rw [Function.iterate_succ_apply', ← e, this]
    exact Submodule.smul_mem _ _ t
end

end MainClauses.ArithmeticGeometry.Congruence.Fam
