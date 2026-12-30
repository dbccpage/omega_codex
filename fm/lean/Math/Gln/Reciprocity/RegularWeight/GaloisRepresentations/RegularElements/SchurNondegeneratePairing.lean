import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.GaloisModel
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Mathlib
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace EichlerShimuraIwahori.SchurSymmetricPairing
variable {K : Type} [Field K] {N : ℕ}

theorem schur [IsAlgClosed K] {H : Subgroup G} {ρ : G → GL (Fin N) K} (hI : Irr H ρ) (hN : 0 < N)
    {C : Matrix (Fin N) (Fin N) K} (hC : ∀ g ∈ H, (ρ g).val * C = C * (ρ g).val) : ∃ a : K, C = a • 1 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (Matrix.toLin' C)
  refine ⟨a, ?_⟩
  have hV : ∀ g ∈ H, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' C) a,
      (ρ g).val *ᵥ v ∈ Module.End.eigenspace (Matrix.toLin' C) a := by
    intro g hg v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hC g hg, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases hI _ hV with h | h
  · exact absurd h (Module.End.hasEigenvalue_iff.1 ha)
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ Module.End.eigenspace (Matrix.toLin' C) a := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [hv, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem unit_pair {ρ : G → GL (Fin N) K} (μ : G → K) (hμ0 : ∀ g, μ g ≠ 0) (σ : G → G)
    (A : GL (Fin N) K) (g : G) : IsUnit (μ g • (ρ (σ g)).val * A.val) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_smul]
  exact (((isUnit_iff_ne_zero.2 (hμ0 g)).pow _).mul
    ((Matrix.isUnit_iff_isUnit_det _).1 (ρ (σ g)).isUnit)).mul ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit)

theorem symPair [IsAlgClosed K] [CharZero K] (hodd : Odd N) {H : Subgroup G} {ρ : G → GL (Fin N) K} (hI : Irr H ρ)
    (σ : G → G) (hσ : ∀ g ∈ H, σ g ∈ H) (hσσ : ∀ g ∈ H, σ (σ g) = g) (μ : G → K) (hμ : ∀ g ∈ H, μ (σ g) = μ g)
    (hμ0 : ∀ g, μ g ≠ 0) (A : GL (Fin N) K)
    (hA : ∀ g ∈ H, μ g • ((ρ (σ g)).val * A.val * (ρ g).valᵀ) = A.val) : A.valᵀ = A.val := by
  have hN : 0 < N := hodd.pos
  have hAT : ∀ g ∈ H, μ g • ((ρ (σ g)).val * A.valᵀ * (ρ g).valᵀ) = A.valᵀ := by
    intro g hg
    have e := congrArg Matrix.transpose (hA (σ g) (hσ g hg))
    rw [hσσ g hg, hμ g hg, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose] at e
    rw [Matrix.mul_assoc]
    exact e
  have hAi : A.val * (A⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have comm : ∀ g ∈ H, (ρ g).val * ((A⁻¹).val * A.valᵀ)ᵀ = ((A⁻¹).val * A.valᵀ)ᵀ * (ρ g).val := by
    intro g hg
    have hU := unit_pair μ hμ0 σ A g (ρ := ρ)
    have e : (ρ g).valᵀ * ((A⁻¹).val * A.valᵀ) = ((A⁻¹).val * A.valᵀ) * (ρ g).valᵀ := by
      apply hU.mul_left_cancel
      calc μ g • (ρ (σ g)).val * A.val * ((ρ g).valᵀ * ((A⁻¹).val * A.valᵀ))
          = (μ g • ((ρ (σ g)).val * A.val * (ρ g).valᵀ)) * (A⁻¹).val * A.valᵀ := by
            simp only [Matrix.smul_mul, Matrix.mul_assoc]
        _ = A.valᵀ := by rw [hA g hg, hAi, Matrix.one_mul]
        _ = μ g • ((ρ (σ g)).val * A.valᵀ * (ρ g).valᵀ) := (hAT g hg).symm
        _ = μ g • (ρ (σ g)).val * A.val * ((A⁻¹).val * A.valᵀ * (ρ g).valᵀ) := by
            simp only [Matrix.smul_mul, ← Matrix.mul_assoc]
            simp only [Matrix.mul_assoc, hAi, Matrix.one_mul]
    have e2 := congrArg Matrix.transpose e
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using e2.symm
  obtain ⟨a, ha⟩ := schur hI hN comm
  have hB : (A⁻¹).val * A.valᵀ = a • 1 := by
    have := congrArg Matrix.transpose ha
    rwa [Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one] at this
  have hT : A.valᵀ = a • A.val := by
    calc A.valᵀ = A.val * ((A⁻¹).val * A.valᵀ) := by rw [← Matrix.mul_assoc, hAi, Matrix.one_mul]
      _ = a • A.val := by rw [hB, Matrix.mul_smul, Matrix.mul_one]
  have hdet : A.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero
  have ha2 : a * a = 1 := by
    have e : A.val = (a * a) • A.val := by
      calc A.val = (A.valᵀ)ᵀ := (Matrix.transpose_transpose _).symm
        _ = (a * a) • A.val := by rw [hT, Matrix.transpose_smul, hT, smul_smul]
    by_contra hne
    apply hdet
    have e3 : (a * a - 1) • A.val = 0 := by rw [sub_smul, ← e, one_smul, sub_self]
    rw [(smul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 hne)]
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    exact Matrix.det_zero
  rcases mul_self_eq_one_iff.1 ha2 with h | h
  · rw [hT, h, one_smul]
  · exfalso
    apply hdet
    have e := congrArg Matrix.det hT
    rw [Matrix.det_transpose, h, Matrix.det_smul, Fintype.card_fin, hodd.neg_one_pow, neg_one_mul] at e
    exact self_eq_neg.1 e

end EichlerShimuraIwahori.SchurSymmetricPairing
end
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace EichlerShimuraIwahori.SchurInertiaCentral

theorem schur {H : Type} [Group H] {n : ℕ} (σ : H →* Mat n ℂ) (ir : Irred σ) (A : Mat n ℂ)
    (hA : ∀ g, σ g * A = A * σ g) : ∃ c : ℂ, A = c • 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, ir.1⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  have st : ∀ g, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' A) μ, σ g *ᵥ v ∈ Module.End.eigenspace (Matrix.toLin' A) μ := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hA g, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases ir.2 _ st with h | h
  · exact absurd h (Module.End.hasEigenvalue_iff.1 hμ)
  · refine ⟨μ, Matrix.toLin'.injective (LinearMap.ext fun v => ?_)⟩
    have hv : v ∈ Module.End.eigenspace (Matrix.toLin' A) μ := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [hv, Matrix.toLin'_apply]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]

def weilDegreeHom (x : Pt) : x.W →* Multiplicative ℤ :=
  MonoidHom.mk' (fun w => Multiplicative.ofAdd (deg x.k x.P w)) fun a b => congrArg _ (WeilDeligneTheory.weil.mul x a a.2 b b.2)

theorem weil_commutator_mem_inertia (x : Pt) (w h : x.W) : ((w * h * w⁻¹ * h⁻¹ : x.W) : G) ∈ LocalInertiaGroup x.k x.P := by
  refine ((WeilDeligneTheory.weil.ker x _ (w * h * w⁻¹ * h⁻¹).2).1).1 ?_
  have e : weilDegreeHom x (w * h * w⁻¹ * h⁻¹) = 1 := by
    simp only [map_mul, map_inv]
    rw [mul_comm (weilDegreeHom x w) (weilDegreeHom x h)]
    group
  exact congrArg Multiplicative.toAdd e

theorem central (x : Pt) {n : ℕ} (σ : x.W →* Mat n ℂ) (ir : Irred σ) {M : Fld}
    (sm : ∀ g : x.W, (g : G) ∈ LocalInertiaGroup x.k x.P → (g : G) ∈ Gal M → σ g = 1)
    (nM : ∀ g h : G, h ∈ Gal M → g * h * g⁻¹ ∈ Gal M) (h : x.W) (hM : (h : G) ∈ Gal M) :
    ∃ c : ℂ, σ h = c • 1 := by
  refine schur σ ir _ fun w => ?_
  have tM : ((w * h * w⁻¹ * h⁻¹ : x.W) : G) ∈ Gal M := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    exact mul_mem (nM _ _ hM) (inv_mem hM)
  have t1 := sm _ (weil_commutator_mem_inertia x w h) tM
  have e : w * h = (w * h * w⁻¹ * h⁻¹) * h * w := by group
  rw [← map_mul, e, map_mul, map_mul, t1, one_mul]

end EichlerShimuraIwahori.SchurInertiaCentral
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace EichlerShimuraIwahori.ScalarUnitCharacter
variable {x : Pt} {n : ℕ} (σ : x.W →* Mat n ℂ) (hn : 0 < n) {M : Fld}

def scal (g : G) : ℂ := if hg : g ∈ x.W then σ ⟨g, hg⟩ ⟨0, hn⟩ ⟨0, hn⟩ else 0

variable {σ hn}
variable (cen : ∀ h : x.W, (h : G) ∈ Gal M → ∃ c : ℂ, σ h = c • 1)
include cen

theorem scal_spec {g : G} (hg : g ∈ x.W) (hM : g ∈ Gal M) : σ ⟨g, hg⟩ = scal σ hn g • 1 := by
  obtain ⟨c, hc⟩ := cen ⟨g, hg⟩ hM
  rw [scal, dif_pos hg, hc]
  simp

theorem scal_mul {a b : G} (ha : a ∈ x.W) (hb : b ∈ x.W) (hMa : a ∈ Gal M) (hMb : b ∈ Gal M) :
    scal σ hn (a * b) = scal σ hn a * scal σ hn b := by
  have e : σ ⟨a * b, mul_mem ha hb⟩ = σ ⟨a, ha⟩ * σ ⟨b, hb⟩ := by
    rw [← map_mul]; rfl
  rw [scal_spec cen _ (mul_mem hMa hMb), scal_spec cen ha hMa, scal_spec cen hb hMb, smul_mul_smul_comm, one_mul] at e
  have := congrFun (congrFun e ⟨0, hn⟩) ⟨0, hn⟩
  simpa using this

omit cen in
theorem scal_one_of {g : G} (hg : g ∈ x.W) (h1 : σ ⟨g, hg⟩ = 1) : scal σ hn g = 1 := by
  rw [scal, dif_pos hg, h1]
  simp

theorem scal_ne {g : G} (hg : g ∈ x.W) (hM : g ∈ Gal M) : scal σ hn g ≠ 0 := by
  intro h0
  have e := scal_mul (hn := hn) cen hg (inv_mem hg) hM (inv_mem hM)
  rw [mul_inv_cancel, h0, zero_mul, scal_one_of (hn := hn) (one_mem _) (by rw [← map_one σ]; rfl)] at e
  exact one_ne_zero e

theorem character_eq_dim_mul_scalar {g : G} (hg : g ∈ x.W) (hM : g ∈ Gal M) : WeilDeligneTheory.ch σ g = n * scal σ hn g := by
  rw [WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ hg]
  show (σ ⟨g, hg⟩).trace = _
  rw [scal_spec cen hg hM, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]

def weilScalarCharacter : (x.W ⊓ Gal M : Subgroup G) →* ℂˣ where
  toFun h := Units.mk0 (scal σ hn h) (scal_ne cen (Subgroup.mem_inf.1 h.2).1 (Subgroup.mem_inf.1 h.2).2)
  map_one' := Units.ext (scal_one_of (hn := hn) (one_mem _) (by rw [← map_one σ]; rfl))
  map_mul' a b := Units.ext (scal_mul cen (Subgroup.mem_inf.1 a.2).1 (Subgroup.mem_inf.1 b.2).1
    (Subgroup.mem_inf.1 a.2).2 (Subgroup.mem_inf.1 b.2).2)

theorem scal_zpow {g : G} (hg : g ∈ x.W) (hM : g ∈ Gal M) (m : ℤ) : scal σ hn (g ^ m) = scal σ hn g ^ m := by
  have := congrArg Units.val (map_zpow (weilScalarCharacter (hn := hn) cen) ⟨g, Subgroup.mem_inf.2 ⟨hg, hM⟩⟩ m)
  simpa [weilScalarCharacter] using this

end EichlerShimuraIwahori.ScalarUnitCharacter
end
end
section

open PadicHodge PadicHodge.G

noncomputable section
namespace EichlerShimuraIwahori.SemilinearQuotientAction
variable {p : ℕ} [Fact p.Prime]

def galoisSemilinearMap {V : Type} [AddCommGroup V] [Module ℂ_[p] V] (S : V →+ V) (g : Γ p)
    (h : ∀ (c : ℂ_[p]) v, S (c • v) = σC g c • S v) : V →ₛₗ[σC g] V :=
  { toFun := S, map_add' := S.map_add, map_smul' := h }

open Classical in
def quotAct {V : Type} [AddCommGroup V] [Module ℂ_[p] V] (G : Subgroup (Γ p)) (S : Γ p → V →+ V)
    (hS : ∀ g ∈ G, ∀ (c : ℂ_[p]) v, S g (c • v) = σC g c • S g v) (W : Submodule ℂ_[p] V)
    (hW : ∀ g ∈ G, ∀ v ∈ W, S g v ∈ W) (g : Γ p) : V ⧸ W →+ V ⧸ W :=
  if hg : g ∈ G then (W.mapQ W (galoisSemilinearMap (S g) g (hS g hg)) fun v hv => hW g hg v hv).toAddMonoidHom else 0

section
variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ_[p] V] {G : Subgroup (Γ p)}
  {S : Γ p → V →+ V} (hS : ∀ g ∈ G, ∀ (c : ℂ_[p]) v, S g (c • v) = σC g c • S g v)
  {W : Submodule ℂ_[p] V} (hW : ∀ g ∈ G, ∀ v ∈ W, S g v ∈ W)

include hS hW in
theorem sq_mk {g : Γ p} (hg : g ∈ G) (v : V) :
    quotAct G S hS W hW g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (S g v) := by
  simp [quotAct, hg, galoisSemilinearMap]

variable {y : ι → V} {e : ι → ℤ} (hy : ∀ g ∈ G, ∀ a, S g (y a) = eC g ^ e a • y a)

include hS hW hy in
theorem kl_q (Q : Submodule ℂ_[p] (ι → ℂ_[p]))
    (hQ : ∀ c a₀, ∑ a, c a • y a ∈ W → (∀ g ∈ G, ∀ a, σC g (c a) * eC g ^ e a = c a * eC g ^ e a₀) → c ∈ Q)
    (c : ι → ℂ_[p]) (hc : ∑ a, c a • y a ∈ W) : c ∈ Q := by
  have hsum : ∀ c : ι → ℂ_[p], ∑ a, c a • (Submodule.Quotient.mk (y a) : V ⧸ W) =
      Submodule.Quotient.mk (∑ a, c a • y a) := fun c => by
    change _ = W.mkQ _
    rw [map_sum]
    simp
  refine WeilDeligneTheory.S.mr (fun a => (Submodule.Quotient.mk (y a) : V ⧸ W)) G (quotAct G S hS W hW) ?_
    (fun g a => eC g ^ e a) (fun g a => zpow_ne_zero _ (cyclotomicCharacter_padicComplex_ne_zero g)) ?_ Q ?_ c ?_
  · intro g hg c v
    induction v using Submodule.Quotient.induction_on with
    | _ z => rw [← Submodule.Quotient.mk_smul, sq_mk hS hW hg, sq_mk hS hW hg, hS g hg,
        Submodule.Quotient.mk_smul]
  · intro g hg a
    rw [sq_mk hS hW hg, hy g hg, Submodule.Quotient.mk_smul]
  · intro c a₀ _ h1 h2
    refine hQ c a₀ ?_ h2
    rw [hsum, Submodule.Quotient.mk_eq_zero] at h1
    exact h1
  · rw [hsum, Submodule.Quotient.mk_eq_zero]; exact hc

include hS hW hy in
theorem kl_proj (hG : IsOpen (G : Set (Γ p))) (c : ι → ℂ_[p]) (hc : ∑ a, c a • y a ∈ W)
    (φ : ℤ → ℂ_[p]) : ∑ a, (c a * φ (e a)) • y a ∈ W := by
  let Q : Submodule ℂ_[p] (ι → ℂ_[p]) :=
    ⨅ φ : ℤ → ℂ_[p], W.comap (Fintype.linearCombination ℂ_[p] (fun a => φ (e a) • y a))
  have key := kl_q hS hW hy Q ?_ c hc
  · have := Submodule.mem_iInf _ |>.1 key φ
    rw [Submodule.mem_comap, Fintype.linearCombination_apply] at this
    simpa only [smul_smul] using this
  intro c a₀ hs he
  have z : ∀ a, e a ≠ e a₀ → c a = 0 := fun a ha =>
    (tate G hG (c a)).2 (e a₀ - e a) (sub_ne_zero.2 (Ne.symm ha)) fun g hg => by
      have h1 := he g hg a
      have h2 : eC g ^ e a ≠ 0 := zpow_ne_zero _ (cyclotomicCharacter_padicComplex_ne_zero g)
      rw [coe_epsL_zpow_eq_eC_zpow, zpow_sub₀ (cyclotomicCharacter_padicComplex_ne_zero g)]
      field_simp
      linear_combination h1
  refine Submodule.mem_iInf _ |>.2 fun φ => ?_
  rw [Submodule.mem_comap, Fintype.linearCombination_apply]
  have : ∑ a, c a • φ (e a) • y a = φ (e a₀) • ∑ a, c a • y a := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : e a = e a₀
    · rw [h, smul_comm]
    · simp [z a h]
  rw [this]
  exact W.smul_mem _ hs

include hS hW hy in
theorem kl_span (c : ι → ℂ_[p]) (hc : ∑ a, c a • y a ∈ W) :
    c ∈ Submodule.span ℂ_[p] {d | ∑ a, d a • y a ∈ W ∧
      ∃ k : ℤ, ∀ g ∈ G, ∀ a, σC g (d a) * eC g ^ e a = d a * eC g ^ k} :=
  kl_q hS hW hy _ (fun c a₀ hs he => Submodule.subset_span (by exact ⟨hs, e a₀, he⟩)) c hc

include hS hy in
theorem eig_sum (d : ι → ℂ_[p]) (k : ℤ) (hd : ∀ g ∈ G, ∀ a, σC g (d a) * eC g ^ e a = d a * eC g ^ k)
    {g : Γ p} (hg : g ∈ G) : S g (∑ a, d a • y a) = eC g ^ k • ∑ a, d a • y a := by
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hS g hg, hy g hg, smul_smul, hd g hg, smul_smul, mul_comm]

end
end EichlerShimuraIwahori.SemilinearQuotientAction

end
end
section

open PadicHodge PadicHodge.G PadicHodge.W Matrix

noncomputable section
namespace EichlerShimuraIwahori.SubrepresentationEigenbasis
variable {p : ℕ} [Fact p.Prime]

theorem inj_map {n n' : ℕ} (M : Matrix (Fin n) (Fin n') (Qp p)) (hM : Function.Injective M.mulVec)
    (f : Qp p →+* ℂ_[p]) : Function.Injective (M.map f).mulVec := by
  obtain ⟨g, hg⟩ := M.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hM)
  have hN : LinearMap.toMatrix' g * M = 1 := by
    have := congrArg LinearMap.toMatrix' hg
    rwa [show M.mulVecLin = Matrix.toLin' M from rfl, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id,
      LinearMap.toMatrix'_toLin'] at this
  have hN' : (LinearMap.toMatrix' g).map f * M.map f = 1 := by
    rw [← Matrix.map_mul, hN, Matrix.map_one _ (map_zero f) (map_one f)]
  intro x y h
  have := congrArg ((LinearMap.toMatrix' g).map f).mulVec h
  simpa [Matrix.mulVec_mulVec, hN'] using this

theorem fix_rect {n n' : ℕ} (X : Matrix (Fin n) (Fin n') (Qp p)) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ∀ i j, g (X i j) = X i j :=
  (open_fin (ι := Fin n × Fin n') (P := fun z g => g (X z.1 z.2) = X z.1 z.2) fun _ => PadicHodge.G.open_stab _).imp
    fun _ h => ⟨h.1, fun g hg i j => h.2 g hg (i, j)⟩


def repSemilinearAction {n : ℕ} (τ : LRep p n) (δ : Γ p) (g : Γ p) : (Fin n → ℂ_[p]) →+ (Fin n → ℂ_[p]) :=
  AddMonoidHom.mk' (fun v => (τ g).val.map (cI δ) *ᵥ fun l => σC g (v l)) fun v w => by
    rw [← Matrix.mulVec_add]; congr 1; ext; simp

theorem act_smul {n : ℕ} (τ : LRep p n) (δ g : Γ p) (c : ℂ_[p]) (v : Fin n → ℂ_[p]) :
    repSemilinearAction τ δ g (c • v) = σC g c • repSemilinearAction τ δ g v := by
  simp only [repSemilinearAction, AddMonoidHom.mk'_apply, ← Matrix.mulVec_smul]; congr 1; ext; simp

theorem act_col {n : ℕ} {τ : LRep p n} {δ : Γ p} {a : Fin n → ℤ} {A : GL (Fin n) ℂ_[p]} {g : Γ p}
    (h : (τ g).val.map (cI δ) * A.val.map (σC g) * diagonal (fun l => eC g ^ a l) = A.val) (l : Fin n) :
    repSemilinearAction τ δ g (fun m => A.val m l) = eC g ^ (-a l) • fun m => A.val m l := by
  funext m
  have h1 := congrFun (congrFun h m) l
  rw [Matrix.mul_diagonal] at h1
  have h2 : eC g ^ a l ≠ 0 := zpow_ne_zero _ (cyclotomicCharacter_padicComplex_ne_zero g)
  simp only [repSemilinearAction, AddMonoidHom.mk'_apply, Pi.smul_apply, smul_eq_mul, _root_.zpow_neg]
  rw [← h1, Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  field_simp


theorem eigenbasis_of_injective_intertwiner {n n' : ℕ} {H : Subgroup (Γ p)} {τ : LRep p n} {τ' : LRep p n'}
    {M : Matrix (Fin n) (Fin n') (Qp p)} {δ : Γ p} {a : Fin n → ℤ} (hτ : IsRepL H τ) (hB : HasWeightEigenbasis₂ τ δ a)
    (hM : Function.Injective M.mulVec) (he : ∀ g ∈ H, (τ g).val * M = M * (τ' g).val) : ∃ a', HasWeightEigenbasis₂ τ' δ a' := by
  obtain ⟨U, A, hU, hA⟩ := hB
  obtain ⟨V, v1, v2⟩ := fix_rect (M.map (δ⁻¹ : Γ p))
  set Mc := M.map (cI δ) with hMc
  have hinj := inj_map M hM (cI δ)
  have fixM : ∀ g ∈ V, Mc.map (σC g) = Mc := fun g hg => by
    ext i j; exact (σC_coe g _).trans (congrArg _ (v2 g hg i j))
  let G := H ⊓ U ⊓ V
  have oG : IsOpen (G : Set (Γ p)) := by
    simp only [G, Subgroup.coe_inf]; exact (hτ.1.inter hU).inter v1
  have hS : ∀ g ∈ G, ∀ (c : ℂ_[p]) v, repSemilinearAction τ δ g (c • v) = σC g c • repSemilinearAction τ δ g v :=
    fun g _ c v => act_smul τ δ g c v
  have hT : ∀ g ∈ G, ∀ x : Fin n' → ℂ_[p],
      repSemilinearAction τ δ g (Mc *ᵥ x) = Mc *ᵥ ((τ' g).val.map (cI δ) *ᵥ fun l => σC g (x l)) := fun g hg x => by
    have e1 : (fun l => σC g ((Mc *ᵥ x) l)) = Mc.map (σC g) *ᵥ fun l => σC g (x l) :=
      funext fun l => RingHom.map_mulVec _ _ _ _
    have e2 : (τ g).val.map (cI δ) * Mc = Mc * (τ' g).val.map (cI δ) := by
      simp only [hMc, ← Matrix.map_mul, he g hg.1.1]
    simp only [repSemilinearAction, AddMonoidHom.mk'_apply, e1, fixM g hg.2, Matrix.mulVec_mulVec, e2]
  let W := LinearMap.range Mc.mulVecLin
  have hW : ∀ g ∈ G, ∀ v ∈ W, repSemilinearAction τ δ g v ∈ W := by
    rintro g hg _ ⟨x, rfl⟩; exact ⟨_, (hT g hg x).symm⟩
  have hy : ∀ g ∈ G, ∀ l, repSemilinearAction τ δ g (fun m => A.val m l) = eC g ^ (-a l) • fun m => A.val m l :=
    fun g hg l => act_col (hA g hg.1.2) l
  let XE : Set (Fin n' → ℂ_[p]) :=
    {x | ∃ k : ℤ, ∀ g ∈ G, (τ' g).val.map (cI δ) *ᵥ (fun l => σC g (x l)) = eC g ^ k • x}
  have span_all : ∀ x : Fin n' → ℂ_[p], x ∈ Submodule.span ℂ_[p] XE := by
    intro x
    set c := A⁻¹.val *ᵥ (Mc *ᵥ x)
    have hc : ∑ l, c l • (fun m => A.val m l) = Mc *ᵥ x := by
      have : ∑ l, c l • (fun m => A.val m l) = A.val *ᵥ c := by
        ext m; simp [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply]
      rw [this, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    have k1 := SemilinearQuotientAction.kl_span hS hW hy c (hc ▸ ⟨x, rfl⟩)
    have k2 := Submodule.mem_map_of_mem (f := Fintype.linearCombination ℂ_[p] fun l m => A.val m l) k1
    rw [Submodule.map_span, Fintype.linearCombination_apply, hc] at k2
    have sub : (Fintype.linearCombination ℂ_[p] fun l m => A.val m l) ''
        {d | ∑ a_1, d a_1 • (fun m => A.val m a_1) ∈ W ∧
          ∃ k : ℤ, ∀ g ∈ G, ∀ l, σC g (d l) * eC g ^ (-a l) = d l * eC g ^ k} ⊆ Mc.mulVecLin '' XE := by
      rintro _ ⟨d, ⟨⟨x', hx'⟩, k, hd2⟩, rfl⟩
      rw [Fintype.linearCombination_apply]
      refine ⟨x', ⟨k, fun g hg => hinj ?_⟩, hx'⟩
      rw [← hT g hg, Matrix.mulVec_smul]
      have := SemilinearQuotientAction.eig_sum hS hy d k hd2 hg
      rw [Matrix.mulVecLin_apply] at hx'
      rw [hx', this]
    have k3 := Submodule.span_mono sub k2
    rw [Submodule.span_image] at k3
    obtain ⟨x'', h1, h2⟩ := k3
    rw [Matrix.mulVecLin_apply] at h2
    exact (hinj h2) ▸ h1
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_linearIndependent ℂ_[p] XE
  have top : ⊤ ≤ Submodule.span ℂ_[p] (Set.range (Subtype.val : b → Fin n' → ℂ_[p])) := by
    rw [Subtype.range_coe, hb2]; exact fun x _ => span_all x
  let eq := (Module.Basis.mk hb3 top).indexEquiv (Pi.basisFun ℂ_[p] (Fin n'))
  let x : Fin n' → Fin n' → ℂ_[p] := fun j => (eq.symm j : Fin n' → ℂ_[p])
  have li : LinearIndependent ℂ_[p] x := hb3.comp eq.symm eq.symm.injective
  choose k hk using fun j => hb1 (eq.symm j).2
  obtain ⟨A', hA'⟩ : IsUnit (Matrix.of fun l j => x j l) := linearIndependent_cols_iff_isUnit.1 li
  refine ⟨fun j => -k j, G, A', oG, fun g hg => ?_⟩
  rw [hA']
  ext l j
  rw [Matrix.mul_diagonal]
  have h1 := congrFun (hk j g hg) l
  have h2 : eC g ^ k j ≠ 0 := zpow_ne_zero _ (cyclotomicCharacter_padicComplex_ne_zero g)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h1
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, _root_.zpow_neg]
  field_simp
  exact h1

end EichlerShimuraIwahori.SubrepresentationEigenbasis

end
end
section

open Matrix
set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

noncomputable section
namespace EichlerShimuraIwahori.ExtendedKroneckerPower

section
variable {R : Type} [CommRing R] {n : ℕ}

def extOne (X : Matrix (Fin n) (Fin n) R) : Matrix (Option (Fin n)) (Option (Fin n)) R :=
  Matrix.of fun i j => match i, j with
    | none, none => 1
    | some i, some j => X i j
    | _, _ => 0

theorem ext_nn (X : Matrix (Fin n) (Fin n) R) : extOne X none none = 1 := rfl
theorem extOne_some_some (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) : extOne X (some i) (some j) = X i j := rfl
theorem extOne_none_some (X : Matrix (Fin n) (Fin n) R) (j : Fin n) : extOne X none (some j) = 0 := rfl
theorem extOne_some_none (X : Matrix (Fin n) (Fin n) R) (i : Fin n) : extOne X (some i) none = 0 := rfl

theorem ext_mul (X Y : Matrix (Fin n) (Fin n) R) : extOne X * extOne Y = extOne (X * Y) := by
  ext i j
  cases i <;> cases j <;> simp [ext_nn, extOne_some_some, extOne_none_some, extOne_some_none, Matrix.mul_apply, Fintype.sum_option]

theorem ext_one : extOne (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [ext_nn, extOne_some_some, extOne_none_some, extOne_some_none, Matrix.one_apply]

theorem ext_map {S : Type} [CommRing S] (f : R →+* S) (X : Matrix (Fin n) (Fin n) R) :
    (extOne X).map f = extOne (X.map f) := by
  ext i j
  cases i <;> cases j <;> simp [ext_nn, extOne_some_some, extOne_none_some, extOne_some_none]

theorem ext_diag (d : Fin n → R) : extOne (diagonal d) = diagonal fun o => o.elim 1 d := by
  ext i j
  cases i <;> cases j <;> simp [ext_nn, extOne_some_some, extOne_none_some, extOne_some_none, diagonal_apply]

end

section
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def kroneckerPower (d : ℕ) (X : Matrix ι ι R) : Matrix (Fin d → ι) (Fin d → ι) R :=
  Matrix.of fun u v => ∏ t, X (u t) (v t)

theorem kroneckerPower_apply (d : ℕ) (X : Matrix ι ι R) (u v) : kroneckerPower d X u v = ∏ t, X (u t) (v t) := rfl

theorem kroneckerPower_mul (d : ℕ) (X Y : Matrix ι ι R) : kroneckerPower d (X * Y) = kroneckerPower d X * kroneckerPower d Y := by
  ext u v
  simp only [kroneckerPower_apply, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib]

theorem kroneckerPower_diagonal (d : ℕ) (f : ι → R) : kroneckerPower d (diagonal f) = diagonal fun u => ∏ t, f (u t) := by
  ext u v
  simp only [kroneckerPower_apply, diagonal_apply]
  by_cases h : u = v
  · subst h; simp
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

theorem kroneckerPower_one (d : ℕ) : kroneckerPower d (1 : Matrix ι ι R) = 1 := by
  rw [← diagonal_one, kroneckerPower_diagonal]; simp

theorem kroneckerPower_map {S : Type} [CommRing S] (f : R →+* S) (d : ℕ) (X : Matrix ι ι R) :
    (kroneckerPower d X).map f = kroneckerPower d (X.map f) := by
  ext u v; simp [kroneckerPower_apply]

theorem kroneckerPower_inv (d : ℕ) (A : (Matrix ι ι R)ˣ) : kroneckerPower d A⁻¹.val = (kroneckerPower d A.val)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← kroneckerPower_mul, A.mul_inv, kroneckerPower_one]

end
end EichlerShimuraIwahori.ExtendedKroneckerPower

end
end
section

open Matrix EichlerShimuraIwahori.ExtendedKroneckerPower

set_option linter.unusedSimpArgs false

noncomputable section
namespace EichlerShimuraIwahori.LinearInKroneckerPower
variable {R : Type} [CommRing R] {n : ℕ}

def IsLinearInKroneckerPower (d : ℕ) (F : Matrix (Fin n) (Fin n) R → R) : Prop :=
  ∃ Λ : Matrix (Fin d → Option (Fin n)) (Fin d → Option (Fin n)) R,
    ∀ X, F X = ∑ u, ∑ v, Λ u v * kroneckerPower d (extOne X) u v

theorem lin_const (c : R) (d : ℕ) : IsLinearInKroneckerPower d (fun _ : Matrix (Fin n) (Fin n) R => c) :=
  ⟨Matrix.of fun u v => if u = (fun _ => none) then if v = (fun _ => none) then c else 0 else 0, fun X => by
    simp [ite_mul, kroneckerPower_apply, ext_nn, extOne_some_some, extOne_none_some, extOne_some_none]⟩

theorem lin_entry (i j : Fin n) : IsLinearInKroneckerPower 1 (fun X : Matrix (Fin n) (Fin n) R => X i j) :=
  ⟨Matrix.of fun u v => if u = (fun _ => some i) then if v = (fun _ => some j) then 1 else 0 else 0, fun X => by
    simp [ite_mul, kroneckerPower_apply, ext_nn, extOne_some_some, extOne_none_some, extOne_some_none]⟩

theorem lin_add {d : ℕ} {F F' : Matrix (Fin n) (Fin n) R → R} (h : IsLinearInKroneckerPower d F) (h' : IsLinearInKroneckerPower d F') :
    IsLinearInKroneckerPower d (fun X => F X + F' X) := by
  obtain ⟨Λ, hΛ⟩ := h
  obtain ⟨Λ', hΛ'⟩ := h'
  exact ⟨Λ + Λ', fun X => by simp [hΛ X, hΛ' X, add_mul, Finset.sum_add_distrib]⟩

theorem lin_mul {d e : ℕ} {F F' : Matrix (Fin n) (Fin n) R → R} (h : IsLinearInKroneckerPower d F) (h' : IsLinearInKroneckerPower e F') :
    IsLinearInKroneckerPower (d + e) (fun X => F X * F' X) := by
  obtain ⟨Λ, hΛ⟩ := h
  obtain ⟨Λ', hΛ'⟩ := h'
  refine ⟨Matrix.of fun w z => Λ (fun t => w (Fin.castAdd e t)) (fun t => z (Fin.castAdd e t)) *
    Λ' (fun t => w (Fin.natAdd d t)) (fun t => z (Fin.natAdd d t)), fun X => ?_⟩
  show F X * F' X = _
  rw [hΛ, hΛ', ← (Fin.appendEquiv d e).sum_comp, Fintype.sum_prod_type]
  simp_rw [← (Fin.appendEquiv d e).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Matrix.of_apply, kroneckerPower_apply, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem lin_poly (P : MvPolynomial (Fin n × Fin n) ℤ) : ∃ d, IsLinearInKroneckerPower d
    (fun X : Matrix (Fin n) (Fin n) R => MvPolynomial.eval₂ (Int.castRingHom R) (fun q => X q.1 q.2) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    convert lin_const (R := R) (n := n) (Int.castRingHom R a) 0 using 1
    funext X
    exact MvPolynomial.eval₂_C _ _ _
  | add P Q hP hQ =>
    obtain ⟨d, hd⟩ := hP
    obtain ⟨e, he⟩ := hQ
    refine ⟨d + e, ?_⟩
    have h1 := lin_mul hd (lin_const 1 e)
    have h2 := lin_mul (lin_const 1 d) he
    simpa using lin_add h1 h2
  | mul_X P q hP =>
    obtain ⟨d, hd⟩ := hP
    exact ⟨d + 1, by simpa using lin_mul hd (lin_entry q.1 q.2)⟩

end EichlerShimuraIwahori.LinearInKroneckerPower

end
end
section

open Polynomial

noncomputable section
namespace EichlerShimuraIwahori.SeparabilityPolynomial₂

def sepPol (n : ℕ) : MvPolynomial (Fin n × Fin n) ℤ :=
  resultant (Matrix.charpoly.univ ℤ (Fin n)) (derivative (Matrix.charpoly.univ ℤ (Fin n))) n (n - 1)

theorem univ_eval {F : Type} [Field F] (n : ℕ) (x : Matrix (Fin n) (Fin n) F) :
    (Matrix.charpoly.univ ℤ (Fin n)).map (MvPolynomial.eval₂Hom (Int.castRingHom F) fun q => x q.1 q.2) =
      x.charpoly := by
  have h := Matrix.charpoly.univ_map_eval₂Hom (R := ℤ) (n := Fin n) (f := Int.castRingHom F)
    (M := fun q : Fin n × Fin n => x q.1 q.2)
  have hx : Matrix.of (Function.curry fun q : Fin n × Fin n => x q.1 q.2) = x := by
    ext i j; rfl
  rw [hx] at h
  exact h

theorem res_deg {F : Type} [Field F] (n : ℕ) (x : Matrix (Fin n) (Fin n) F) :
    resultant x.charpoly (derivative x.charpoly) n (n - 1) = resultant x.charpoly (derivative x.charpoly) := by
  have hdeg : x.charpoly.natDegree = n := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hd' : (derivative x.charpoly).natDegree ≤ n - 1 := by
    have := natDegree_derivative_le x.charpoly
    rwa [hdeg] at this
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd'
  have hc : x.charpoly.coeff n = 1 := by
    have := (Matrix.charpoly_monic x).coeff_natDegree
    rwa [hdeg] at this
  rw [hk, resultant_add_right_deg x.charpoly (derivative x.charpoly) n _ k le_rfl, hc, one_pow, one_mul,
    hdeg]

theorem sepPol_iff {F : Type} [Field F] {n : ℕ} (x : Matrix (Fin n) (Fin n) F) :
    MvPolynomial.eval₂ (Int.castRingHom F) (fun q => x q.1 q.2) (sepPol n) ≠ 0 ↔ x.charpoly.Separable := by
  change MvPolynomial.eval₂Hom (Int.castRingHom F) (fun q => x q.1 q.2) (sepPol n) ≠ 0 ↔ _
  rw [sepPol, ← resultant_map_map, ← derivative_map, univ_eval, res_deg, ← isUnit_iff_ne_zero,
    isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic x), separable_def]

theorem prod_zpow_eq_zpow_sum₁₁ {ι K : Type} [Field K] (s : Finset ι) (x : K) (hx : x ≠ 0) (f : ι → ℤ) :
    ∏ t ∈ s, x ^ f t = x ^ ∑ t ∈ s, f t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hx]

theorem pos_ne_one {K : Type} [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q) {m : ℤ} (hm : 0 < m) :
    (q : K) ^ m ≠ 1 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
  rw [zpow_natCast, ← Nat.cast_pow]
  intro h
  rw [Nat.cast_eq_one, Nat.pow_eq_one] at h
  omega

theorem natCast_zpow_injective {K : Type} [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q) :
    Function.Injective fun k : ℤ => (q : K) ^ k := by
  intro a b h
  have h0 : (q : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  by_contra hab
  rcases lt_or_gt_of_ne hab with hl | hl
  · exact pos_ne_one (K := K) hq (sub_pos.2 hl) (by
      rw [zpow_sub₀ h0]; simp only at h; rw [h, div_self (zpow_ne_zero _ h0)])
  · exact pos_ne_one (K := K) hq (sub_pos.2 hl) (by
      rw [zpow_sub₀ h0]; simp only at h; rw [h, div_self (zpow_ne_zero _ h0)])

end EichlerShimuraIwahori.SeparabilityPolynomial₂

end
end
