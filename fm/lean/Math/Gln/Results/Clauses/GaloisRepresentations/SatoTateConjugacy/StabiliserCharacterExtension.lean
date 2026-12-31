import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Steps
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

set_option autoImplicit false

noncomputable section

open Topology Function
open GeneralLinearForms.Unique (Cpt Over componentMapKernel CircleCharacters act Types)
open Subgroup (zpowers)
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Name
namespace Finite

theorem kill {G X : Type} [Group G] [CommGroup X] (V W : Subgroup G) [hN : V.Normal] [Fintype (G ⧸ W)] [Fintype (W ⧸ V.subgroupOf W)] (hVW : V ≤ W)
    (ρ : G → X →* X) (hρ : ∀ g h x, ρ (g * h) x = ρ g (ρ h x)) (hV : ∀ v ∈ V, ∀ x, ρ v x = x) (m : X → ℤ) (hm : ∀ x y, m (x * y) = m x + m y)
    (c : G) (hc2 : c ^ 2 ∈ V) (hc : ∀ x, m (ρ c x) = -m x) (η : X) (h1 : m η = 1) (h0 : ∀ g ∉ zpowers c ⊔ V, m (ρ g η) = 0)
    (ψ : X) (hψ : ∀ g, ∀ w ∈ W, m (ρ (g * w) ψ) = m (ρ g ψ)) :
    ∃ θ, ∀ g, m (ρ g (∏ q : W ⧸ V.subgroupOf W, ρ q.out θ)) = m (ρ g ψ) := by
  have m1 : m 1 = 0 := by have := hm 1 1; rw [mul_one] at this; omega
  have mp : ∀ x (n : ℕ), m (x ^ n) = n * m x := fun x n => by
    induction n with
    | zero => simp [m1]
    | succ n ih => rw [pow_succ, hm, ih]; push_cast; ring
  have ms : ∀ (I : Type) (s : Finset I) (x : I → X), m (∏ i ∈ s, x i) = ∑ i ∈ s, m (x i) := fun I s x => by
    induction s using Finset.induction_on with
    | empty => simp [m1]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, hm, ih]
  have e : ∀ u, m (ρ u η) = (if u ∈ V then 1 else 0) - (if c⁻¹ * u ∈ V then 1 else 0) := fun u => by
    have a : u ∈ V → m (ρ u η) = 1 := fun h => by rw [hV u h, h1]
    have b : c⁻¹ * u ∈ V → m (ρ u η) = -1 := fun h => by
      rw [← mul_inv_cancel_left c u, hρ, hc, hV _ h, h1]
    by_cases p : u ∈ V <;> by_cases q : c⁻¹ * u ∈ V
    · have := a p; have := b q; omega
    · simp [p, q, a p]
    · simp [p, q, b q]
    · rw [h0 u]
      · simp [p, q]
      intro h
      obtain ⟨_, ⟨k, rfl⟩, v, hv, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 h
      have h2 : c ^ (2 * (k / 2)) ∈ V := by
        rw [zpow_mul]; exact V.zpow_mem (by simpa using hc2) _
      rcases Int.emod_two_eq_zero_or_one k with r | r
      · exact p (V.mul_mem (by rwa [show 2 * (k / 2) = k by omega] at h2) hv)
      · refine q ?_
        rw [show 2 * (k / 2) = -1 + k by omega, zpow_add, zpow_neg_one] at h2
        simpa only [mul_assoc] using V.mul_mem h2 hv
  have S : ∀ g, ∑ q : W ⧸ V.subgroupOf W, ∑ y : G ⧸ W, ((m (ρ y.out ψ)).toNat : ℤ) * (if g * (q.out * y.out⁻¹) ∈ V then 1 else 0) = (m (ρ g ψ)).toNat := fun g => by
    have k : ∀ (q : W) (y : G), g * (q * y⁻¹) ∈ V ↔ y⁻¹ * (g * q) ∈ V := fun q y => by rw [← mul_assoc, hN.mem_comm_iff]
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul W g
    rw [Finset.sum_comm, Finset.sum_eq_single (QuotientGroup.mk g : G ⧸ W), Finset.sum_eq_single (QuotientGroup.mk w : W ⧸ V.subgroupOf W)]
    · rw [if_pos, mul_one, hw, hψ g w w.2]
      obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul (V.subgroupOf W) w
      rw [k, hw, hv]
      have := Subgroup.mem_subgroupOf.1 v.2
      simpa [mul_assoc] using this
    · intro q _ hq
      rw [if_neg, mul_zero]
      intro h
      rw [k, hw] at h
      refine hq ?_
      rw [← q.out_eq', eq_comm]
      refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
      simpa [mul_assoc] using h
    · simp
    · intro y _ hy
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [if_neg, mul_zero]
      intro h
      refine hy ?_
      rw [← y.out_eq']
      refine QuotientGroup.eq.2 ?_
      simpa [mul_assoc] using W.mul_mem (hVW ((k _ _).1 h)) (W.inv_mem q.out.2)
    · simp
  refine ⟨∏ y : G ⧸ W, ρ y.out⁻¹ η ^ (m (ρ y.out ψ)).toNat, fun g => ?_⟩
  have hg : m (ρ (c⁻¹ * g) ψ) = -m (ρ g ψ) := by
    have := hc (ρ (c⁻¹ * g) ψ)
    rw [← hρ, mul_inv_cancel_left] at this
    omega
  have s2 := S (c⁻¹ * g)
  simp only [mul_assoc] at s2
  simp only [map_prod, map_pow, ← hρ, ms, mp, e, mul_sub, Finset.sum_sub_distrib]
  rw [S, s2, hg]
  omega

variable {G Γ : Cpt} {V : Subgroup G}

section
variable [hN : V.Normal]
theorem act_apply (g : G) (χ : CircleCharacters V) (v x : V) (h : x.1 = g⁻¹ * v * g) : act g χ v = χ x := by
  have : MulAut.conjNormal g⁻¹ v = x := Subtype.ext (by rw [MulAut.conjNormal_apply, inv_inv, h])
  rw [← this]; rfl
theorem act_eq (g : G) (χ : CircleCharacters V) (v : V) : act g χ v = χ ⟨g⁻¹ * v * g, hN.conj_mem' _ v.2 g⟩ := act_apply g χ v _ rfl
theorem act_mul (g h : G) (χ : CircleCharacters V) : act (g * h) χ = act g (act h χ) := by
  ext1 v
  rw [act_eq g, act_eq h]
  exact act_apply _ _ _ _ (by simp [mul_assoc])
theorem act_mem (g : G) (hg : g ∈ V) (χ : CircleCharacters V) : act g χ = χ := by
  ext1 v
  rw [act_apply g χ v ((⟨g, hg⟩ : V)⁻¹ * v * ⟨g, hg⟩) rfl, map_mul, map_mul, map_inv, inv_mul_cancel_comm]
theorem act_cont (g : G) {χ : CircleCharacters V} (h : Continuous χ) : Continuous (act g χ) := by
  rw [show ⇑(act g χ) = _ from funext (act_eq g χ)]
  exact h.comp (Continuous.subtype_mk (by fun_prop) _)

theorem transfer (W : Subgroup G) [Fintype (W ⧸ V.subgroupOf W)] (θ : CircleCharacters V) :
    ∃ ξ : W →* Circle, ∀ (v : V) (w : W), w.1 = v.1 → ξ w = ∏ q : W ⧸ V.subgroupOf W, act (q.out : W).1 θ v := by
  have mem : ∀ (w : W) (q : W ⧸ V.subgroupOf W), (((w • q).out⁻¹ * (w * q.out) : W) : G) ∈ V := fun w q =>
    Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (by rw [QuotientGroup.out_eq']; exact (MulAction.Quotient.mk_smul_out _ w q).symm))
  refine ⟨MonoidHom.mk' (fun w => ∏ q, θ ⟨_, mem w q⟩) fun a b => ?_, fun v w h => Finset.prod_congr rfl fun q _ => (act_apply _ _ _ _ ?_).symm⟩
  · rw [← Equiv.prod_comp (MulAction.toPerm b) fun q => θ ⟨_, mem a q⟩, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [← map_mul]
    refine congrArg θ (Subtype.ext ?_)
    simp [mul_smul, mul_assoc]
  · have : w • q = q := by
      rw [← MulAction.Quotient.mk_smul_out, eq_comm]
      refine q.out_eq'.symm.trans (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_))
      simpa [mul_assoc, h] using hN.conj_mem' _ v.2 (q.out : W).1
    simp [this, h, mul_assoc]
end

variable (γ : G →ₜ* Γ)
def TrivialOnIdentityComponent (χ : CircleCharacters V) : Prop := ∀ v : V, γ v = 1 → χ v = 1

theorem kr_le_of_isOpen (hγ : Over γ) (hV : IsOpen (V : Set G)) : componentMapKernel γ ≤ V :=
  hγ.2.isPreconnected.subset_isClopen ⟨V.isClosed_of_isOpen hV, hV⟩ ⟨1, one_mem _, one_mem _⟩

theorem root (hγ : Over γ) (hV : IsOpen (V : Set G)) (χ : CircleCharacters V) (hχ : Continuous χ) (n : ℕ) (hn : 0 < n) (h : TrivialOnIdentityComponent γ (χ ^ n)) : TrivialOnIdentityComponent γ χ := by
  have a : IsPreconnected {v : V | γ v = 1} := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert hγ.2.isPreconnected using 1
    ext g
    exact ⟨fun ⟨v, hv, e⟩ => e ▸ hv, fun hg => ⟨⟨g, kr_le_of_isOpen γ hγ hV hg⟩, hg, rfl⟩⟩
  have b := a.image (fun v => (χ v : ℂ)) (continuous_subtype_val.comp hχ).continuousOn
  intro v hv
  by_contra hne
  refine b.infinite_of_nontrivial ⟨_, ⟨v, hv, rfl⟩, _, ⟨1, by simp, rfl⟩, fun e => hne (Circle.ext (by simpa using e))⟩
    ((Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.subset ?_)
  rintro _ ⟨x, hx, rfl⟩
  have := congrArg (fun z : Circle => (z : ℂ)) (h x hx)
  simpa [Polynomial.mem_nthRootsFinset hn] using this

theorem fin [TotallyDisconnectedSpace Γ] (hV : IsOpen (V : Set G)) (χ : CircleCharacters V) (hχ : Continuous χ) (h : TrivialOnIdentityComponent γ χ) : IsOfFinOrder χ := by
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  obtain ⟨O, hO, oO, h1⟩ := mem_nhds_iff.1 (Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial)
  have cl : IsClosed ((fun v : V => γ v) '' (χ ⁻¹' O)ᶜ) := ((oO.preimage hχ).isClosed_compl.isCompact.image (by fun_prop)).isClosed
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one cl.isOpen_compl (fun ⟨v, hv, e⟩ => hv (by simpa [h v e] using h1))
  have : Finite (Γ ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨U.toSubgroup.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, ?_⟩
  ext1 v
  refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ => ?_
  have : γ (((v ^ n) ^ U.toSubgroup.index : V) : G) ∈ U.toSubgroup := by
    rw [Subgroup.coe_pow, map_pow]; exact Subgroup.pow_index_mem _ _
  have : χ ((v ^ n) ^ U.toSubgroup.index) ∈ O := by
    by_contra hc
    exact hU this ⟨_, hc, rfl⟩
  have := hO this
  rw [map_pow, map_pow, ← pow_mul, mul_comm, pow_mul] at this
  simpa using this

end Finite
end MainClauses.ArithmeticGeometry.Name
