import Gln.Results.AllFields.SatoTateIndependence.FrobeniusClasses
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.ImageCondition

set_option autoImplicit false

noncomputable section

open Filter Function Topology
open GeneralLinearForms.Unique (Cpt tr SameFrobeniusEigenvalues Same Generic incl exists_small t_centre)
open GeneralLinearForms.Unique.Image (SameImage)

namespace SectionsAndComplements.Close.Gr.Two
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open Lift (U)
open Joint (image toImage dense_toImage family)
open Name (down IsRigid standard)
open Name.Fibre (exists_map)

theorem Splits.closure {Z : Type} [Group Z] [TopologicalSpace Z] {G K : Cpt} (t : Z →ₜ* K) (dn : DenseRange t) (q : K →ₜ* G) (h : Splits (q.comp t)) : Splits q := by
  obtain ⟨⟨s, hs⟩, cen, con⟩ := h
  have hs (g) : q (t (s g)) = g := hs g
  let C : Set K := t '' (q.comp t).toMonoidHom.ker
  have up (x : K) : x * (t (s (q x)))⁻¹ ∈ _root_.closure C :=
    dn.induction_on x (isClosed_closure.preimage (continuous_id.mul (t.continuous.comp (s.continuous.comp q.continuous)).inv)) fun z =>
      subset_closure ⟨z * (s (q (t z)))⁻¹, show q (t (z * (s (q (t z)))⁻¹)) = 1 by rw [map_mul, map_inv, map_mul, map_inv, hs, mul_inv_cancel], by rw [map_mul, map_inv]⟩
  have sub (x : K) (m : q x = 1) : x ∈ _root_.closure C := by simpa only [m, map_one, inv_one, mul_one] using up x
  refine ⟨⟨t.comp s, hs⟩, fun x m => Subgroup.mem_center_iff.2 fun y => ?_, (con.image t t.continuous.continuousOn).subset_closure (fun _ ⟨z, m, e⟩ => e ▸ m) sub⟩
  refine closure_minimal (t := {x | y * x = x * y}) ?_ (isClosed_eq (continuous_const_mul y) (continuous_mul_const y)) (sub x m)
  rintro _ ⟨z, m, rfl⟩
  exact dn.induction_on (p := fun y => y * t z = t z * y) y (isClosed_eq (continuous_mul_const _) (continuous_const_mul _)) fun w => by
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 (cen m)]

theorem exists_family (G : Cpt) : ∃ (n : ℕ → ℕ) (j : ∀ i, G →ₜ* U (n i)), ∀ g, (∀ i, j i g = 1) → g = 1 := by
  obtain ⟨V, b⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose n j k using fun i => exists_small G (b.mem i)
  refine ⟨n, j, fun g h => by_contra fun ne => ?_⟩
  obtain ⟨i, -, s⟩ := b.toHasBasis.mem_iff.1 (isOpen_compl_singleton.mem_nhds (show (1 : G) ∈ ({g}ᶜ : Set G) from fun e => ne (Eq.symm e)))
  exact s (k i (h i)) rfl

variable {ι : Type} {Γ G H H' : Cpt} {W X Y : Sys ι Γ} {d : ℕ}

theorem exists_matched (P : IsPair W X) (p : W.Z →ₜ* G) {ρ₀ : W.Z →ₜ* U d} {ρ : X.Z →ₜ* U d} (t : HasSameFrobeniusEigenvalues W X ρ₀ ρ) :
    ∃ (H : Cpt) (ψ : X.Z →ₜ* H), Matched W X (H := G.prod (CompactUnitaryGroup₂ d)) (H' := H.prod (CompactUnitaryGroup₂ d)) (p.prod ρ₀) (ψ.prod ρ) := by
  obtain ⟨n, j, inj⟩ := exists_family G
  choose τ tw using fun i => P.forth (n i) ((j i).comp p)
  let H : Cpt := ⟨∀ i, CompactUnitaryGroup₂ (n i)⟩
  let ev (i) : H →ₜ* U (n i) := ⟨Pi.evalMonoidHom (fun i => U (n i)) i, continuous_apply i⟩
  refine ⟨H, family τ, Option ℕ, fun o => o.elim d n, Option.rec (.snd G (U d)) fun i => (j i).comp (.fst G (U d)), Option.rec (.snd H (U d)) fun i => (ev i).comp (.fst H (U d)),
    fun h e => Prod.ext (inj _ fun i => e (some i)) (e none), fun h e => Prod.ext (funext fun i => e (some i)) (e none), ?_⟩
  rintro (_ | i)
  exacts [t, tw i]

variable (ψ : X.Z →ₜ* H) (ρ : X.Z →ₜ* U d)
abbrev three : X.Z →ₜ* (H.prod (CompactUnitaryGroup₂ d)).prod Γ := (ψ.prod ρ).prod X.γ
def mid : img (three ψ ρ) →ₜ* U d := ((ContinuousMonoidHom.snd H (U d)).comp (.fst (H × U d) Γ)).comp (incl _)

theorem exists_mid : ∃ π : img (three ψ ρ) →ₜ* image ρ, (∀ u, (π u).val = mid ψ ρ u) ∧ Surjective π :=
  exists_map (three ψ ρ) ρ ((ContinuousMonoidHom.snd H (U d)).comp (.fst (H × U d) Γ)) fun _ => rfl

theorem mem_iff (x g) : (x, g) ∈ image (ρ.prod X.γ) ↔ ∃ u : img (three ψ ρ), down _ u = g ∧ mid ψ ρ u = x := by
  obtain ⟨π, val, sj⟩ := exists_map (H' := (CompactUnitaryGroup₂ d).prod Γ) (three ψ ρ) (ρ.prod X.γ) ((ContinuousMonoidHom.snd H (U d)).prodMap (.id Γ)) fun _ => rfl
  refine ⟨fun m => (sj ⟨_, m⟩).imp fun u e => ?_, ?_⟩
  · exact (Prod.ext_iff.1 ((val u).symm.trans (congrArg Subtype.val e))).symm
  · rintro ⟨u, rfl, rfl⟩
    exact (congrArg (· ∈ image (ρ.prod X.γ)) (val u)).mp (π u).2

theorem conj {ψ' : Y.Z →ₜ* H'} {ρ' : Y.Z →ₜ* U d} (h : SameImage (Cls X (three ψ ρ)) (Cls Y (three ψ' ρ')) (down _) (down _) (mid ψ ρ) (mid ψ' ρ')) : Conj X Y ρ ρ' := by
  obtain ⟨B, e, k⟩ := h
  obtain ⟨π, val, -⟩ := exists_mid ψ' ρ'
  refine ⟨B, fun x g => (mem_iff ψ ρ x g).trans (Iff.trans ⟨?_, ?_⟩ (mem_iff ψ' ρ' _ g).symm), k.mono fun v k u u' f f' => ?_⟩
  · rintro ⟨u, rfl, rfl⟩
    obtain ⟨w, q⟩ := e.le ⟨u, rfl⟩
    exact ⟨w, Prod.mk.inj q⟩
  · rintro ⟨u, rfl, b⟩
    obtain ⟨w, q⟩ := e.ge ⟨u, rfl⟩
    obtain ⟨q, q'⟩ := Prod.mk.inj q
    exact ⟨w, q, mul_left_cancel (mul_right_cancel (q'.trans b))⟩
  · obtain ⟨y, q⟩ := k _ _ ⟨u, f, IsConj.refl _⟩ ⟨u', f', IsConj.refl _⟩
    rw [map_mul, map_mul, map_inv] at q
    exact ⟨_, val y ▸ (π y).2, q⟩

open GeneralLinearForms.Unique in
theorem s_rigid (same : St_same) (line : St_line) : St_rigid := fun ι Γ W X Y G p d ρ ρ' gen P P' sp ab t rig => by
  obtain ⟨ρ₀, t₀⟩ := P.back d ρ
  have t₁ := t₀.trans P.right t
  obtain ⟨H, ψ, M⟩ := exists_matched P p t₀
  obtain ⟨H', ψ', M'⟩ := exists_matched P' p t₁
  have S := same ι Γ W X _ _ _ _ gen P M
  have S' := same ι Γ W Y _ _ _ _ gen P' M'
  have f : SameFrobeniusEigenvalues _ _ (tr (mid p ρ₀)) (tr (mid ψ ρ)) := HasSameFrobeniusEigenvalues.frobenius_classes_agree t₀
  have f' : SameFrobeniusEigenvalues _ _ (tr (mid p ρ₀)) (tr (mid ψ' ρ')) := HasSameFrobeniusEigenvalues.frobenius_classes_agree t₁
  obtain ⟨a, hi⟩ := line (img (three p ρ₀)) G _ (Splits.closure (K := img (three p ρ₀)) (toImage _) (dense_toImage _)
    (((ContinuousMonoidHom.fst G (U d)).comp (.fst (G × U d) Γ)).comp (incl _)) sp) ab
  obtain ⟨π, val, sj⟩ := exists_mid ψ ρ
  have c := Name.s_cond _ d _ π sj rig
  rw [show (standard _).comp π = mid ψ ρ from ContinuousMonoidHom.ext val] at c
  have c₀ : OpenP.Cond (mid p ρ₀) := OpenP.Cond.back gen S f (c.imp_right fun c => ⟨c.1, c.2.imp_left (OpenP.central c.1)⟩)
  have := (t_centre.2 (img (three p ρ₀))).1
  exact conj ψ ρ (OpenP.third (cheb P.left (three p ρ₀)).1 (OpenP.image gen S a hi c₀ f) (OpenP.image gen S' a hi c₀ f'))

end SectionsAndComplements.Close.Gr.Two
