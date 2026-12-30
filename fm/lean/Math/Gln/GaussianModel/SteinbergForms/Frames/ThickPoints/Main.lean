import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.ProportionalOrders
import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.RationalityCriterion

namespace SteinbergForms.Functions.Realisation

open GaussianFoundations GaussianFoundations.Galois Maass Filter Function

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} [IsRich E] {𝒯 : Set (Fn.Sub Unit)} {ρ ρ' : 𝓕.Realisation}

theorem scale_of_fails {φ} {χ : Width} (p : χ.Pos) (h : ∀ t : Width, t.Pos → ∀ Y A, ρ.fails (χ * t) (𝓕.act φ Y) (𝓕.act φ A) = ρ.fails t Y A) :
    χ = (𝓕.scaling φ).scale := funext fun i => by
  obtain ⟨c, z, B, varies⟩ := ρ.exists_varies
  obtain ⟨θ, θ0, still⟩ := ρ.still B (c / 3) (by positivity)
  refine eq_of_div_eq_one (Thick.eq_one (p := fun x => ∃ (φ : Φ) (χ : Width), χ.Pos ∧
    (∀ t : Width, t.Pos → ∀ Y A, ρ.fails (χ * t) (𝓕.act φ Y) (𝓕.act φ A) = ρ.fails t Y A) ∧ χ i / (𝓕.scaling φ).scale i = x) θ0 ?_ ⟨φ, χ, p, h, rfl⟩)
  rintro _ ⟨φ, χ, p, h, rfl⟩
  have s := (𝓕.scaling φ).scale_pos
  refine ⟨(le_div_iff₀ (s i)).2 (not_lt.1 fun l => ?_), ⟨φ * φ, _, p.mul p, fun t q Y A => ?_, by simp [𝓕.scale_mul, mul_div_mul_comm]⟩,
    φ⁻¹, _, p.inv, fun t q Y A => ?_, ?_⟩
  · obtain ⟨H, H0, large⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun j =>
      ((tendsto_id.atTop_mul_const (s j)).const_mul_atTop θ0).eventually_ge_atTop (χ j))).exists
    have u := pos_update one_pos H0 i
    obtain ⟨V, n, still⟩ := still (𝓕.flow (update (fun _ => H) i 1) * φ)
    have x := ρ.fails_le p (((plateau_support n).and (plateau_peak p)).mono fun ψ k => still ψ k.1 fun j => by
      rw [k.2, 𝓕.scale_mul, 𝓕.scale_flow u, Pi.smul_apply, Pi.mul_apply, update_apply]; split_ifs with e; exacts [by simpa [e] using l.le, large j])
    rw [Action.mul_apply, ← mul_one χ, h 1 Width.pos_one, ρ.fails_le_iff Width.pos_one] at x
    obtain ⟨ψ, a, b⟩ := ((x (c / 2) (by linarith)).and (varies u Width.pos_one i (by simp))).exists
    linarith
  · rw [Action.mul_apply, Action.mul_apply, mul_assoc, h _ (p.mul q), h t q]
  · rw [← h _ (p.inv.mul q), p.isUnit.mul_inv_cancel_left]; simp
  · have a := congrFun (𝓕.scale_mul φ⁻¹ φ) i
    have b := congrFun (𝓕.scale_mul 1 φ) i
    rw [one_mul, Pi.mul_apply, right_eq_mul₀ (s i).ne'] at b
    rw [inv_mul_cancel, b] at a
    rw [eq_inv_of_mul_eq_one_left a.symm, Pi.inv_apply, inv_div_inv, inv_div]

namespace Obeys

variable (h : ρ.Obeys 𝒯)
include h

theorem exists_scaling (k : ρ'.Obeys 𝒯) :
    ∃ τ : Scaling G, (∀ t : Width, t.Pos → ρ'.fails (τ.scale * t) = ρ.fails t) ∧ (∀ g, τ.aut (ρ.aut g) = ρ'.aut g) ∧ ρ.Agrees ρ' τ := by
  obtain ⟨q, a, b⟩ := ρ.exists_hasOrders ρ' h.generating k.generating
  have o := a.pos Width.pos_one
  have z := (b.pos Width.pos_one).div o
  have all (t : Width) (p : t.Pos) : (ρ.pair ρ' z).HasApproximations t := by
    have x := imitations_pair a b h k (p.div o) z (by rw [order_eq a h (p.div o), order_eq b k (p.div o), ← mul_assoc, o.isUnit.div_mul_cancel])
    rwa [order_eq a h (p.div o), o.isUnit.mul_div_cancel] at x
  refine ⟨(ρ.pair ρ' z).τ true, fun t p => ((all t p).fails_eq p true false).trans (congrArg _ (one_mul t)), fun g => congrArg ρ'.aut (ρ.aut.symm_apply_apply g), ?_⟩
  rintro _ ⟨t, f, rfl⟩ n s s' A c -
  obtain ⟨Y, e⟩ := Family.exists_shade (ρ.matched_pair ρ' z) all (t := t) (f := f) (fun
    | false => show ρ.S.IsCell ((1 : Scaling G).app _) by rw [Scaling.one_app]; exact ⟨s, n⟩
    | true => ⟨s', fun e => n ((Scaling.app_bijective _).1 (e.trans (Scaling.app_zero _).symm))⟩) A c
  exact ⟨Y, (e false).trans (congrArg (ρ.v.shade · c _) (Scaling.one_app _)), e true⟩

theorem exists_agrees (k : ρ'.Obeys 𝒯) : ∃ τ : Scaling G, (∀ g, τ.aut (ρ.aut g) = ρ'.aut g) ∧ ρ.Agrees ρ' τ := (h.exists_scaling k).imp fun _ => And.right

theorem agrees_conj (φ) : ∃ τ : Scaling G, τ.scale = (𝓕.scaling φ).scale ∧ (∀ g, τ.aut (ρ.aut g) = ρ.aut ((𝓕.scaling φ).aut g)) ∧ ρ.Agrees (ρ.conj φ) τ :=
  (h.exists_scaling (h.conj φ)).imp fun τ k => ⟨scale_of_fails (ρ := ρ) τ.scale_pos fun t p => congrFun₂ (k.1 t p), k.2⟩

theorem agrees_self : ρ.Agrees ρ 1 := by
  obtain ⟨τ, a, b, c⟩ := h.exists_scaling h
  have s := scale_of_fails (ρ := ρ) (φ := 𝓕.flow fun _ => 1) τ.scale_pos fun t p => by simp [a t p]
  rw [𝓕.scale_flow (by simp)] at s
  intro ψ
  simpa only [τ.app_eq_scale (ρ.aut.surjective.forall.2 b), s, ← Pi.one_def, Cell.one_scale, Scaling.one_app] using @c ψ

end Obeys

end SteinbergForms.Functions.Realisation
