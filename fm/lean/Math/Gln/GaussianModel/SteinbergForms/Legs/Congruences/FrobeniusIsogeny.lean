import Gln.GaussianModel.SteinbergForms.Legs.Congruences.TruncatedLogarithms
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.IsogenyLifts
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.FrobeniusIsogeny

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries Topology
open Filter hiding Germ
open Heights (large large_iff)
open scoped NNReal

attribute [local irreducible] Germ.pull Germ.inv

variable {V W ι α : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] {P : QPlace} {x : Problem V ι α} {y : Problem W ι α} {δ : ℝ}

abbrev more (x : Problem V ι α) : Problem V ι (Option α) := { x with site := (·.elim 0 x.site), order := (·.elim 0 x.order) }

theorem of_more {σ Δ c} (h : (more y).Specialises P σ (more x) Δ δ c) : y.Specialises P σ x Δ δ c :=
  let ⟨K, m, m', C, p, h⟩ := h
  ⟨K, m, m', C, p, h.mono fun _ ⟨n, a, b, g, r, ρ, c, d, e⟩ => ⟨n, a, b, g, r, ρ, c, d, fun F i => let ⟨a, b, c⟩ := e F i; ⟨a, b, fun a => c (some a)⟩⟩⟩

theorem pull_injective {k : Type} [Field k] {ψ : Germ ι ι k} (h : ψ.IsFinite) : Function.Injective ψ.pull := fun f g k => by
  obtain ⟨e, b⟩ := h.exists_basis rfl
  exact Pi.single_injective (M := fun _ => MvPowerSeries ι _) ⟨0, h.length_pos⟩ (b.1 (by simp [Pi.single_apply, apply_ite ψ.pull, k]))

variable [DecidableEq ι]

theorem Lifts.mono {Y : Chart P y} {X : Chart P x} {σ q ε s s' C} (h : Lifts Y X σ q ε s C) (l : s ≤ s') : Lifts Y X σ q ε s' C :=
  let ⟨ψ, K, c, a, h⟩ := h; ⟨ψ, K, c, a, h.mono fun _ h k => let ⟨m, U, a, b, c⟩ := h k; ⟨m, U, a, by grw [b, l], c⟩⟩

theorem exists_frobenius {σ} (f : P.Frobenius 1 σ) (nor : ∀ z ∈ P.K, σ z ∈ P.K) (un : P.Unramified) (tm : ∀ a, x.Λ.mkQ (x.site a) ∈ tame x.Λ P.p)
    (X₀ : Abelian.Model x.A x.Λ P) {η : Germ ι ι P.ring} (u : IsUnit (jacobian η)) :
    IsIsogeny ⟨X₀, _, isAut_map u⟩ ⟨X₀, _, isAut_map u⟩ σ (f.restrict nor) (.pow (P.p ^ 1)) (powers P .univ) 1 P.p := by
  refine ⟨un, f.v_eq, rfl, fun i => ⟨1, .one, map_one _, ?_⟩, by rw [Germ.map_pow]; exact pull_injective (Germ.isFinite_pow _), fun _ _ => .rfl, tm, tm, 1, fun _ => isUnit_one, fun g m =>
    ⟨g ^ P.p, X₀.pow_le x.ample P.prime.pos (Submodule.pow_mem_pow _ (by simpa using m) _), fun a => by rw [Germ.map_pull, Germ.map_pow, f.pow_pull]; simp⟩⟩
  have u' : IsUnit (jacobian (η.map (f.restrict nor))) := by rw [Germ.jacobian_map]; exact u.map (f.restrict nor).mapMatrix
  have E : ((η.map (f.restrict nor)).inv.comp ((Germ.pow (P.p ^ 1)).comp η)).map P.res = (Germ.pow (P.p ^ 1)).map P.res := by
    rw [Germ.map_comp, Germ.map_comp, Germ.map_pow, f.pow_comp nor, ← Germ.comp_assoc, ← Germ.map_comp, Germ.inv_comp u']; simp
  refine (le_of_res un ((Germ.map_apply ..).symm.trans (congr($E i).trans (Germ.map_apply ..)))).congr (congrArg₂ _ ?_ (by simp [coe_powers]))
  rw [← Germ.map_apply, Germ.map_comp, Germ.map_comp, Germ.map_inv u', inCharts, Abelian.Germ.map_map, Abelian.Germ.map_map]; rfl

theorem exists_framed {D} {L : Germ ι ι Qbar} (gl : IsIntegralGeneralLinear P.v x.frame) (fr : ∀ i j, x.frame i j ∈ P.ring)
    (h : ∃ η : Germ ι ι P.ring, IsUnit (jacobian η) ∧ Flat D (L.comp (η.map P.ring.subtype))) :
    ∃ η : Germ ι ι P.ring, IsUnit (jacobian η) ∧ Flat D ((Germ.ofMatrix x.frame⁻¹).comp (L.comp (η.map P.ring.subtype))) := by
  obtain ⟨η, u, fl⟩ := h
  obtain ⟨A, e⟩ : ∃ A : Matrix ι ι P.ring, A.map P.ring.subtype = x.frame := ⟨.of fun i j => ⟨_, fr i j⟩, rfl⟩
  refine ⟨η.comp (.ofMatrix A), ?_, by simpa only [Germ.map_comp, Germ.map_ofMatrix, e, Germ.comp_assoc] using fl.conj gl.isUnit_det⟩
  rw [Germ.jacobian_comp, Germ.jacobian_ofMatrix]
  exact u.mul ((Matrix.isUnit_iff_isUnit_det _).2 (P.isUnit_iff.2 ((congrArg P.v (P.ring.subtype.map_det A)).trans (congr(P.v ($e).det).trans gl.det))))

theorem frobenius [Finite α] [Nonempty α] (x : Problem V ι α) (δ0 : 0 < δ) (δ1 : δ ≤ 1) : ∃ h > 0, ∀ᶠ P in large, ∀ σ, P.Frobenius 1 σ →
    x.Specialises P σ x h δ P.p ∧ ∀ τ : Qbar →+* Qbar, (∀ z, σ (τ z) = z) → x.Specialises P τ x (h / P.p) δ (P.p : ℝ)⁻¹ := by
  obtain ⟨s, s1, H⟩ := exists_depth V ι α δ0 δ1
  specialize H x
  obtain ⟨C, lift⟩ := exists_lifts V x one_pos
  obtain ⟨κ, w, N, τ, Δ, Δ0, sl, sm, hΔ⟩ := H C
  refine ⟨Δ, Δ0, ?_⟩
  suffices h : ∀ᶠ P in large, Nonempty (Abelian.Model x.A x.Λ P) → P.Unramified → (∀ σ : Qbar →+* Qbar, ∀ z ∈ P.K, σ z ∈ P.K) → ∀ σ, P.Frobenius 1 σ →
      x.Specialises P σ x Δ δ P.p ∧ ∀ τ : Qbar →+* Qbar, (∀ z, σ (τ z) = z) → x.Specialises P τ x (Δ / P.p) δ (P.p : ℝ)⁻¹ by
    obtain ⟨K₀, mod⟩ := eventually_atTop.1 (eventually_model x)
    obtain ⟨K, le, nor⟩ := QPlace.exists_normal K₀
    obtain ⟨N, a⟩ := large_iff.1 h
    obtain ⟨N', b⟩ := QPlace.eventually_unramified K
    exact large_iff.2 ⟨N + N', fun P l => a { P with K } (le_self_add.trans_lt l) (mod K le P) (b _ le_rfl (le_add_self.trans_lt l)) nor⟩
  obtain ⟨w₀, w0, D, two, lo, hi⟩ := exists_ratio x
  filter_upwards [eventually_flat x two, eventually_frame x, tendsto_comap.eventually_gt_atTop C,
    eventually_all.2 fun a => Heights.eventually_tame x.Λ (x.site a)] with P fl ⟨gl, fr⟩ big tm ⟨X₀⟩ un nor σ f
  obtain ⟨η, u, fl⟩ := exists_framed gl fr (fl X₀)
  have ad : Adapted x.weight (Chart.log ⟨X₀, _, isAut_map u⟩) := fl.adapted w0.le (fun i => by linarith [lo i]) hi
  have L := (lift big P.prime.pos (exists_frobenius f (nor σ) un tm X₀ u)).mono (s' := P.p * s) (by simpa using le_mul_of_one_le_right P.p.cast_nonneg s1.le)
  have r : Related P (powers P .univ) P.p x x := ⟨Nat.cast_pos.2 P.prime.pos, rfl, by simp [coe_powers, mul_comm], by rw [card_powers]; simp, tm, tm⟩
  have κ0 := sl.κ0
  have hε (i) : P.v P.p < disc (P.v P.p) κ x.weight i := rpow_gt (lt_of_le_of_lt (by grw [sl.weight]) sm)
  exact ⟨L.up f.v_eq r sl hε (ad.schwarz x.weight_pos P.v_p_pos P.v_lt.le (by positivity)) ad κ0.le le_rfl (hΔ · · |>.1) le_rfl (by simpa using sl.share),
    fun τ inv => L.down f.v_eq r sl hε rfl inv ad ad (hΔ · · |>.2)⟩

end SteinbergForms.Legs.Congr
