import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.SiegelLemma

noncomputable section

namespace FormsAsCovers.Blur.Dense
open GaussianFoundations.Laurent QuaternionForms Filter Topology Grand.Variety MulOpposite
open Set hiding mul_union
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K F Φ : Type} [OpField K] [OpField F] [OpField Φ] [Consts K F] [Consts K Φ] {Λ γ : ℝ}

variable (K F Φ) in
structure Valuations where
  (y x : F →ₒ Φ)
  y_const (a) : y (emb K F a) = emb K Φ a
  x_const (a) : x (emb K F a) = emb K Φ a
  IsContact (E : Type) [VField E] : (Φ →ₒ E) → Prop
  integral {E : Type} [VField E] {z} : IsContact E z → ∀ a, 0 ≤ v (z (x a))

theorem exists_of_mem_span (φ : F →ₒ Φ) (h : ∀ a, φ (emb K F a) = emb K Φ a) {A : Set F} {s} (m : s ∈ span Kᵐᵒᵖ (φ '' A)) : ∃ a, φ a = s :=
  let f : F →ₗ[Kᵐᵒᵖ] Φ := ⟨⟨φ, map_add φ⟩, by simp [h]⟩
  (span_le (p := f.range)).2 (image_subset_range ..) m

namespace Valuations
variable (𝓥 : Valuations K F Φ)

def contacts : Contacts F := fun E _ y x => ∃ z, 𝓥.IsContact E z ∧ z.comp 𝓥.y = y ∧ z.comp 𝓥.x = x

def Vanishes (γ : ℝ) (Z : Set Φ) : Prop := ∀ E [VField E] z, 𝓥.IsContact E z → Thin (7 / 8) γ (z '' span Kᵐᵒᵖ Z)

theorem exists_equation [Serves K F] [Serves K Φ] {A B : Set F} {Z : Set Φ} {w : Φ} {k : ℕ} (a : A.Finite) (b : B.Finite) (z : Z.Finite) (p : 0 < Λ) (γ0 : 0 < γ)
    (many : 1 - γ ≤ excess K Λ B ∅) (thin : 𝓥.Vanishes γ Z) (nw : ‖w‖ ≤ γ)
    (h : Rk (span Kᵐᵒᵖ (tens (𝓥.y '' A) (𝓥.x '' B))) (span Kᵐᵒᵖ Z ⊔ ideal K w) < k * .ofReal (Λ * γ)) :
    ∃ e : Equation K F, range e.a = ev '' A ∧ Fintype.card e.J ≤ k ∧ e.Holds 𝓥.contacts (6 * γ) := by
  have fa := (a.image ev).image 𝓥.y
  have fb := (b.image od).image 𝓥.x
  have := fa.to_subtype; have := fb.to_subtype
  obtain ⟨S, c, off, on⟩ := Apart.exists_countable (x := (Subtype.val : 𝓥.y '' (ev '' A) → Φ)) (y := (Subtype.val : 𝓥.x '' (od '' B) → Φ)) <| pi_apart.2 <| by
    rintro ⟨_, _, ⟨s, -, rfl⟩, rfl⟩; refine .symm (pi_apart.2 ?_); rintro ⟨_, _, ⟨t, -, rfl⟩, rfl⟩
    simpa only [map_ev, map_oddEmbedding] using (evenEmbedding_apart_oddEmbedding (𝓥.y s) (𝓥.x t)).symm
  rw [lies_val fa.countable] at off; rw [lies_val fb.countable] at on
  obtain ⟨T, card, mem, cover⟩ := hasSpectator (K := K) (y := w) fb fa c on off (mul_pos p γ0) γ0 k z (by simpa only [tens, image_image, map_ev, map_oddEmbedding] using h)
  lift T to Finset Φ using finite_of_encard_le_coe card
  obtain ⟨S', c', lT⟩ := exists_lies_all T.countable_toSet
  obtain ⟨σ, i, away, large, u, nu, cover⟩ := cover S' c'
  obtain ⟨σ, rfl⟩ := exists_of_mem_span _ 𝓥.x_const i
  choose a' eq using fun f : T => exists_of_mem_span _ 𝓥.y_const (mem f f.2).1
  have la : Lies (S' ∩ Sᶜ) a' := lies_pi.2 fun f => (OpHom.lies_iff 𝓥.y).1 (eq f ▸ (lT f f.2).inter (mem f f.2).2)
  obtain ⟨ρ, inv, ap⟩ : ∃ ρ, σ * ρ * σ = σ ∧ ρ ⫫ a' := by
    obtain ⟨ρ, e⟩ := OpField.regular σ
    obtain ⟨g, fix, ap⟩ := (Apart.symm ⟨_, la, (OpHom.lies_iff 𝓥.x).1 away⟩).exists_copy ρ
    exact ⟨g • ρ, by simpa only [smul_mul', fix] using congrArg (g • ·) e, ap⟩
  have nρ : ‖1 - ρ * σ‖ ≤ 3 * γ := by
    rw [← mul_add] at large
    have x := (le_excess_image 𝓥.x 𝓥.x_const (b.image od) p).trans (excess_le (by positivity) large)
    have y := rank_mul_le_right σ (ρ * σ)
    rw [← image_empty od, excess_image_oddEmbedding b finite_empty, OpHom.rank_map] at x
    rw [← mul_assoc, inv] at y
    rw [rank_one_sub (by rw [mul_assoc, ← mul_assoc σ, inv])]; linarith
  have := (a.image ev).fintype; have := (b.image od).fintype
  have (s : ev '' A) : ∃ c : T × od '' B → Kᵐᵒᵖ, 𝓥.x σ * 𝓥.y s - ∑ q, c q • (q.1.1 * 𝓥.x q.2) ∈ span Kᵐᵒᵖ Z ⊔ ideal K u := by
    have := cover _ ⟨s, s.2, rfl⟩
    rw [Submodule.span_union, sup_assoc] at this
    obtain ⟨x, m, y, n, e⟩ := Submodule.mem_sup.1 this
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (Submodule.span_mono (t := range fun q : T × od '' B => q.1.1 * 𝓥.x q.2)
      (by rintro _ ⟨f, i, _, ⟨t, j, rfl⟩, rfl⟩; exact ⟨(⟨f, i⟩, ⟨t, j⟩), rfl⟩) m)
    exact ⟨c, by rwa [← e, add_sub_cancel_left]⟩
  choose d rel using this
  let e : Equation K F := ⟨ev '' A, T, od '' B, Subtype.val, a', fun t => ρ * t, fun s f t => (d s (f, t)).unop, .symm <| pi_apart.2 fun t =>
    ap.mul ⟨S, (OpHom.lies_iff 𝓥.x).1 (on _ ⟨t, t.2, rfl⟩), la.mono inter_subset_right⟩⟩
  refine ⟨e, Subtype.range_val, by simpa [e] using card, ?_⟩
  rintro E _ _ _ ⟨z, contact, rfl, rfl⟩
  obtain ⟨r, nr, low⟩ := thin E z contact
  obtain ⟨g, dvd, ng⟩ := exists_dvd_all .univ ![z (𝓥.x (1 - ρ * σ)), z (𝓥.x ρ) * z u, z (𝓥.x ρ) * r]
  simp only [Fin.sum_univ_three, Matrix.cons_val, OpHom.rank_map] at ng
  refine ⟨g, by linarith [rank_mul_le_right (z (𝓥.x ρ)) (z u), rank_mul_le_right (z (𝓥.x ρ)) r, OpHom.rank_map z u], forall_mem_range.2 fun s => ?_⟩
  obtain ⟨f, m, _, ⟨t, rfl⟩, sum⟩ := Submodule.mem_sup.1 (rel s)
  obtain ⟨t', low⟩ := low _ ⟨f, m, rfl⟩
  obtain ⟨q, hq⟩ : g ∣ z (𝓥.x (1 - ρ * σ)) * z (𝓥.y s.1) + z (𝓥.x ρ) * z u * z t + z (𝓥.x ρ) * r * t' :=
    (((dvd 0 (by simp)).mul_right _).add ((dvd 1 (by simp)).mul_right _)).add ((dvd 2 (by simp)).mul_right _)
  have row : e.row (z.comp 𝓥.y) (z.comp 𝓥.x) s = z (𝓥.y s.1 - 𝓥.x ρ * ∑ q, d s q • (q.1.1 * 𝓥.x q.2)) := by
    rw [Fintype.sum_prod_type, map_sub, Finset.mul_sum, map_sum]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have comm : Commute (𝓥.x ρ) (𝓥.y (a' j)) := Apart.commute (ap.imp fun _ l => ⟨by simpa using l.1, by simpa using l.2.apply j⟩)
    dsimp only; rw [smul_eq, ← eq j, mul_assoc (𝓥.y _), comm.left_comm, ← 𝓥.y_const]; simp [e, mul_assoc]
  rw [← sub_sub_cancel (𝓥.x σ * 𝓥.y s.1) (∑ q, _), ← sum] at row
  refine ⟨q, le_trans ?_ low⟩
  rw [show e.row (z.comp 𝓥.y) (z.comp 𝓥.x) s - g * q = z (𝓥.x ρ) * (z f - r * t') by rw [row, ← hq]; simp only [map_sub, map_mul, map_add, map_one]; noncomm_ring]
  exact (rks_int_mul_le (𝓥.integral contact ρ) ..).trans (monotone_rks _ (by norm_num))

end Valuations
end FormsAsCovers.Blur.Dense
