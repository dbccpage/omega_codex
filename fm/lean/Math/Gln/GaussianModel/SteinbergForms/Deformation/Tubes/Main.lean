import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.LimitDeformation
import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.PolydiscJets

noncomputable section

namespace SteinbergForms.Deform

open SteinbergRankThree.Half SteinbergRankThree.Half.Coef Filter Topology Abelian Tube Setting
open GaussianFoundations (Lin Tensor)
open RankTwoForms (ValuedField)
open Maass (Scale)
open SteinbergRankThree (AdicField)
open Fintype (card)
open scoped NNReal

structure Scales {ι : Type} [Fintype ι] (block : ι → Option (Fin 2)) (α : Type) (H : ℝ) where
  r : Width
  ν : α → ℝ
  (t u : ℝ)
  r_pos : r.Pos
  ν_pos : ∃ a, 0 < ν a
  t_pos : 0 < t
  u_pos : 0 < u
  ν_le (a : α) : ν a ≤ H
  t_le : t ^ card ι ≤ H * u
  r_le : ∏ i, r ((block i).getD 0) ≤ H * u

variable [Datum] {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α] [Nonempty ι]

theorem Tube.Scene.IsLimit.near_plain {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S : Setting ι} {Z : Scene α S} {x : Series ι α}
    {p p' : Fibre σ (Option α)} {𝕜₀ z χ θ X F} (L : Z.IsLimit K x 1 1 z p') (A : S.Above x 𝕜₀) (P : x.IsPlain p χ Z.w Z.ν Z.t Z.u) (t : 0 ≤ θ)
    (H : ∀ᶠ 𝕜 in atTop, ∀ J > 0, ∃ τ : Tub 𝕜 ι, Describes τ X F J ∧ Straight τ χ J ∧ τ.degree ≤ 1)
    (E : ∀ᶠ k in atTop, (S.φ.iterate k).IsInt → {x | ‖x‖₊ < 1 ∧ (S.φ.iterate k).ev x ∈ X} = S.set k 1 z ∧ ∀ x, ‖x‖₊ < 1 → S.coords k 1 z x = F ((S.φ.iterate k).ev x)) :
    p.Near K p' θ 0 := .of_forall fun ε e => by
  obtain ⟨V, v, N⟩ := Z.uniform K A 1 L.frame t (half_pos e)
  replace N : ∀ᶠ k in atTop, _ := @N 1 (by simpa using mem_of_mem_nhds v)
  rw [Subgroup.coe_one, map_one, mul_one] at N
  obtain ⟨κ, q, le⟩ := exists_pos_mul_lt (show 0 < ε / 8 by positivity) (4 * θ ^ 2 * (1 / Z.u * Z.C) + θ * Z.Λ)
  obtain ⟨J, j, w⟩ := ((eventually_gt_atTop 0).and (eventually_weights Z.w q)).exists
  obtain ⟨k, ⟨N, E⟩, r, big⟩ := ((N.and E).and ((S.eventually_ready L.frame).and (eventually_ge_atTop J))).exists
  obtain ⟨𝕜, ⟨H, C⟩, l, l'⟩ := ((H.and (Z.close_plain P Z.u_pos t q.le j w)).and ((eventually_ge_atTop (S.base z)).and (eventually_ge_atTop 𝕜₀))).exists
  obtain ⟨τ, d, s, deg⟩ := H J j
  have c := A.level 𝕜 l' 0 k (θ / Z.t) κ q
  obtain ⟨_, _, -, B, -⟩ := c.exists
  replace B := B (Classical.arbitrary α)
  obtain ⟨E, co⟩ := E ⟨𝕜, B.germ⟩
  have same := (E ▸ d.pull B).same_of_near ((r.describes L.mem l).mono big) q.le w fun i => ⟨J, w i, fun x m => by simp [co x (E.ge m).1]⟩
  have := Z.q_pos; have := Z.u_pos; have := Z.C_nonneg
  have int := Z.inInts (σ := σ) (A.field.trans l')
  have X := Z.close_of_copies (ψ := fun _ => S.φ.iterate k) (r := (S.q ^ k) ^ card ι) (m := κ * (S.q ^ k * Z.t) ^ card ι) d.tube (int 0) (int k) Z.u_pos (by positivity) t
    (by simpa only [← mul_assoc, div_mul_cancel₀ _ Z.t_pos.ne', mul_pow, depth, zero_add] using ((tendsto_N σ).const_mul_atTop Z.t_pos).eventually c)
  rw [Nat.cast_pow, Nat.cast_pow] at X
  have st := Z.isStage (σ := σ) x r L.mem
  refine ((Fibre.near_of_close P.size st.free.unit t ((((C τ d.tube s deg).trans X).trans (Z.close_of_same (fun _ => same) (fun _ => B.splits.degree d.tube) (int k)
    (Z.unit_pos k) t)).trans (st.close l (A.field.trans l') t).symm)).trans (N z p' L).symm).mono ?_
  rw [Real.logb_self_eq_one 𝕜.one_lt_residues, Fintype.card_fin, ← le_sub_iff_add_le, ← le_div_iff₀' four_pos]
  refine le_trans ?_ (le.le.trans (by linarith))
  grw [deg, ← Z.t_le, mul_pow]; push_cast; exact le_of_eq (by field_simp; ring)

variable {block : ι → Option (Fin 2)} {q : ℕ} {φ log : Germ ι ι Cl} {Lifts : Γ → ℕ → Germ ι ι Cl → Prop}

theorem Tubes.exists_radius (E : Tubes block q φ log Lifts) (u : IsUnit (jacobian log)) (R : ℕ) : ∃ (P : ℕ) (le : (ℓ : ℝ≥0)⁻¹ ^ P ≤ E.radius R) (χ : Germ ι ι Cl), χ.IsInt ∧
    (∃ A : GL ι Cl, (∀ b c, block b ≠ block c → A.1 b c = 0) ∧ ((Germ.ofMatrix A.1).comp log).comp χ = .id) ∧ ∃ X F,
    (∀ᶠ 𝕜 in atTop, ∀ J > 0, ∃ τ : Tub 𝕜 ι, Describes τ X F J ∧ Straight τ χ J ∧ τ.degree ≤ 1) ∧
    ∀ᶠ k in atTop, (φ.iterate k).IsInt → {x | ‖x‖₊ < 1 ∧ (φ.iterate k).ev x ∈ X} = Setting.set ⟨E, R, P, le⟩ k 1 E.special ∧
      ∀ x, ‖x‖₊ < 1 → Setting.coords ⟨E, R, P, le⟩ k 1 E.special x = F ((φ.iterate k).ev x) := by
  obtain ⟨A, zero, eq⟩ := E.eqn_special
  obtain ⟨C, small⟩ := E.iterate_le
  obtain ⟨r, pos, inner⟩ := E.mem_inner
  let G := (Germ.ofMatrix A.1).comp log
  replace eq (k b) : E.eqn k 1 E.special b = (φ.iterate k).pull (G b) := by simp only [eq, G, Germ.ofMatrix_comp_apply, map_sum, map_smul]
  have an (b) : G b ∈ analytic ι := (eq 0 b).trans (Germ.id_pull _) ▸ add_mem (E.const_analytic ..) (sum_mem fun _ _ => Subalgebra.smul_mem _ (E.slope_analytic ..) _)
  obtain ⟨a, h, c⟩ := ((eventually_expands an (by simpa [G] using u)).and (eventually_mul_le C one_pos)).exists
  obtain ⟨b, h, l⟩ := (h.and (eventually_mul_le 1 (lt_min pos (lt_min (E.radius_pos 0) (E.radius_pos R))))).exists
  simp only [mul_one, le_min_iff] at l
  obtain ⟨χ, int, e, H⟩ := h.exists_straight
  refine ⟨a + b, (small_anti le_add_self).trans l.2.2, χ, int, ⟨Units.mk0 _ (inv_ne_zero (pow_ne_zero (a + b) ell_ne)) • A, fun b c n => by simp [zero b c n], ?_⟩, _, _, H, ?_⟩
  · rwa [← Germ.comp_assoc, Germ.ofMatrix_comp, smul_one_mul] at e
  filter_upwards [small, inner] with k small inner int
  refine (and_iff_right_of_imp fun co => Set.ext fun x => ⟨fun m => ?_, fun m => ?_⟩).2 fun x n => funext fun i => ?_
  · exact (mem_set _).2 ⟨by simpa using inner x m.1 (m.2.1.trans l.1), co x m.1 ▸ m.2.2⟩
  · have n := E.lt_one _ _ x m.1
    exact ⟨n, by grw [small _ ((small_anti le_add_self).trans l.2.1) x m, pow_add, ← mul_assoc, mul_comm C, c, one_mul], co x n ▸ ((mem_set _).1 m).2⟩
  · rw [Germ.ev, scalar_comp, ev_smul, ← int.ev_pull (an i) n, ← eq]; rfl

variable (α) in
theorem Tubes.exists_deformation (E : Tubes block q φ log Lifts) (u : IsUnit (jacobian log)) (R : ℕ) (H : ℝ) :
    ∃ (c : ℕ) (χ : Germ ι ι Cl) (B : ∀ x : Series ι α, x.Rules q φ Lifts → Bounds), (∀ x h, (B x h).C = c) ∧ χ.IsInt ∧
      (∃ A : GL ι Cl, (∀ b c, block b ≠ block c → A.1 b c = 0) ∧ ((Germ.ofMatrix A.1).comp log).comp χ = .id) ∧
      ∀ {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] (s : Scales block α H), ∃ X : ∀ x h, Deformation (Option α) K R (B x h) s.r,
        (∀ x h x' h' u, x.Takes q Lifts x' u → ∀ g, (X x h).fibre (g * u) = (X x' h').fibre g) ∧
        ∀ x h (p : Fibre σ (Option α)), x.IsPlain p χ (weights block s.r) s.ν s.t s.u → ∀ θ ≥ 0, p.Near K ((X x h).fibre 1 1 E.special) θ 0 := by
  obtain ⟨P, le, χ, int, lin, X, F, a, b⟩ := E.exists_radius u (R + n)
  let S : Setting ι := ⟨E, R + n, P, le⟩
  choose 𝕜 A using fun x : Series ι α => S.exists_above (x := x)
  obtain ⟨d, z, D⟩ : ∃ d ≥ 0, ∀ x : Series ι α, x.Rules q φ Lifts → ∀ h, IsFrame S.R h → ∀ z ∈ region Hs₂ S.R, S.limDeg h z ≤ d := by
    by_cases! h : ∃ x : Series ι α, x.Rules q φ Lifts
    · obtain ⟨d, D⟩ := (A _ h.choose_spec).exists_limDeg_le
      exact ⟨|d|, abs_nonneg d, fun _ _ h f z m => (D h f z m).trans (le_abs_self d)⟩
    · exact ⟨0, le_rfl, fun x r => (h x r).elim⟩
  let C := card α * ((card ι + 1) * max 1 H ^ card ι)
  let Λ := d * max 1 H * C + 2 * (card α + 1) * max 1 H
  have pos : 0 < Λ := by positivity
  obtain ⟨c, h⟩ := exists_bounds α S le_add_self le_self_add (max 1 H) Λ
  choose B e h using fun x r => h x _ (A x r) pos
  refine ⟨c, χ, B, e, int, lin, fun {σ} K _ _ _ s => ?_⟩
  by_cases! ex : ∀ x : Series ι α, ¬x.Rules q φ Lifts
  · exact ⟨fun x r => (ex x r).elim, fun x r => (ex x r).elim, fun x r => (ex x r).elim⟩
  obtain ⟨x, r⟩ := ex
  have := s.u_pos
  let o : Orders ι α := ⟨weights block s.r, s.ν, max 1 H, fun _ => inv_pos.2 (s.r_pos _), s.ν_pos, fun a => le_max_of_le_right (s.ν_le a), le_max_left ..⟩
  have v : vol o.w ≤ max 1 H * s.u := (vol_le o.w_pos).trans (by grw [← le_max_right, ← s.r_le]; simp [o, weights])
  let Z : Scene α S := ⟨o, s.t, s.u, Λ, s.t_pos, s.u_pos, pos, r.q_pos, fun i j (e : block i = block j) => by simp only [o, weights, e], fun h f y m => by
    have := o.C_nonneg
    grw [D x r h f y m, show o.C = vol o.w * C from rfl, v]; exact le_add_of_le_of_nonneg (le_of_eq (by field_simp)) (by positivity),
    le_add_of_nonneg_of_le (by positivity) (by grw [s.t_le, mul_div_cancel_right₀ _ this.ne', ← le_max_right])⟩
  choose Y f using fun x r => h x r K Z s.r s.r_pos rfl rfl rfl
  refine ⟨Y, fun x r x' r' u T g => by rw [f, f, Z.fibre_of_takes le_add_self (A x r) (A x' r') T], fun x r p P θ t => ?_⟩
  have L := (Z.isLimit K le_add_self (A x r) 1 1 E.special).2 (region_mono zero_le E.special_mem)
  simp only [Pi.one_apply, normal_one] at L
  exact f x r ▸ Scene.IsLimit.near_plain L (A x r) P t a b

end SteinbergForms.Deform
