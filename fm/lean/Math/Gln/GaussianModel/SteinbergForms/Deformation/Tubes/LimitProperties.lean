import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.Limit
import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.PencilMotion
import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.LogarithmicFormSizes

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree.Half SteinbergRankThree.Half.Coef Filter Topology Abelian Pair Setting
open GaussianFoundations (Lin Tensor)
open RankTwoForms (ValuedField)
open Maass (Scale)
open SteinbergRankThree (AdicField)
open Fintype (card)
open scoped NNReal

variable [Datum] {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] [Nonempty ι] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S : Setting ι}
  {g : G} {h a : LocalGL₂} {z z' z₀ : Hs₂} {𝕜 𝕜₀ : Coef} {κ θ ε : ℝ} {x : Series ι α} {p p' : Fibre σ (Option α)} {Z : Scene α S}

theorem exists_domain (R : ℕ) {δ : ℝ≥0} (p : 0 < δ) : ∃ δ' > 0, ∀ z₀ ∈ region Hs₂ R, ∀ 𝕜 : Coef, 𝕜.Has z₀ → ∃ Y, Domain 𝕜 Y ∧ patch R δ' z₀ ⊆ Y ∧ Y ⊆ patch R δ z₀ := by
  classical
  obtain ⟨N, big⟩ := pow_unbounded_of_one_lt (ℓ : ℝ≥0) (lt_add_of_pos_right 1 p)
  obtain ⟨δ', q, le⟩ := ((Continuous.tendsto' (f := fun x : ℝ≥0 => (1 + x) ^ N) (by fun_prop) 0 1 (by simp)).eventually_le_const one_lt_ell).exists_gt
  obtain ⟨T, fin, H⟩ := Lam.exists_finite_rows (m := m) R
  have := fin.fintype
  refine ⟨δ', q, fun y r 𝕜 has => ?_⟩
  let f (p : Fin 2 × T × T) (z : Hs₂) : Cl := ℓ * ((z p.1).form p.2.1 * ((y p.1).form p.2.1)⁻¹ * ((y p.1).form p.2.2 * ((z p.1).form p.2.2)⁻¹)) ^ N
  have e (p z) : ‖f p z‖₊ ≤ 1 ↔ (‖(z p.1).form p.2.1 / (y p.1).form p.2.1‖₊ * ‖(y p.1).form p.2.2 / (z p.1).form p.2.2‖₊) ^ N ≤ ℓ := by
    simp only [f, ← div_eq_mul_inv, nnnorm_mul, nnnorm_pow, nnnorm_ell, inv_mul_le_one₀ ell_pos]
  refine ⟨_, ⟨R, Finset.univ.image f, Finset.forall_mem_image.2 fun p _ => ?_, rfl⟩,
    fun z m => ⟨m.1, Finset.forall_mem_image.2 fun p _ => (e ..).2 (by grw [Lam.le_spread, m.2, le])⟩, fun z m => ⟨m.1, fun j => Lam.spread_le_iff.2 fun a b => ?_⟩⟩
  · have Z : IsFn 𝕜 fun z : Hs₂ => z p.1 := isFn_apply _
    have Y : IsFn 𝕜 fun _ : Hs₂ => y p.1 := isFn_point fun i => has ⟨_, i⟩
    exact (isFn_const (natCast_mem 𝕜 ℓ)).mul ((((Hs.isFn_form Z _).mul (Hs.isFn_form_inv Y _)).mul ((Hs.isFn_form Y _).mul (Hs.isFn_form_inv Z _))).pow _)
  have row {a : Fin n → ℚ_[ℓ]} (n : a ≠ 0) : ∃ (b : T) (c : ℝ≥0), b.1 ≠ 0 ∧ ∀ z ∈ region Hs₂ R, ‖(z j).form a‖₊ = c * ‖(z j).form b‖₊ := by
    obtain ⟨c, o, k⟩ := exists_norm_smul n
    obtain ⟨b, m, e⟩ := H _ k
    exact ⟨⟨b, m⟩, ‖c‖₊⁻¹, by rintro (rfl : b = 0); simpa [n, o] using e _ (mem_region_pi.1 r j), fun z r => by simp [← e _ (mem_region_pi.1 r j), nnnorm_smul, o]⟩
  obtain rfl | n := eq_or_ne a 0; · simp
  obtain rfl | n' := eq_or_ne b 0; · simp
  obtain ⟨a, c, n, A⟩ := row n
  obtain ⟨b, d, n', B⟩ := row n'
  have := lt_of_pow_lt_pow_left' N (((e (j, a, b) z).1 (m.2 _ (by simp only [Finset.mem_image_of_mem, Finset.mem_univ]))).trans_lt big)
  rw [nnnorm_div, nnnorm_div, div_mul_div_comm, div_lt_iff₀ (by simp [n, n'])] at this
  grw [A z m.1, A y r, B z m.1, B y r, mul_mul_mul_comm, this]; exact le_of_eq (by ring)

namespace Scene

theorem IsLimit.near_frame {C : Fin 2 → ℕ} (L : Z.IsLimit K x g h (a • z) p) (L' : Z.IsLimit K x g (h * a) z p') (A : S.Above x 𝕜₀) (t : 0 ≤ θ)
    (c : ∀ i, Mild (C i) (a i) (z i)) : p.Near K p' θ (4 * (4 * (∑ i, (2 * (S.block i).elim 0 C : ℕ) * (Z.H / Z.w i)) * Z.Λ)) := L.near_of_close L' A t fun γ δ q => by
  obtain ⟨κ, q, -, le⟩ := Z.exists_small θ q
  have f := L'.frame.move γ
  rw [← mul_assoc _ h] at f ⊢
  filter_upwards [S.eventually_frame Z.fits (L.frame.move γ) f L'.mem L.mem c q, S.eventually_ready (L.frame.move γ), S.eventually_ready f] with k H r r' 𝕜 l l' n d
  obtain ⟨T, T', s, s', e⟩ := H 𝕜 l' l
  refine (Z.close_of_frame (r.describes L.mem l).tube (r'.describes L'.mem l').tube s s' e (Z.inInts n k) (Z.unit_pos k) t).mono ?_
  have : 0 ≤ ∑ i, (2 * (S.block i).elim 0 C : ℕ) * (Z.H / Z.w i) := Finset.sum_nonneg fun i _ => by have := Z.one_le; have := Z.w_pos i; positivity
  grw [d]; linarith

variable (S α) in
theorem exists_slow : ∃ C : ℕ, ∀ {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Z : Scene α S} {x 𝕜₀ g h z z' θ κ} {p p' : Fibre σ (Option α)} (J : Fin 2 → ℕ),
    Z.IsLimit K x g h z p → Z.IsLimit K x g h z' p' → S.Above x 𝕜₀ → 0 ≤ θ → 0 < κ → (∀ v, ‖coord z' v - coord z v‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (C + J v.1)) →
      (∀ i, ∀ j ∈ S.block i, Z.w i ≤ κ * J j) → p.Near K p' θ (4 * (2 * (κ * θ ^ 2) * Z.Λ)) := by
  obtain ⟨C, H⟩ := S.exists_slow
  refine ⟨C, fun {σ K _ _ _ Z x 𝕜₀ g h z z' θ κ p p'} J L L' A t q d w => L.near_of_close L' A t fun γ δ e =>
    (H _ (L.frame.move γ) z L.mem z' L'.mem J d Z.w κ q w).mono fun k s 𝕜 l l' n d => ?_⟩
  exact (Z.close_of_same (fun _ => s 𝕜 l l') (fun _ => rfl) (Z.inInts n k) (Z.unit_pos k) t).mono (by grw [d]; linarith)

variable (S α) in
theorem exists_analytic : ∃ δ > 0, ∀ {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Z : Scene α S} {x 𝕜₀ g h θ ε} {p : Hs₂ → Fibre σ (Option α)},
    (∀ z ∈ region Hs₂ S.R, Z.IsLimit K x g h z (p z)) → S.Above x 𝕜₀ → 0 ≤ θ → 0 < ε → ∀ z₀ ∈ region Hs₂ S.R, ∀ Y ⊆ patch S.R δ z₀,
      ∃ M : Motion σ (Option α) Y, M.Presents K p θ ε := by
  obtain ⟨δ, q, P⟩ := S.exists_pencil
  obtain ⟨δ', q, D⟩ := exists_domain S.R q
  refine ⟨δ', q, fun {σ K _ _ _ Z x 𝕜₀ g h θ ε p} lim A t e z₀ m Y sub => ?_⟩
  obtain ⟨γ, N⟩ := (Z.uniform K A g (lim z₀ m).frame t (half_pos e)).exists
  have f := (lim z₀ m).frame.move γ
  obtain ⟨κ, q, le, -⟩ := Z.exists_small θ (show 0 < ε / 8 by positivity)
  obtain ⟨k, ⟨N, _, -, P⟩, r, d, w⟩ := ((N.and (P _ f)).and ((S.eventually_ready f).and ((A.eventually_deg f).and (eventually_weights Z.w q)))).exists
  obtain ⟨L, -, s⟩ := P z₀ m
  obtain ⟨Y', dom, a, b⟩ := D z₀ m (S.base z₀ ⊔ x.field) (S.has le_sup_left)
  let L' : Pencil (S.base z₀ ⊔ x.field) ι (Var Hs₂) := { L with poly j := (L.poly j).imp fun _ => polys_of_le (le_sup_of_le_left le_sup_left) }
  obtain ⟨M, unit, C, η, pos, H⟩ := L'.exists_motion (σ := σ) (Y := Y) Z.toOrders dom (fun _ m => (b m).1) (fun z m y d => a ⟨disc_subset_region (sub m).1
    (inv_pow_mul_height_lt' (sub m).1) d, fun j => by grw [Lam.spread_triangle _ (z j), spread_of_disc (sub m).1 d, one_mul, (sub m).2]⟩)
    (fun z m => (s z (b m)).good) (Z.inInts le_sup_right k) (Z.unit_pos k) t q
  have key (z) (m : z ∈ Y) : (M.fibre m).Near K (p z) θ ε ∧ ∃ (s : M.End) (k : IsInt s), (M.spared m k).Near K (p z) θ ε ∧
      ∃ 𝕜, ∀ᶠ i in σ.𝒰, ∃ U, M.Trivial C η (ε / (p z).size) z s 𝕜 i U := by
    obtain ⟨𝕜, l, l'⟩ := exists_ge_ge (S.base z) (S.base z₀ ⊔ x.field)
    have mem := (sub m).1
    have st := Z.isStage (σ := σ) x r mem
    have := Z.Λ_pos
    have same := r.same mem l ((s z (b (a (sub m)))).describes (le_sup_left.trans l) (S.has l)) q.le w
    have bound := Z.degree_le r f mem l (d z mem)
    have near {P : Fibre σ (Option α)} {c} (u : P.HasUnit fun i => Z.unit k * σ.N i ^ card ι)
        (C : Close (P.conf 𝕜 fun i => Z.unit k * σ.N i ^ card ι) (Z.sys σ x (L.tube ((ℓ : Cl) ^ S.R • coord z) 𝕜) k) θ c) (n : c ≤ κ * θ * Z.Λ) : P.Near K (p z) θ ε :=
      ((Fibre.near_of_close u st.free.unit t (C.trans ((st.close l (le_sup_right.trans l') t).trans (Z.close_of_same
        (fun _ => same) (fun _ => rfl) (Z.inInts (le_sup_right.trans l') k) (Z.unit_pos k) t)).symm)).trans
          (N z _ (lim z mem)).symm).mono (by grw [bound]; linarith)
    obtain ⟨c, s, int, T, c'⟩ := H z m 𝕜 l' (S.has l)
    exact ⟨near unit c (by positivity), s, int, near unit c' (by rw [mul_comm θ]; rw [same.degree Z.w_pos] at bound; gcongr; exact bound),
      𝕜, .of_forall (T _ (div_pos e (p z).size_pos).le)⟩
  exact ⟨M, fun z m => (key z m).1.1, C, η, pos, fun z m => let ⟨s, k, a, b⟩ := (key z m).2; ⟨s, k, a.2, b⟩⟩

end Scene

end SteinbergForms.Deform.Tube
