import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.Main
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Deformation.NormUnits

noncomputable section

namespace SteinbergForms.Deform
open SteinbergRankThree.Half SteinbergRankThree.Half.Coef Filter Topology Abelian Tube Pair Setting
open GaussianFoundations (Lin Tensor)
open RankTwoForms (ValuedField)
open Maass (Scale)
open SteinbergRankThree (AdicField)
open Fintype (card)
open Matrix.GeneralLinearGroup (scalar)
open scoped NNReal

variable [Datum] {ι α : Type} [Fintype ι] {Lifts' : ellUnits → ℕ → Germ ι ι Cl → Prop}

def Series.Turns (q : ℕ) (L : ellUnits → ℕ → Germ ι ι Cl → Prop) (x x' : Series ι α) (u : Addrˣ) : Prop :=
  ∀ ε > 0, ∀ᶠ d : ellUnits in comap (unitAddr ·.1) (𝓝 u), ∀ᶠ 𝕜 : Coef in atTop, x.Moves q (fun _ => L d) x' 𝕜 1 ε

variable [DecidableEq ι]

namespace Tube

theorem exists_normal_turn {s : GL (Fin n) ℚ_[ℓ]} (o : ‖s.1.det‖ = 1) (h) : ∃ c, normal (s * h) = s * normal h * (scalar _ c * 1) ∧ ‖c.1‖₊ = 1 := by
  obtain ⟨⟨d, e : _ * _ = _⟩, p, -⟩ := isNormal h
  obtain ⟨⟨c, f : _ * _ = _⟩, q, -⟩ := isNormal (s * normal h)
  have y := norm_pos_iff.2 c.ne_zero
  have k {x : ℚ_[ℓ]} (h : ‖x‖ ^ n < (ℓ : ℝ) ^ n) : ‖x‖ ≤ 1 := (Padic.norm_le_pow_iff_norm_lt_pow_add_one x 0).2 (by simpa using lt_of_pow_lt_pow_left₀ n (by positivity) h)
  rw [← f, norm_det_scalar, Units.val_mul, Matrix.det_mul, norm_mul, o, one_mul] at q
  refine ⟨c, ?_, NNReal.eq ((k (lt_of_le_of_lt (by grw [← p.1, mul_one]) q.2)).antisymm ((inv_le_one₀ y).1 (norm_inv c.1 ▸ k ?_)))⟩
  · rw [← normal_scalar _ d, ← mul_assoc, Matrix.GeneralLinearGroup.scalar_commute, mul_assoc, e, ← f, mul_one, Matrix.GeneralLinearGroup.scalar_commute]
  · rw [norm_inv, inv_pow, inv_lt_iff_one_lt_mul₀' (by positivity)]; exact q.1.trans_lt (by gcongr; exact p.2)

variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S : Setting ι} {k k' : ℕ} {g g' : G} {h : LocalGL₂} {z : Hs₂} {𝕜 𝕜₀ 𝕜₁ : Coef} {w : ι → ℝ}
  {κ θ ε δ : ℝ} {x x' : Series ι α} {p p' : Fibre σ (Option α)} {u : Addrˣ} {d : ellUnits} (E : S.tubes.Admits Lifts')
include E

open Matrix in
theorem eventually_admits (W : S.Fits w) (f : IsFrame S.R h) (p : 0 < κ) (γ j) : ∀ᶠ k in atTop, ∀ ψ, Lifts' γ j ψ → S.Carried w κ ψ (unitMat γ.1 * h) h j k := by
  obtain ⟨J, b⟩ := (eventually_weights w p).exists
  obtain ⟨A, int, one, c⟩ := E γ j
  have z (i j) (n : S.block i ≠ S.block j) : A.1 i j = 0 := (one i j (by grind)).trans (one_apply_ne (by grind))
  have z' (i j) (n : S.block i ≠ S.block j) : A⁻¹.1 i j = 0 := by
    have : Commute A.1 (diagonal fun c => if S.block c = S.block j then 1 else 0) := by
      ext b c; by_cases e : S.block b = S.block c <;> simp [e, z]
    simpa [n, -coe_units_inv] using congr($this.units_inv_left.eq i j)
  filter_upwards [c _ h f _ (pow_pos (inv_pos.2 ell_pos) (S.P + J)), S.eventually_ready f, (tendsto_add_atTop_nat j).eventually (S.eventually_ready (f.turn γ)),
    eventually_ge_atTop J] with k c r r' l ψ L
  exact S.carried r r' l p.le b ⟨fun i j => (int i j).1, fun i j n => z i j (mt (W i j) n)⟩ ⟨fun i j => (int i j).2, fun i j n => z' i j (mt (W i j) n)⟩ (c ψ L)

variable [Fintype α] [Nonempty α] [Nonempty ι] {Z : Scene α S}

theorem Scene.Settled.turns {γ : ellUnits} (s : Z.Settled σ x 𝕜₀ θ δ h k) (s' : Z.Settled σ x' 𝕜₁ θ δ (unitMat γ.1 * h) k') (A : S.Above x 𝕜₀) (A' : S.Above x' 𝕜₁)
    (M : x.Moves S.q (fun _ => Lifts' γ) x' 𝕜 1 ε) (f : IsFrame S.R h) (m : z ∈ region Hs₂ S.R) (l : S.base z ≤ 𝕜) (a : 𝕜₀ ≤ 𝕜) (b : 𝕜₁ ≤ 𝕜) (t : 0 ≤ θ) (p : 0 ≤ ε) (q : 0 < δ) :
    Close (Z.sys σ x (S.levelTube 𝕜 k h z) k) (Z.sys σ x' (S.levelTube 𝕜 k' (unitMat γ.1 * h) z) k') θ (ε * θ * Z.Λ + 3 * δ) := by
  obtain ⟨κ, q, -, le⟩ := Z.exists_small θ q
  obtain ⟨j, M⟩ := M
  obtain ⟨n, ⟨ψ, L, M⟩, c, d, big⟩ := ((M (θ / Z.t)).and ((eventually_admits E Z.fits f q γ j).and ((A.eventually_deg f).and (eventually_ge_atTop (k + k'))))).exists
  exact (((s.close n (by omega) z m 𝕜 l a).trans (Z.close_of_carried (fun a => c _ (L a)) f m l (d z m) (A.field.trans a) (A'.field.trans b) t p q.le M)).trans
    (s'.close (n + j) (by omega) z m 𝕜 l b).symm).mono (by linarith)

variable (A : S.Above x 𝕜₀) (A' : S.Above x' 𝕜₁) (T : x.Turns S.q Lifts' x' u) (e : unitAddr d.1 * g.1 = g'.1 * u) (t : 0 ≤ θ)
include A A' T e t

theorem Scene.IsLimit.near_of_turns (L : Z.IsLimit K x g h z p) (L' : Z.IsLimit K x' g' (unitMat d.1 * h) z p') : p.Near K p' θ 0 := .of_forall fun c l => by
  have q : 0 < c / 18 := by linarith
  obtain ⟨ε, o, le⟩ := exists_pos_mul_lt q (θ * Z.Λ)
  let δ (γ : Γ × Γ) : ellUnits := ⟨γ.2.1 * d.1 * γ.1.1⁻¹, mul_mem (mul_mem (le_ellUnits γ.2.2) d.2) (inv_mem (le_ellUnits γ.1.2))⟩
  have lim (g : G) : Tendsto (fun γ : Γ => unitAddr γ.1 * g.1) (toward g) (𝓝 1) := (continuous_subtype_val.tendsto (1 : G)).comp (tendsto_comap (f := (Γ.toG · * g)))
  have : Tendsto δ (toward g ×ˢ toward g') (comap (unitAddr ·.1) (𝓝 u)) := tendsto_comap_iff.2 <| by
    convert (((lim g').comp tendsto_snd).mul_const u).mul ((lim g).comp tendsto_fst).inv using 2
    · simp only [Function.comp_apply, δ, map_mul, map_inv]; rw [mul_assoc _ g'.1, ← e]; group
    · simp
  obtain ⟨γ, M, a, b⟩ := ((this.eventually (T ε o)).and ((L.near θ _ q).prod_mk (L'.near θ _ q))).exists
  rw [show unitMat γ.2.1 * (unitMat d.1 * h) = unitMat (δ γ).1 * (unitMat γ.1.1 * h) by simp only [δ, map_mul, map_inv]; group] at b
  have f := L.frame.move γ.1
  obtain ⟨k, ⟨a, b⟩, s, s'⟩ := ((a.and b).and ((Z.eventually_settled (σ := σ) A f t q).and (Z.eventually_settled (σ := σ) A' (f.turn (δ γ)) t q))).exists
  exact ((a.trans (Z.near_stage s.ready s'.ready L.mem L.mem t ((M.and (eventually_ge_atTop (𝕜₀ ⊔ 𝕜₁))).mono fun 𝕜 M l _ _ =>
    s.turns E s' A A' M.1 f L.mem l (le_sup_left.trans M.2) (le_sup_right.trans M.2) t o.le q))).trans b.symm).mono (by linarith)

theorem Scene.fibre_of_turns (big : n ≤ S.R) (m : z ∈ region Hs₂ S.R) : (Z.fibre K x g h z).Near K (Z.fibre K x' g' (unitMat d.1 * h) z) θ 0 := by
  choose c r b using fun j => exists_normal_turn congr($(ellUnits.norm_det d j).1) (h j)
  have L := (Z.isLimit K big A g h z).2 m
  obtain ⟨p, L'⟩ := Z.exists_isLimit K A' g' (L.frame.turn d) m
  refine ((L.near_of_turns E A A' T e t L').trans (Scene.IsLimit.near_frame (Z := Z) (g := g') (h := unitMat d.1 * fun j => normal (h j)) (z := z)
    (a := fun j => scalar _ (c j) * 1) (C := 0) ?_ ?_ A' t fun i => ?_)).mono ?_
  · convert L' using 1; exact funext fun j => (scalar_mul_smul ..).trans (one_smul ..)
  · convert (Z.isLimit K big A' g' (unitMat d.1 * h) z).2 m using 1; exact funext fun j => by simp only [Pi.mul_apply, r]
  · exact .inl ⟨_, b i, val_scalar_mul ..⟩
  · rw [Finset.sum_eq_zero fun i _ => by cases S.block i <;> simp]; simp

end Tube

variable [Fintype α] [DecidableEq α] [Nonempty α] [Nonempty ι] {block : ι → Option (Fin 2)} {q : ℕ} {φ log : Germ ι ι Cl} {Lifts : Γ → ℕ → Germ ι ι Cl → Prop}

variable (α) in
theorem Tubes.exists_equivariant (E : Tubes block q φ log Lifts) (ad : E.Admits Lifts') (u : IsUnit (jacobian log)) (R : ℕ) (H : ℝ) :
    ∃ (c : ℕ) (χ : Germ ι ι Cl) (B : ∀ x : Series ι α, x.Rules q φ Lifts → Bounds), (∀ x h, (B x h).C = c) ∧ χ.IsInt ∧
      (∃ A : GL ι Cl, (∀ b c, block b ≠ block c → A.1 b c = 0) ∧ ((Germ.ofMatrix A.1).comp log).comp χ = .id) ∧
      ∀ {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] (s : Scales block α H), ∃ X : ∀ x h, Deformation (Option α) K R (B x h) s.r,
        (∀ x h x' h' u, x.Takes q Lifts x' u → ∀ g, (X x h).fibre (g * u) = (X x' h').fibre g) ∧
        (∀ x h x' h' u, x.Turns q Lifts' x' u → ∀ (d : ellUnits) (g g' : G), unitAddr d.1 * g.1 = g'.1 * u → ∀ f, ∀ z ∈ region Hs₂ R, ∀ θ ≥ 0,
          ((X x h).fibre g f z).Near K ((X x' h').fibre g' (unitMat d.1 * f) z) θ 0) ∧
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
  · exact ⟨fun x r => (ex x r).elim, fun x r => (ex x r).elim, fun x r => (ex x r).elim, fun x r => (ex x r).elim⟩
  obtain ⟨x, r⟩ := ex
  have := s.u_pos
  let o : Orders ι α := ⟨weights block s.r, s.ν, max 1 H, fun _ => inv_pos.2 (s.r_pos _), s.ν_pos, fun a => le_max_of_le_right (s.ν_le a), le_max_left ..⟩
  have v : vol o.w ≤ max 1 H * s.u := (vol_le o.w_pos).trans (by grw [← le_max_right, ← s.r_le]; simp [o, weights])
  let Z : Scene α S := ⟨o, s.t, s.u, Λ, s.t_pos, s.u_pos, pos, r.q_pos, fun i j (e : block i = block j) => by simp only [o, weights, e], fun h f y m => by
    have := o.C_nonneg
    grw [D x r h f y m, show o.C = vol o.w * C from rfl, v]; exact le_add_of_le_of_nonneg (le_of_eq (by field_simp)) (by positivity),
    le_add_of_nonneg_of_le (by positivity) (by grw [s.t_le, mul_div_cancel_right₀ _ this.ne', ← le_max_right])⟩
  choose Y f using fun x r => h x r K Z s.r s.r_pos rfl rfl rfl
  refine ⟨Y, fun x r x' r' u T g => by rw [f, f, Z.fibre_of_takes le_add_self (A x r) (A x' r') T],
    fun x r x' r' u T _ _ _ e _ _ m θ t => by rw [f, f]; exact Scene.fibre_of_turns (S := S) ad (A x r) (A x' r') T e t le_add_self (region_mono le_self_add m),
    fun x r p P θ t => ?_⟩
  have L := (Z.isLimit K le_add_self (A x r) 1 1 E.special).2 (region_mono zero_le E.special_mem)
  simp only [Pi.one_apply, normal_one] at L
  exact f x r ▸ Scene.IsLimit.near_plain L (A x r) P t a b

end SteinbergForms.Deform
