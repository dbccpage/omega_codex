import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.Cells
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.Calculus

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology MeasureTheory ValuedField Square Planes Cells Taylor
open Real (exp)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {u : Posn} {ℓ a b D D' : ℝ} {ψ : Posn → ℝ}

namespace Cells

def plateau (u : Posn) (a : ℝ) (σ : Posn) : ℝ := exp (-σ.1) * (a * max 0 (min 1 (2 - dist σ u)))

theorem continuous_plateau : Continuous (plateau u a) := by unfold plateau; fun_prop

theorem profile_plateau (n : 0 ≤ a) : Profile (plateau u a) := .of_continuous continuous_plateau
  (.intro (isCompact_closedBall u 2) fun σ h => by simp [plateau, show 2 ≤ dist σ u from le_of_not_ge h]) fun _ => by unfold plateau; positivity

theorem plateau_inf_cell (n : 0 ≤ a) (l : ℓ ≤ 1) : plateau u a ⊓ cell u ℓ b = cell u ℓ (min a b) := by
  classical
  ext σ; simp only [Pi.inf_apply, cell, strip, Set.indicator_apply]; split_ifs with h
  · rw [plateau, min_eq_left (a := 1) (by linarith [dist_lt_of_mem_boxAt h, sideOf_le_one l]), mul_min_of_nonneg _ _ (Real.exp_nonneg _)]; simp
  · simpa using (profile_plateau n).1 σ

theorem pow_map_le {L : Lin} (f : Mat ι κ) (K : L.Sub Unit) : (K.pow ι).map f ≤ K.pow κ := map_le_iff.2 (pow_le_comap ..)

variable (Q) in
def cells (S : Set Site) : Filter (ℝ × Q.Factor) := (𝓝[>] 0).curry (wide Q S)

theorem eventually_cells {P : ℝ × Q.Factor → Prop} : (∀ᶠ s in cells Q S, P s) ↔ ∀ᶠ ℓ in 𝓝[>] 0, ∀ᶠ F in wide Q S, P (ℓ, F) := Iff.rfl

theorem tendsto_length : Tendsto Prod.fst (cells Q S) (𝓝[>] 0) := tendsto_iff_eventually.2 fun _ h =>
  eventually_cells.2 (h.mono fun _ h => .of_forall fun _ => h)

theorem tendsto_factor : Tendsto Prod.snd (cells Q S) (wide Q S) := tendsto_iff_eventually.2 fun _ h => eventually_cells.2 (.of_forall fun _ => h)

theorem eventually_short (p : 0 < a) : ∀ᶠ s in cells Q S, 0 < s.1 ∧ s.1 ≤ a ∧ S ⊆ s.2.sitesᶜ := by
  filter_upwards [tendsto_length (Ioc_mem_nhdsGT p), tendsto_factor.eventually (eventually_off S)] with s h k using ⟨h.1, h.2, k⟩

theorem eventually_width (f : ℝ → ℝ) : ∀ᶠ s in cells Q S, f s.1 ≤ s.2.width := eventually_cells.2 (.of_forall fun ℓ => eventually_wide S (f ℓ))

end Cells

namespace HugePrime
variable [Q.Crossings] (Φ : HugePrime Q W)

def deep (u : Posn) (D : ℝ) (s : ℝ × Q.Factor) : L.Sub Unit := s.2.K (cell u s.1 (D / Φ.unit))

def weight (u : Posn) (s : ℝ × Q.Factor) : ℝ := Φ.unit / mass (cell u s.1 1) * s.2.width

def Near (S : Set Site) (u : Posn) (D : ℝ) (R : Φ.K.Mod ι) (Z : ℝ × Q.Factor → L.Sub ι) : Prop :=
  ∃ A ψ C, Φ.Family S A ∧ A u = R ∧ Square.Profile ψ ∧ Continuous ψ ∧ D < Φ.depth ψ u ∧
    ∀ᶠ s in cells Q S, ∃ Y, Φ.IsTaylor s.2 ψ (C * (s.1 * mass (cell u s.1 1))) A Y ∧ Y ⊔ (Φ.deep u D s).pow ι = Z s

theorem weight_nonneg (u s) : 0 ≤ Φ.weight u s := mul_nonneg (div_nonneg Φ.unit_pos.le (profile_cell zero_le_one).mass_nonneg) s.2.width_pos.le

theorem profile_deep (n : 0 ≤ D) : Profile (cell u ℓ (D / Φ.unit)) := profile_cell (div_nonneg n Φ.unit_pos.le)

theorem deep_anti (n : 0 ≤ D') (l : D' ≤ D) (s) : Φ.deep u D s ≤ Φ.deep u D' s :=
  s.2.K_anti (Φ.profile_deep n) (Φ.profile_deep (n.trans l)) (by have := Φ.unit_pos; gcongr)

theorem depth_plateau : Φ.depth (plateau u (D / Φ.unit)) u = D := by
  have := Φ.unit_pos; simp [depth, plateau, Real.exp_neg]; field_simp

variable {Φ} {A : Posn → Φ.K.Mod ι} {R R' : Φ.K.Mod ι} {T : Φ.K.Mod κ} {Z Z' : ℝ × Q.Factor → L.Sub ι} {V : ℝ × Q.Factor → L.Sub κ}

theorem eventually_cell {P : Posn → Prop} (h : ∀ᶠ σ in 𝓝 u, P σ) : ∀ᶠ ℓ in 𝓝[>] 0, ∀ σ ∈ boxAt u ℓ, P σ := by
  obtain ⟨δ, p, h⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [tendsto_sideOf (Ioo_mem_nhdsGT p)] with ℓ l σ m using h ((dist_lt_of_mem_boxAt m).trans l.2)

theorem Family.tendsto_total (r : Φ.Family S A) (u D) :
    Tendsto (fun ℓ => Φ.unit / mass (cell u ℓ 1) * Φ.total (cell u ℓ (D / Φ.unit)) A) (𝓝[>] 0) (𝓝 (len (A u) (ball D))) := by
  have := Φ.unit_pos
  have c : Continuous fun σ => len (A σ) (ball D) := continuous_iff_continuousAt.2 fun σ => by
    have := r.le σ
    simpa only [len_sup] using! ((r.continuous D).tendsto σ).len (tendsto_const_nhds (x := ball D))
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
  filter_upwards [eventually_cell (c.tendsto u (Metric.closedBall_mem_nhds _ e)), self_mem_nhdsWithin] with ℓ h l
  have m := mass_cell_pos (u := u) l; have p := profile_cell (u := u) (ℓ := ℓ) zero_le_one
  have t : Φ.unit * Φ.total (cell u ℓ (D / Φ.unit)) A = ∫ σ, len (A σ) (ball D) * cell u ℓ 1 σ := by
    rw [total, ← integral_const_mul]; congr 1; ext σ
    simp only [depth, cell, strip_apply, Real.exp_neg]; split_ifs
    · field_simp
    · simp [len_of_le (r.le σ)]
  have k := norm_integral_le_of_norm_le (f := fun σ => len (A σ) (ball D) * cell u ℓ 1 σ - len (A u) (ball D) * cell u ℓ 1 σ) (p.2.const_mul ε)
    (.of_forall fun σ => by
      by_cases z : cell u ℓ 1 σ = 0; simp [z]
      rw [← sub_mul, norm_mul, Real.norm_of_nonneg (p.1 σ)]; exact mul_le_mul_of_nonneg_right (h σ (mem_of_cell z)) (p.1 σ))
  rw [integral_sub (p.integrable_mul c) (p.2.const_mul _), ← t, integral_const_mul, integral_const_mul, ← mass, ← div_le_iff₀ m] at k
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine le_of_eq_of_le ?_ k
  conv_rhs => arg 2; rw [← Real.norm_of_nonneg m.le]
  rw [← norm_div]; congr 1; field_simp

theorem Family.exists_near {C} (r : Φ.Family S A) (p : Profile ψ) (c : Continuous ψ) (l : D < Φ.depth ψ u)
    (h : ∀ᶠ s in cells Q S, ∃ Y, Φ.IsTaylor s.2 ψ (C * (s.1 * mass (cell u s.1 1))) A Y) : ∃ Z, Φ.Near S u D (A u) Z :=
  have ⟨Y, h⟩ := skolem.1 h
  ⟨fun s => Y s ⊔ _, A, ψ, C, r, rfl, p, c, l, h.mono fun _ h => ⟨_, h, rfl⟩⟩

theorem exists_plateau (Φ : HugePrime Q W) (u D) : ∃ ψ : Posn → ℝ, Profile ψ ∧ Continuous ψ ∧ D < Φ.depth ψ u :=
  ⟨plateau u ((|D| + 1) / Φ.unit), profile_plateau (by have := Φ.unit_pos; positivity), continuous_plateau, by rw [depth_plateau]; grind⟩

theorem Analytic.exists_near (r : Φ.Analytic S A) (u D) : ∃ Z, Φ.Near S u D (A u) Z :=
  have ⟨_, p, c, l⟩ := Φ.exists_plateau u D
  r.family.exists_near (C := 1) p c l (eventually_mem_nhdsWithin.mono fun _ h => r.taylor p c (mul_pos one_pos (mul_pos h (mass_cell_pos h))))

theorem near_baseSubspace {X : L.Sub ι} (o : On S X) (u D) : Φ.Near S u D (lat (Φ.old X)) fun s => X ⊔ (Φ.deep u D s).pow ι := by
  have ⟨ψ, p, c, l⟩ := Φ.exists_plateau u D
  refine ⟨_, ψ, 0, .const (by have := Φ.on_baseSubspace o; sites) (lat_le_ball _), rfl, p, c, l, ?_⟩
  filter_upwards [eventually_short one_pos, eventually_width fun _ => mass ψ] with s h w
  exact ⟨X, by rw [zero_mul]; exact isTaylor_baseSubspace (On.mono o h.2.2) p w, rfl⟩

theorem near_ball (n : 0 ≤ a) (le : a ≤ D) (u) : Φ.Near S u D (ball a) fun s => (Φ.deep u a s).pow ι := by
  have ⟨ψ, p, c, l⟩ := Φ.exists_plateau u D
  have z := div_nonneg n Φ.unit_pos.le; have q := profile_plateau (u := u) z
  refine ⟨_, ψ, 1, .ball (Φ.continuous_depth continuous_plateau) fun σ => Φ.depth_nonneg (q.1 σ), by rw [depth_plateau], p, c, l, ?_⟩
  filter_upwards [eventually_short one_pos, eventually_width fun _ => mass (plateau u (a / Φ.unit) ⊔ ψ),
    eventually_width fun ℓ => mass (plateau u (a / Φ.unit) ⊔ cell u ℓ (D / Φ.unit))] with s h w w'
  refine ⟨_, isTaylor_K q continuous_plateau p w (mul_pos one_pos (mul_pos h.1 (mass_cell_pos h.1))), ?_⟩
  rw [← pow_sup, deep, ← s.2.K_inf q (Φ.profile_deep (n.trans le)) w', plateau_inf_cell z h.2.1, min_eq_left (by have := Φ.unit_pos; gcongr), deep]

namespace Near
variable (z : Φ.Near S u D R Z)
include z

theorem le : R ≤ ball 0 := by obtain ⟨_, _, _, r, rfl, -⟩ := z; exact r.le u

theorem tendsto (n : 0 ≤ D) : Tendsto (fun s => Φ.weight u s * exc (Z s) ((Φ.deep u D s).pow ι)) (cells Q S) (𝓝 (len R (ball D))) := by
  obtain ⟨A, ψ, C, r, rfl, p, c, l, h⟩ := z
  have := Φ.unit_pos
  refine ((r.tendsto_total u D).comp tendsto_length).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (mul_zero (Φ.unit * (extent ψ + 1) * C) ▸ ((tendsto_length (Q := Q) (S := S)).mono_right nhdsWithin_le_nhds).const_mul _))
  filter_upwards [h, eventually_short one_pos, tendsto_length.eventually (eventually_cell (((Φ.continuous_depth c).tendsto u).eventually_const_le l))]
    with s ⟨Y, y, e⟩ o k
  have m := mass_cell_pos (u := u) o.1
  have b := y.abs_le (r.mono o.2.2) p c (Φ.profile_deep (u := u) (ℓ := s.1) n) fun σ => by
    simp only [cell, strip_apply]; split_ifs with i
    · grw [k σ (mem_boxAt.2 i), depth, Real.exp_neg]; field_simp; rfl
    · simpa using p.1 σ
  rw [← e, excess_sup_eq_add₃, sup_idem, excess_self₃, add_zero, dist_comm, Real.dist_eq, Function.comp, weight, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  grw [deep, b]; field_simp; rfl

theorem shallower (n : 0 ≤ D') (le : D' ≤ D) : Φ.Near S u D' R fun s => Z s ⊔ (Φ.deep u D' s).pow ι :=
  have ⟨A, ψ, C, r, e, p, c, l, h⟩ := z
  ⟨A, ψ, C, r, e, p, c, le.trans_lt l, h.mono fun s ⟨Y, y, e⟩ => ⟨Y, y, by
    dsimp only; rw [← e, sup_assoc, ← pow_sup, sup_eq_right.2 (Φ.deep_anti n le s)]⟩⟩

theorem map (f : Mat ι κ) : Φ.Near S u D (R.map f) fun s => (Z s).map f ⊔ (Φ.deep u D s).pow κ := by
  obtain ⟨A, ψ, C, r, rfl, p, c, l, h⟩ := z
  refine ⟨_, ψ, (extent ψ + 1) * C, r.map f, rfl, p, c, l, ?_⟩
  filter_upwards [h, eventually_short one_pos] with s ⟨Y, y, e⟩ o
  exact ⟨_, mul_assoc (extent ψ + 1) C _ ▸ y.map (r.mono o.2.2) p c f, by rw [← e, Lin.Sub.map_sup, sup_assoc, sup_eq_right.2 (pow_map_le f (Φ.deep u D s))]⟩

theorem common (v : Φ.Near S u D T V) : ∃ A B ψ C C', Φ.Family S A ∧ Φ.Family S B ∧ A u = R ∧ B u = T ∧ Square.Profile ψ ∧ Continuous ψ ∧ D < Φ.depth ψ u ∧
    ∀ᶠ s in cells Q S, ∃ X Y, Φ.IsTaylor s.2 ψ (C * (s.1 * mass (cell u s.1 1))) A X ∧ Φ.IsTaylor s.2 ψ (C' * (s.1 * mass (cell u s.1 1))) B Y ∧
      X ⊔ (Φ.deep u D s).pow ι = Z s ∧ Y ⊔ (Φ.deep u D s).pow κ = V s := by
  obtain ⟨A, ψ, C, r, rfl, p, c, l, h⟩ := z; obtain ⟨B, ψ', C', r', rfl, p', c', l', h'⟩ := v
  refine ⟨A, B, ψ ⊓ ψ', (extent ψ + 1) * C, (extent ψ' + 1) * C', r, r', rfl, rfl, p.inf p', c.min c', by simp only [depth, Pi.inf_apply] at *; grind, ?_⟩
  filter_upwards [h, h', eventually_short one_pos] with s ⟨X, x, e⟩ ⟨Y, y, e'⟩ o
  simp only [mul_assoc]
  exact ⟨X, Y, x.smaller (r.mono o.2.2) p c (p.inf p') inf_le_left, y.smaller (r'.mono o.2.2) p' c' (p.inf p') inf_le_right, e, e'⟩

theorem sup (v : Φ.Near S u D R' Z') : Φ.Near S u D (R ⊔ R') fun s => Z s ⊔ Z' s := by
  obtain ⟨A, B, ψ, C, C', r, r', rfl, rfl, p, c, l, h⟩ := z.common v
  refine ⟨_, ψ, (extent ψ + 1) * (C + C'), r.sup r', rfl, p, c, l, ?_⟩
  filter_upwards [h, eventually_short one_pos] with s ⟨X, Y, x, y, e, e'⟩ o
  exact ⟨_, (x.sup y (r.mono o.2.2) (r'.mono o.2.2) p c).mono (by linarith), by rw [sup_sup_distrib_right, e, e']⟩

theorem exists_inf_comap (v : Φ.Near S u D T V) (n : 0 ≤ D) (f : Mat ι κ) : ∃ Z, Φ.Near S u D (R ⊓ (T ⊔ ball D).comap f) Z := by
  obtain ⟨A, B, ψ, C, C', r, r', rfl, e, p, c, l, h⟩ := z.common (v.sup (near_ball n le_rfl u))
  rw [← show B u ⊔ ball (Φ.depth ψ u) = T ⊔ ball D by rw [e, sup_assoc, sup_of_le_left (a := ball D) (ball_le_ball l.le)]]
  refine (r.inf_comap r' (Φ.continuous_depth c) f).exists_near (C := (extent ψ + 1) * (C + C') + 1) p c l ?_
  filter_upwards [h, eventually_short one_pos] with s ⟨X, Y, x, y, _⟩ o
  exact ⟨_, x.inf_comap y (r.mono o.2.2) (r'.mono o.2.2) p c f (by linarith [mul_pos o.1 (mass_cell_pos (u := u) o.1)])⟩

theorem tendsto_excess₂ (v : Φ.Near S u D T V) (n : 0 ≤ D) (f : Mat ι κ) :
    Tendsto (fun s => Φ.weight u s * exc ((Z s).map f) (V s)) (cells Q S) (𝓝 (len (R.map f) (T ⊔ ball D))) := by
  have h := (((z.map f).sup v).tendsto n).sub (v.tendsto n)
  have := (z.map f).le; have := v.le
  rw [len_sup_eq .., add_sub_cancel_right] at h
  obtain ⟨_, _, _, -, -, -, -, -, k⟩ := v
  refine h.congr' (k.mono fun s ⟨_, _, e⟩ => ?_)
  have l := le_sup_right.trans e.le
  simp only [exc, sup_assoc, sup_eq_left.2 l, sup_eq_right.2 l]; ring

end Near
end HugePrime
end RankTwoForms.Integers
