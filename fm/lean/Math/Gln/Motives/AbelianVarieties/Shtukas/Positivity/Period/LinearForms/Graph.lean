import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.LinearForms.SmallAtCrossing
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Forms
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Fibre
open scoped ENNReal
open scoped Matrix

variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m)
variable [StateTheory] [HeightAverageLaws] [ElementFunctorNoiseTheory] [Chebotarev] [W.HasShtukas] [S.HasAverages]
  {φ : W.Fibre I} {τ : ℕ} {s s' δ : I → ℝ}

def all (φ : W.Fibre I) (δ s s' : I → ℝ) (τ : ℕ) := φ.N (S.P s τ) ⊔ φ.N (S.Lo δ τ) ⊔ (φ.N (S.P s' τ) ⊔ φ.N (S.ResidueFlag τ))

theorem all_mem {f : ∀ i, Res ℤ_[2] S.A (S.n i) →+ Res ℤ_[2] ℤ_[2] (S.n i)} {B y} (hy : y ∈ all S φ δ s s' τ)
    (a : ∀ y ∈ φ.N (S.P s τ), φ.hom f y ∈ φ.N B) (b : ∀ y ∈ φ.N (S.P s' τ), φ.hom f y ∈ φ.N B)
    (c : ∀ y ∈ φ.N (S.Lo δ τ), φ.hom f y ∈ φ.N B) (d : ∀ y ∈ φ.N (S.ResidueFlag τ), φ.hom f y ∈ φ.N B) : φ.hom f y ∈ φ.N B :=
  (show all S φ δ s s' τ ≤ (φ.N B).comap (φ.hom f) from sup_le (sup_le a c) (sup_le b d)) hy

variable (h : S.flags.Near δ s) (h' : S.flags.Near δ s') (hτ : τ ≤ 3 * S.top)
include h h' hτ

theorem digits_all {y} (hy : y ∈ all S φ δ s s' τ) : Digits S τ y := fun l =>
  have h1 : (τ : ℝ) ≤ 10 * S.top := mod_cast (by omega)
  all_mem S hy (fun _ k => digits_P S h.pos' τ.cast_nonneg h1 k l) (fun _ k => digits_P S h'.pos' τ.cast_nonneg h1 k l)
    (fun _ k => digits_Lo S h.pos k l) fun _ k => digits_of_mem_residueFlag S τ.cast_nonneg h1 k l

theorem perp_all {y} {u : Fin S.k → ℝ} (hu : ∀ γ ∈ S.F.H, ∑ l, u l * S.flat (S.F.π γ) l = 0) (hy : y ∈ all S φ δ s s' τ) :
    Ann S τ y fun _ => u := by
  have := bounds S
  have h0 : (0 : ℝ) ≤ τ := by positivity
  have h1 : (τ : ℝ) ≤ 3 * S.top := mod_cast hτ
  have hw (l) : I.SizeLE (fun _ => u l) 0 := .const _
  have P {s} (hs : ∀ i, 0 < s i) (y) (hy : y ∈ φ.N (S.P s τ)) : Kills S τ 0 y (fun _ => 0) fun _ => u := by
    refine out_β S (b := 3 + S.a + 0) (fit_one_one S hs) hy h0 (by linarith) (by linarith) (form_unit S le_rfl hw) fun ω us o =>
      form_point S (u := fun _ => 0) le_rfl hw (size_point S S.size_x us _) (o.mono fun i o => ⟨by simp, ?_⟩)
    simp [mul_left_comm (u _), ← Finset.mul_sum, hu _ o.1]
  refine ⟨hw, all_mem S hy (P h.pos') (P h'.pos') (fun y hy => ?_) fun y hy =>
    hom_mem_N_of_mem_Un S (b := 3 + S.a + 0) hy h0 (by linarith) (by linarith)
      (form_point S (u := fun _ => 0) le_rfl hw (size_one S) (.of_forall fun i => ⟨by simp, ?_⟩))⟩
  · refine kills_iff.2 ?_
    simp [ev_zero, (of_Lo S h.pos hy).2]
  · simp [mul_left_comm (u _), ← Finset.mul_sum, S.π_one ▸ hu _ (one_mem _)]

theorem kills_all (hZ : TwoAdicPartInSpreadFlag S) {x' : I → ℝ} (hx : I.HasSize x' (4 * S.top)) :
    ∀ᶠ ω in I.nearly fun i => windowLaw W (x' i), S.Over (fun i => S.X.lab (ω i)) →
      ∀ y ∈ all S (W.fibre I ω (depth S δ)) δ s s' τ, Kills S τ (4 * S.top) y (fun i => m.V.ρ (W.frob (ω i)))
        fun i l => W.char (ω i) * S.flat (S.F.π (S.X.g (ω i)))ᵀ l := by
  have := bounds S
  have h0 : (0 : ℝ) ≤ τ := by positivity
  have h1 : (τ : ℝ) ≤ 3 * S.top := mod_cast hτ
  have a0 : (0 : ℝ) < 4 * S.top := by linarith
  filter_upwards [nearly_usual S (hx.tendsto_atTop a0),
    kills_P S 1 hZ hx (by linarith) h.pos' h.pos h.le hτ (by push_cast; linarith),
    kills_P S 1 hZ hx (by linarith) h'.pos' h.pos h'.le hτ (by push_cast; linarith),
    form_window S (σ := τ + S.a - 3) (b := 4 * S.top) (fun ω => m.V.ρ (W.frob ω)) hx a0 h.pos (depth_nonneg S h.pos)
      ((depth_le S h.pos (Shtuka.standard_self h.pos).sizeLE).mono fun _ h => h.1) (by linarith) (by linarith)
      fun q g sz => by simpa using covector_pow (W := W) 1 g sz a0.le h.pos] with ω us a b f o y hy
  simp only [pow_one, Nat.cast_one, one_mul] at a b
  obtain ⟨u, hu⟩ := us.trace o
  refine all_mem S hy (a o) (b o) (fun y hy => kills_Lo S _ (f o) h.pos hy h0 a0.le (by linarith)) fun y hy =>
    hom_mem_N_of_mem_Un S (b := 3 + S.a + 4 * S.top) hy h0 (by linarith) (by linarith) <| form_point S (u := fun i => S.x i * u i) a0.le
      (fun l => (size_window hx us.window).sizeLE.mul_negligible (size_π S _ _ _)) (size_one S) (hu.mono fun i hu => ⟨?_, ?_⟩)
  · rw [← nsmul_eq_mul, map_nsmul, hu.1]; simp
  · change _ * ∑ l, W.char (ω i) * S.flat (S.F.π (S.X.g (ω i)))ᵀ l * _ = _
    rw [Finset.sum_congr rfl fun l _ => mul_mul_mul_comm _ _ _ _, ← Finset.mul_sum, flat_dot, one_mul]
    push_cast
    linear_combination S.x i * S.M i * hu.2

theorem ann_generic (hZ : TwoAdicPartInSpreadFlag S) {A : Set S.X.G} (oA : IsOpen A) (ne : A.Nonempty) (sub : A ⊆ S.F.H) :
    ∃ γ : I → S.X.G, (∀ᶠ i in I.𝒰, γ i ∈ A) ∧ ∀ y ∈ all S (W.generic I) δ s s' τ, (W.generic I).hom S.flags.y₂ y = 0 →
      Kills S τ 0 y (fun _ => 0) fun i l => round (S.M i * S.flat (S.F.π (γ i))ᵀ l) / S.M i := by
  have := bounds S
  have h0 : (0 : ℝ) ≤ τ := by positivity
  have h1 : (τ : ℝ) ≤ 3 * S.top := mod_cast hτ
  have a0 : (0 : ℝ) < 4 * S.top := by linarith
  have hx := Index.HasSize.exp (I := I) (4 * S.top)
  have M0 (i) : (0 : ℝ) < S.M i := mod_cast S.M_pos i
  let T (i : I) := W.oplus (W.oplus (S.P s τ i) (S.Lo δ τ i)) (W.oplus (S.P s' τ i) (S.ResidueFlag τ i))
  let add (i : I) := (AddMonoidHom.id (Res ℤ_[2] S.A (S.n i))).coprod (.id _)
  have sP {s : I → ℝ} (hs : ∀ i, 0 < s i) (φ : W.Fibre I) : φ.State (S.P s τ) := state_avg S (fit_one_one S hs) φ τ
  have s₁ (φ : W.Fibre I) := (sP h.pos' φ).oplus (S.state_Lo h.pos φ τ)
  have s₂ (φ : W.Fibre I) := (sP h'.pos' φ).oplus (S.state_residueFlag φ τ)
  have e (φ : W.Fibre I) : all S φ δ s s' τ = (φ.N T).map (φ.hom fun i => (add i).coprod (add i)) := by
    have : (φ.hom fun i => AddMonoidHom.id (Res ℤ_[2] S.A (S.n i))) = .id _ := AddMonoidHom.ext hom_id
    rw [(s₁ φ).map_coprod (s₂ φ), (sP h.pos' φ).map_coprod (S.state_Lo h.pos φ τ),
      (sP h'.pos' φ).map_coprod (S.state_residueFlag φ τ)]
    simp only [this, AddSubgroup.map_id, all]
  have iff (φ : W.Fibre I) (w : I → Fin S.k → ℝ) : OnKer φ T (fun i => (S.flags.y₂ i).comp ((add i).coprod (add i)))
      (fun i => (Res.map (S.n i) (S.form i 0 (w i))).comp ((add i).coprod (add i))) (S.β (τ + 3 + S.a + 0)) ↔
      ∀ y ∈ all S φ δ s s' τ, φ.hom S.flags.y₂ y = 0 → Kills S τ 0 y (fun _ => 0) w := by
    simp only [e, AddSubgroup.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Kills, hom_hom, OnKer]
  let H (i : I) := δ i * Real.exp ((S.a + 1) * I.U i)
  have le {s} (h : S.flags.Near δ s) : ∀ᶠ i in I.𝒰, s i * I.U i ≤ 1 * H i :=
    ((h.ge.mul I.hasSize_U.sizeLE).eventually_lt (b := S.a + 1) (by simp)).mono fun i k => by
      rw [one_mul, ← div_le_iff₀' (h.pos i), mul_div_right_comm]; exact le_of_abs_le k.le
  have lP {s} (h : S.flags.Near δ s) : W.Light (S.P s τ) H := ((averages S τ).light (fit_one_one S h.pos')).mono one_pos (le h)
  have lL : W.Light (S.Lo δ τ) H := (S.low_Lo h.pos τ).light.mono one_pos <| .of_forall fun i => by
    rw [one_mul]; exact le_mul_of_one_le_right (h.pos i).le (Real.one_le_exp (mul_nonneg (by positivity) (I.U_nonneg i)))
  obtain ⟨c, hc, dense⟩ := S.cover.dense oA ne
  obtain ⟨ω, hω, k⟩ := onKer_generic (T := T) (Δ := depth S δ) (A := {ω | S.X.g ω ∈ A})
    (s := fun i => Fintype.piFinset fun _ : Fin S.k => Finset.Icc (-S.M i : ℤ) (S.M i))
    (r := fun i ω l => round (S.M i * S.flat (S.F.π (S.X.g ω))ᵀ l))
    (f := fun i => (S.flags.y₂ i).comp ((add i).coprod (add i)))
    (g := fun i r => (Res.map (S.n i) (S.form i 0 fun l => r l / S.M i)).comp ((add i).coprod (add i)))
    ((s₁ _).oplus (s₂ _)) (S.state_β _ (τ + 3 + S.a + 0)) (((lP h).oplus lL).oplus ((lP h').oplus (S.light_residueFlag _ _)))
    (S.light_β _ _) (fun i ω => Fintype.mem_piFinset.2 fun l => by
      have a := abs_le.1 (show |S.flat (S.F.π (S.X.g ω))ᵀ l| ≤ 1 from abs_π S _ _ _)
      have := M0 i
      rw [Finset.mem_Icc, round_eq, Int.le_floor, Int.floor_le_iff]
      push_cast
      constructor <;> nlinarith) (by
      have sz := ((Index.HasSize.exp (S.a + 1)).sizeLE.mul
        (((S.size_M.sizeLE.const_mul 2).add ((Index.SizeLE.const 1).mono (by norm_num))).pow S.k)).mul
        ((Index.HasSize.const two_pos).div hx.sqrt).sizeLE
      filter_upwards [sz.eventually_lt (b := -S.K) (by linarith), (hx.tendsto_atTop a0).eventually_ge_atTop 1] with i a b
      have p := h.pos i
      refine ⟨b, by positivity, ?_⟩
      have : (Finset.Icc (-S.M i : ℤ) (S.M i)).card = 2 * S.M i + 1 := by simp; omega
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (le_of_abs_le a.le) p.le)
      rw [Fintype.card_piFinset_const, this]
      push_cast
      simp only [H]; ring) hc ((hx.tendsto_atTop a0).eventually dense) (by
      filter_upwards [nearly_usual S (hx.tendsto_atTop a0), kills_all S h h' hτ hZ hx] with ω us k hω
      refine (iff _ _).2 fun y hy y0 => ?_
      have k := kills_iff.1 (k (hω.mp (us.sees.mono fun i a b => ⟨sub b, a.1 (sub b)⟩)) y hy)
      have sz := size_window hx us.window
      have r (l) := size_round fun i => S.M i * S.flat (S.F.π (S.X.g (ω i)))ᵀ l
      refine (digits_all S h h' hτ hy).kills (c := fun i => W.char (ω i)) (sz.cast (by simp) rfl) (fun l => ?_) (by simp [y0])
        (fun l => ?_) (by rw [add_zero, ev_of_zero y0]; exact k) h0 le_rfl a0.le (by linarith)
      · exact ((size_rounded (S.size_M.sizeLE.mul_negligible (size_π S _ _ _)) (by norm_num)).mul
          S.size_M.inv.sizeLE).mono (by simp)
      · refine (((size_round fun i => S.M i * S.x i * (W.char (ω i) * S.flat (S.F.π (S.X.g (ω i)))ᵀ l)).mono (by linarith)).sub
          ((sz.mul S.size_x).sizeLE.mul (r l))).cast (fun i => ?_) le_rfl
        have := (M0 i).ne'
        push_cast
        generalize round (S.M i * S.x i * (W.char (ω i) * S.flat (S.F.π (S.X.g (ω i)))ᵀ l)) = a
        generalize round (S.M i * S.flat (S.F.π (S.X.g (ω i)))ᵀ l) = b
        field_simp; ring)
  exact ⟨fun i => S.X.g (ω i), hω, (iff _ _).1 k⟩

theorem graph (hZ : TwoAdicPartInSpreadFlag S) : S.flags.Graph (W.generic I) τ (all S (W.generic I) δ s s' τ) := by
  intro y hy y0
  refine AddSubgroup.mem_iInf.2 <| (digits_all S h h' hτ hy).small y0 τ.cast_nonneg (mod_cast (by omega)) fun u u0 => ?_
  by_cases hu : ∀ γ ∈ S.F.H, ∑ l, u l * S.flat (S.F.π γ) l = 0
  · exact ⟨_, u, perp_all S h h' hτ hu hy, tendsto_const_nhds, by rwa [Ne, dotProduct_self_eq_zero]⟩
  push Not at hu
  obtain ⟨γ₀, hγ₀, ne⟩ := hu
  obtain ⟨C, hC⟩ := S.F.lipschitz
  have cont : Continuous fun γ => S.flat (S.F.π γ)ᵀ := continuous_pi fun l =>
    (LipschitzWith.of_dist_le' (K := C) fun γ γ' => hC γ γ' _ _).continuous
  let f (γ : S.X.G) := |S.flat (S.F.π γ)ᵀ ⬝ᵥ u|
  have cf : Continuous f := (cont.dotProduct continuous_const).abs
  have f0 : 0 < f γ₀⁻¹ := abs_pos.2 (by rwa [S.π_inv hγ₀, Matrix.transpose_transpose, dotProduct_comm])
  obtain ⟨γ, hγ, k⟩ := ann_generic S h h' hτ hZ (A := S.F.H ∩ {γ | f γ₀⁻¹ / 2 < f γ})
    (S.F.sees.1.inter (isOpen_lt continuous_const cf)) ⟨γ₀⁻¹, inv_mem hγ₀, half_lt_self f0⟩ Set.inter_subset_left
  obtain ⟨γ₁, -, t⟩ := isCompact_univ.ultrafilter_le_nhds (I.𝒰.map γ) (by simp)
  have t : Tendsto γ I.𝒰 (𝓝 γ₁) := t
  have tv (l) : Tendsto (fun i => (round (S.M i * S.flat (S.F.π (γ i))ᵀ l) / S.M i : ℝ)) I.𝒰 (𝓝 (S.flat (S.F.π γ₁)ᵀ l)) := by
    have := (((size_round fun i => S.M i * S.flat (S.F.π (γ i))ᵀ l).mul S.size_M.inv.sizeLE).tendsto_zero (by norm_num)).add
      (tendsto_pi_nhds.1 ((cont.tendsto _).comp t) l)
    rw [zero_add] at this
    refine this.congr fun i => ?_
    have : (S.M i : ℝ) ≠ 0 := mod_cast (S.M_pos i).ne'
    simp only [Function.comp]
    field_simp; ring
  exact ⟨_, _, ⟨fun l => size_of_tendsto (tv l), k y hy y0⟩, tendsto_pi_nhds.2 tv, abs_pos.1 <|
    (half_pos f0).trans_le (ge_of_tendsto ((cf.tendsto _).comp t) (hγ.mono fun _ h => h.2.le))⟩

end ShtukaTheory.Positive.Forms
