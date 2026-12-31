import Gln.GaussianModel.RankTwo.Congruence.Rows.Bound.Main
import Gln.GaussianModel.RankTwo.Congruence.Rows.CellSums
import Gln.GaussianModel.RankTwo.Congruence.Rows.ExponentBound
import Gln.GaussianModel.RankTwo.Leaf.Columns.BlockChangeOfBasis

noncomputable section
namespace RankTwoForms.Congruence.Rows
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Lattices Filter Topology Finset MeasureTheory Leaf Leaf.Column

section
variable {K : Lin} [Tensor K] [ValuedField K] {Q : Type} (p : RayPrime) (𝒰 : Ultrafilter ℝ) (𝒱 : Ultrafilter Q) (𝓕 : ℝ → (Fld → K.Sub Unit) → Prop)

variable (K) in
structure RowFactor where
  ϱ : ℝ
  sites : Set Site
  kernel : Fld → K.Sub Unit
  t : ℝ

structure RowWitness (R : RowFactor K) (A : G × Q → K.Sub Unit) (M : K.Mod Unit) (w θ : ℝ) (n : ℕ) where
  I : G × Q → K.Sub Unit
  (v D e : ℝ)
  Z : Witness M A I θ
  system : IsSystem 𝒰 𝒱 ⊤ I v
  block : RowBlock p 𝒰 𝒱 𝓕 I v D n θ R.ϱ R.sites R.kernel R.t
  pos : 0 < D
  le_θ : D / n ≤ θ
  le_e : D / n ≤ e
  width : Z.length * (D * v) ≤ w

variable {c : ℕ} (cell : Lat → Fin c) (W : G → ℝ)

def tilt (i : Fin c) : ℝ := mean 𝒰 fun g => ((if cell (neighbour p g) = i then 1 else 0) - volume.real (cell ⁻¹' {i})) * W g

theorem sum_tilt (m : Measurable cell) (χ : Fin c → Bool) : ∑ i with χ i, tilt p 𝒰 cell W i =
    mean 𝒰 fun g => ((χ (cell (neighbour p g))).toNat - volume.real {Λ | χ (cell Λ)}) * W g := by
  unfold tilt; rw [← Weight.map_sum]
  refine Weight.congr _ fun g => ?_
  rw [← sum_mul, sum_sub_distrib, sum_measureReal_preimage_singleton _ fun i _ => m (measurableSet_singleton i)]
  cases h : χ (cell (neighbour p g)) <;> simp [h]

end

theorem rows {a w γ : ℝ} {c : ℕ} (ha : 0 < a) (hw : 0 < w) (hγ : 0 < γ) (hc : 0 < c) : ∀ᶠ H in atTop, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
    ∀ᶠ η in 𝓝[>] 0, ∀ᶠ p : RayPrime in cofinite, ∀ {K : Lin} [Tensor K] [ValuedField K] {Q : Type} {𝒰 : Ultrafilter ℝ} {𝒱 : Ultrafilter Q} {𝓕 R A r h}
      (M : Bool → K.Mod Unit) (s : Lat → ℝ) k, (𝒰 : Filter ℝ) ≤ atTop → IsSystem 𝒰 𝒱 ⊤ A r → PowerRule p 𝒰 𝒱 𝓕 ⊤ A r (p * a) (h + 20 * (H + 1)) η →
      RowWitness p 𝒰 𝒱 𝓕 R A (M false) w θ n → (∀ b, M b ≲ ball 0 ∧ mean 𝒰 (tubeLen 𝒱 A (ball k) (M b ⊔ ball (k + 1))) ≤ γ * r) →
      Measurable s → (∀ Λ, |s Λ| ≤ h) → ∀ W : G → ℝ, (∀ g, tubeExp 𝒱 A (M true ⊔ ball (k + 1)) (M false ⊔ ball (k + 1)) g / r + s g = W g) → Tame W →
      (∀ t, OnColumns p 𝒰 (fun g => clip H (W g + t)) γ) → ∃ t, (mean 𝒰 fun g => if |W g + t| ≤ H then 0 else 1) ≤ γ ∧
        ∀ (cell : Lat → Fin c) (χ : Fin c → Bool) (P : ∀ i, RowWitness p 𝒰 𝒱 𝓕 R A (M (χ i)) w θ n), Measurable cell →
          ∑ i, (mean 𝒰).restrict (neighbour p ⁻¹' (cell ⁻¹' {i})) ((P i).Z.degree 𝒱 (P i).D r (P i).e) ≤
            a + ∑ i with χ i, tilt p 𝒰 cell (fun g => clip H (W g + t)) i + (3 * w + 3) * γ := by
  filter_upwards [Tightness.out (2 * a + γ) hγ, eventually_gt_atTop 0] with H tight hH
  filter_upwards [RowsHalf.out ha hH hw hγ c hc] with θ half
  filter_upwards [half, eventually_gt_atTop 0] with n half hn
  filter_upwards [half] with η half
  filter_upwards [half, tight] with p half tight K _ _ Q 𝒰 𝒱 𝓕 R A r h M s k u sys rule P₀ hM ms bs W e tame col
  have hr := sys.pos
  have bound {χ : Fin c → Bool} (P : ∀ i, RowWitness p 𝒰 𝒱 𝓕 R A (M (χ i)) w θ n) t := half 𝒰 𝒱 𝓕 ⊤ A _ _ _ r h _ _ _ _ u (P · |>.pos) (P · |>.le_θ) sys
    (P · |>.system) (P · |>.block) rule (M · ⊔ ball (k + 1)) s t (fun b => by have := (hM b).1; rw [lat_top]; constructor <;> within) ms bs
  simp only [e] at bound
  obtain ⟨t, out⟩ := tight 𝒰 W u tame.measurable tame.bdd tame.periodic fun t => ⟨(bound (fun _ => P₀) t).1, (col t).trans (by linarith)⟩
  refine ⟨t, out, fun cell χ P m => ?_⟩
  have pos i : 0 < (P i).D / n := div_pos (P i).pos (by positivity)
  choose Z len le using fun i => exists_full (P i).Z (P i).system (hM _).1 (P i).pos.le hr (pos i) (P i).le_e (P i).width k
  have one := (bound P t).2 cell χ Z m fun i => by rw [len, le_div_iff₀ (mul_pos (P i).pos (P i).system.pos)]; exact (P i).width
  let x b := tubeLen 𝒱 A (ball k) (M b ⊔ ball (k + 1))
  have z b g : 0 ≤ x b g := (tubeLen_mem 𝒱 A g).1
  have two := sum_cells_le (mean 𝒰) (fun g => cell (neighbour p g)) (|W · + t| ≤ H) 0 (x := fun g => (w + 1) / r * max (x true g) (x false g))
    (fun i => bdd_degree (P i).Z) (fun i => bdd_degree (Z i)) ((Bdd.const _).mul ((bdd_tubeLen 𝒱 A).max (bdd_tubeLen 𝒱 A)))
    (fun g => by have := z true g; positivity) (fun i _ => degree_le _ sys (P i).system (hM _).1 (P i).pos.le ((pos i).trans_le (P i).le_e) (P i).width)
    fun i => (le i).mono fun g l => l.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by cases χ i; exacts [le_max_right .., le_max_left ..]) (by positivity)))
  have three : (mean 𝒰 fun g => max (x true g) (x false g)) ≤ 2 * γ * r := by
    have k b : Bdd (x b) := bdd_tubeLen 𝒱 A
    grw [(mean 𝒰).mono (fun g => max_le_add_of_nonneg (z true g) (z false g)) ((k _).max (k _)) ((k _).add (k _)), Weight.map_add]
    linarith [(hM true).2, (hM false).2]
  rw [Weight.const_mul, neg_zero, add_zero] at two
  grw [three, out, show (w + 1) / r * (2 * γ * r) = 2 * (w + 1) * γ by field_simp] at two
  rw [sum_tilt _ _ _ _ m]
  exact two.trans (by simp only [Witness.degree]; linarith)

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {c : ℕ}

theorem isSystem_of_sized {T : Setting K 𝓛} {X r n} (h : T.Sized X r n) : IsSystem T.𝒰 (T.S.point T.ρ) ⊤ (T.V.tube X) r :=
  Tube.isSystem T.V X (T.generic _) h.pos h.rank

theorem eventually_tight {T : Setting K 𝓛} {X r o η M} (h : T.Typed X r o η M) :
    ∀ᶠ k in atTop, mean T.𝒰 (T.length X (ball k) (M ⊔ ball (k + 1))) ≤ η * r := by
  obtain ⟨_, m, z, -, -, k, l⟩ := h.order
  filter_upwards [eventually_ge_atTop k] with k' le
  refine le_trans ?_ ((le_mul_of_one_le_left (Weight.nonneg _ (fun g => (tubeLen_mem _ _ g).1) (bdd_tubeLen _ _)) (by linarith)).trans l)
  refine Weight.mono _ (fun g => le_of_tendsto_of_tendsto' (Column.tendsto_len _ _ _ _ g) (Column.tendsto_len _ _ _ _ g) fun q => ?_) (bdd_tubeLen _ _) (bdd_tubeLen _ _)
  simpa only [twist_ball, add_comm (1 : ℝ), sup_right_comm M (sub _)] using
    len_sup_twist_mono (ball_le_ball le) (le_refl (M ⊔ sub (T.V.tube X (g, q)))) zero_le_one

structure Compared (T : Setting K 𝓛) (𝓕 : ℝ → (Fld → K.Sub Unit) → Prop) (R : RowFactor K) (X X' : Marked 𝓛) (r r' : ℝ) (M : Bool → K.Mod Unit)
    (d : G → ℝ) (n₁ n₂ w θ : ℝ) (n : ℕ) (η B ε γ : ℝ) (cell : Lat → Fin c) (u : Fin c → ℝ) : Prop where
  sum_eq : ∑ i, u i = 0
  rows (χ : Fin c → Bool) (P : ∀ i, RowWitness T.V.p T.𝒰 (T.S.point T.ρ) 𝓕 R (T.V.tube X) (M (χ i)) w θ n) :
    ∑ i, T.above (cell ⁻¹' {i}) ((P i).Z.degree (T.S.point T.ρ) (P i).D r (P i).e) ≤ n₁ + ∑ i with χ i, u i + γ
  columns (χ : Fin c → Bool) (P : ∀ i, T.Probe X' (M (χ i)) (cell ⁻¹' {i}) w η B ε) :
    ∑ i, T.above (cell ⁻¹' {i}) ((P i).gain · / r') ≤ n₂ + ∑ i with χ i, (u i + T.above (cell ⁻¹' {i}) d) + γ

theorem comparison [ColumnsHalf] {n₁ C w γ : ℝ} (ha : 0 < n₁) (hC : 0 ≤ C) (hw : 0 < w) (hγ : 0 < γ) (hc : 0 < c) :
    ∃ h₀, ∀ᶠ η in 𝓝[>] 0, ∀ᶠ θ in 𝓝[>] 0, ∀ B > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, ∀ᶠ η' in 𝓝[>] 0, ∀ᶠ p : RayPrime in cofinite,
      ∀ {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} (T : Setting K 𝓛) {𝓕 R X X' r r' M d m n₂ h} {s : Lat → ℝ},
        T.V.p = p → T.κ ≤ ε → Measurable s → (∀ Λ, |T.κ * s Λ| ≤ h) → T.Types X r M (s ·) d m C η → T.Types X' r' M (s ·) d n₂ C η →
        (∀ k, (mean T.𝒰 fun g => |tubeExp (T.S.point T.ρ) (T.V.tube X') (M true ⊔ ball k) (M false ⊔ ball k) g / r' -
          tubeExp (T.S.point T.ρ) (T.V.tube X) (M true ⊔ ball k) (M false ⊔ ball k) g / r|) = 0) →
        PowerRule T.V.p T.𝒰 (T.S.point T.ρ) 𝓕 ⊤ (T.V.tube X) r (T.V.p * n₁) (h + h₀) η' →
        RowWitness T.V.p T.𝒰 (T.S.point T.ρ) 𝓕 R (T.V.tube X) (M false) w θ n →
        ∀ cell : Lat → Fin c, Measurable cell → ∃ u, Compared T 𝓕 R X X' r r' M d n₁ n₂ w θ n η B ε γ cell u := by
  obtain ⟨γ, pos, rfl⟩ : ∃ x > 0, (3 * w + 3 + C) * x = γ := ⟨γ / (3 * w + 3 + C), by positivity, by field_simp⟩
  replace hγ := pos
  obtain ⟨H, row, hH⟩ := ((rows ha hw hγ hc).and (eventually_ge_atTop 0)).exists
  refine ⟨20 * (H + 1), ?_⟩
  filter_upwards [ColumnsHalf.out C w c hγ, Ioo_mem_nhdsGT hγ] with η col hη
  filter_upwards [row] with θ row B hB
  filter_upwards [col B hB H hH] with ε col
  refine row.mono fun n row => row.mono fun η' row => ?_
  filter_upwards [row, col] with p row col τ F K _ _ _ 𝒜 𝓛 T 𝓕 R X X' r r' M d m n₂ h s hp hκ ms bs ty ty' same rule P₀ cell mc
  subst hp
  obtain ⟨_, _, -, sized, t₁, t₀, -⟩ := ty.typed
  obtain ⟨_, _, -, sized', -⟩ := ty'.typed
  have sys := isSystem_of_sized sized
  have bd b : M b ≲ ball 0 := by cases b; exacts [t₀.bounded, t₁.bounded]
  obtain ⟨k, k₁, k₀, col⟩ := ((eventually_tight t₁).and ((eventually_tight t₀).and
    ((tendsto_atTop_add_const_right _ 1 tendsto_id).eventually (col T X' r' M _ d n₂ rfl hκ ty')))).exists
  let W (g : G) := tubeExp (T.S.point T.ρ) (T.V.tube X) (M true ⊔ ball (k + 1)) (M false ⊔ ball (k + 1)) g / r + T.κ * s g
  have tame : Tame W := by
    have := bd true; have := bd false
    exact .add (.div_const ⟨(continuous_tubeExp _ sys.continuous).measurable, bdd_tubeExp _ _, by simp [tubeExp, tubeLen]⟩ r)
      ⟨by fun_prop, ⟨h, fun _ => bs _⟩, by simp⟩
  replace col t := col (W · + t) t (tame.add (.const t)) <| le_of_eq_of_le (.trans (Weight.congr _ fun g => by simp [W]) (same (k + 1))) hη.1.le
  have le : η * r ≤ γ * r := mul_le_mul_of_nonneg_right hη.2.le sys.pos.le
  obtain ⟨t, out, row⟩ := row M (T.κ * s ·) k T.le sys rule P₀ (fun b => ⟨bd b, by cases b; exacts [k₀.trans le, k₁.trans le]⟩)
    (by fun_prop) bs W (fun _ => rfl) tame (col · |>.1)
  refine ⟨tilt T.V.p T.𝒰 cell fun g => clip H (W g + t), by simpa using sum_tilt _ _ _ _ mc fun _ => true,
    fun χ P => (row cell χ P mc).trans (by nlinarith), fun χ P => ?_⟩
  have one := (col t).2 cell χ P mc
  have e i : ((P i).gain · / r') = (P i).Z.degree (T.S.point T.ρ) (P i).D r' (P i).e := funext fun _ => mul_div_right_comm ..
  have b i : Bdd ((P i).gain · / r') := e i ▸ bdd_degree _
  have two := sum_cells_le (w := w) (mean T.𝒰) (fun g => cell (neighbour T.V.p g)) (|W · + t| ≤ H) C b b (.const 0) (by simp)
    (fun i _ z => by
      simpa only [← e] using degree_le (P i).Z (isSystem_of_sized sized') (P i).rebased.isSystem (bd _)
        ((inv_pos.2 hB).le.trans (P i).degree.1) ((inv_pos.2 hB).trans_le (P i).le_e) (P i).width z) (by simp)
  have three : (mean T.𝒰 fun g => (χ (cell (neighbour T.V.p g))).toNat * d g) = ∑ i with χ i, T.above (cell ⁻¹' {i}) d := by
    rw [(mean T.𝒰).apply_cells (fun g => cell (neighbour T.V.p g)) fun i g => (χ i).toNat * d g, sum_filter]
    exact sum_congr rfl fun i _ => by cases χ i <;> simp <;> rfl
  rw [Weight.map_add, three, ← sum_tilt _ _ _ _ mc] at one
  grw [out, Weight.const, mul_zero] at two
  rw [sum_add_distrib]
  exact two.trans (by nlinarith)

end RankTwoForms.Congruence.Rows
