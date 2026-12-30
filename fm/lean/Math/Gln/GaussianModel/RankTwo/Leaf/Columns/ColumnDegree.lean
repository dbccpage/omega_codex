import Gln.GaussianModel.RankTwo.Leaf.Columns.BlockChangeOfBasis

noncomputable section
namespace RankTwoForms.Leaf.Column.Setting
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Congruence Rows MeasureTheory
open Lattices hiding move Lat

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {A A' : G × Pt → K.Sub Unit}
  {I R : G × Pt → K.Sub Unit} {M Λ : K.Mod Unit} {η η' r s e n n' ϱ v θ k δ D : ℝ} {t : ℚ} {U : Set Lattices.Lat} {S S₀ : Set Site} {o : G → ℝ}

def full (Z : Witness M A I θ) (k : ℝ) : Witness (M ⊔ ball k) A I θ :=
  { Z with le l := (Z.le l).trans ((twist _).mono le_sup_left), lies_base l := by sites [Z.lies_base l] }

variable (T) in
def gainAt (t : ℚ) (Z : Witness M A I θ) (e : ℝ) (g : G) : ℝ := ultrafilterLimitMean (T.S.point t) fun q => Z.gain e (A (g, q)) (I (g, q))

theorem System.tame_gain (h : T.System A r n) (i : T.Rebased I v n') (t) (Z : Witness M A I θ) (e) : Tame (T.gainAt t Z e) := by
  unfold gainAt; simp only [ultrafilterLimitMean_gain]
  exact .sum _ fun l => ((i.copy _).tame_len h (Z.countable.image _) (fun z => On.image (Z.on_block z) _) (Z.on_kernel l) _ _ _ (lattice_within_without Z e l)).div_const _

theorem tendsto_gain (t) (Z : Witness M A I θ) (e g) : Tendsto (fun q => Z.gain e (A (g, q)) (I (g, q))) (T.S.point t) (𝓝 (T.gainAt t Z e g)) :=
  tendsto_ultrafilterLimitMean _ _ (.sum _ fun l => (Bdd.of_mem fun _ => len_sup_sub_mem (lattice_within_without Z e l) _).div_const _)

theorem gain_anti (Z : Witness M A I θ) (p : 0 < s) (l : s ≤ e) (a i) : Z.gain e a i ≤ Z.gain s a i := by
  simp only [Witness.gain_eq, Witness.without, sup_right_comm _ (twist _ _)]
  exact sum_le_sum fun _ _ => len_sup_twist_div_anti _ _ p l

theorem full_lattice (Z : Witness M A I θ) (k) : (full Z k).lattice = Z.lattice ⊔ ball k := sup_right_comm ..

theorem lattice_within (Z : Witness M A I θ) : Z.lattice ≲ M := .sup .rfl (finsetSup_within_iff.2 fun i _ => by within [Z.le i])

theorem Based.carry_gain (b : T.Based A o η M (ball k)) (h : T.System A r n) (i : T.Rebased I v n') (Z : Witness M A I θ) {N} (p : 0 < N)
    (slack : r * (n + n') + 2 * η ≤ mean T.𝒰 o + N) (u : T.Outer t δ) (e₀ : 0 < e) :
    (mean T.𝒰 fun g => max 0 (T.gainAt T.ρ Z e g - T.gainAt t (full Z k) e g)) ≤ Z.length * (v * (η + 8 * δ * N / e)) := by
  have tame l t L L' w := (i.copy _).tame_len h (Z.countable.image _) (fun z => On.image (Z.on_block z) _) (Z.on_kernel l) t L L' w
  let f t l := tubeLen (T.S.point t) (fun z => A z ⊔ perm (Z.copy l) (I z)) (full Z k).lattice ((full Z k).without e l)
  let E l g := (tubeLen (T.S.point T.ρ) (fun z => A z ⊔ perm (Z.copy l) (I z)) (ball k) (M ⊔ twist e (ball k)) g + |f t l g - f T.ρ l g|) / e
  have tf t l : Tame (f t l) := tame l _ _ _ (lattice_within_without (full Z k) e l)
  have tE l : Tame (E l) := ((tame l _ (ball k) _ (by within)).add ((tf t l).sub (tf _ l)).abs).div_const e
  refine (Weight.mono _ (fun g => max_le ?_ ?_) ((Tame.const 0).max ((h.tame_gain i ..).sub (h.tame_gain i ..))).2 (Tame.sum univ tE).2).trans ?_
  · exact sum_nonneg fun l _ => div_nonneg (add_nonneg (tubeLen_mem _ _ _).1 (abs_nonneg _)) e₀.le
  · rw [gainAt, gainAt, ultrafilterLimitMean_gain, ultrafilterLimitMean_gain]
    refine (sum_sub_distrib ..).ge.trans (sum_le_sum fun l _ => ?_)
    rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ e₀.le
    have := le_of_tendsto_of_tendsto' (tendsto_len (T.S.point T.ρ) (fun z => A z ⊔ perm (Z.copy l) (I z)) _ _ g (lattice_within_without Z e l))
      ((tendsto_len _ (fun z => A z ⊔ perm (Z.copy l) (I z)) _ _ g (lattice_within_without (full Z k) e l)).add
      (tendsto_len _ (fun z => A z ⊔ perm (Z.copy l) (I z)) (ball k) (M ⊔ twist e (ball k)) g)) fun q => by
        generalize sub (A (g, q) ⊔ perm (Z.copy l) (I (g, q))) = a
        have : (full Z k).without e l ⊔ a = Z.without e l ⊔ a ⊔ ball k := by simp only [full, Witness.without, sup_right_comm _ (ball k)]; rfl
        rw [this, full_lattice, len_sup_of_le le_sup_right, sup_right_comm M]
        refine len_le_of_negligible (sup_le_sup_right (le_sup_left.trans le_sup_left) _) (le_sup_of_le_left ?_) e₀.le
        rw [Witness.lattice, ← insert_erase (mem_univ l), sup_insert, sup_left_comm, Hom.map_sup, sup_comm]
        exact sup_le_sup_right (twist_le _ e₀.le) _
    change _ ≤ f T.ρ l g + _ at this
    change _ - f t l g ≤ _
    linarith [neg_le_abs (f t l g - f T.ρ l g)]
  · rw [Weight.map_sum]
    refine (sum_le_card_nsmul _ _ (v * (η + 8 * δ * N / e)) fun l _ => ?_).trans (by simp)
    obtain ⟨C, Λ, S, φ, a, oA, oM, e₁, e₂⟩ :=
      (i.copy _).straighten h (Z.countable.image _) (fun z => On.image (Z.on_block z) _) (Z.on_kernel l) (Z.lies_base l)
    have v₀ := a.1.pos
    have c := b.mul h a oA oM (by sites)
    have m := a.len_mul T.ρ oA (ball k) (M ⊔ twist e (ball k))
    rw [← e₁ _ (by sites), ← e₁ _ (by sites), ← (e₂ (by within)).2] at m
    have ord {L} (w : L ≲ ball 0) (l : M ⊔ ball k ≤ L) (u : L ≤ sub (span M) ⊔ ball k) := c.ordered (L := φ L)
      ((e₂ w).1.trans (by simpa [e₁ (ball 0) (by sites)] using a.5.1)) (by rw [← e₁ _ oM, ← e₁ _ (by sites), ← SupHomClass.map_sup]; exact OrderHomClass.mono φ l)
      ((OrderHomClass.mono φ u).trans (by rw [SupHomClass.map_sup, e₁ _ (by sites), e₁ _ (by sites), sub_mul_eq, span_mul]))
    have le : (full Z k).without e l ≤ (full Z k).lattice :=
      sup_le (sup_le_sup_left (Finset.sup_mono (subset_univ _)) _) (le_sup_of_le_right ((twist_le _ e₀.le).trans (le_sup (mem_univ _))))
    have w : (full Z k).lattice ≲ ball 0 := (lattice_within _).trans b.self.1.1
    have top : (full Z k).lattice ≤ sub (span M) ⊔ ball k := by rw [full_lattice]; exact sup_le_sup_right (span_le_iff.1 (lattice_within Z).span_le) _
    have sl : r * v * (n + n') + 2 * (v * η) ≤ (mean T.𝒰 (v * o ·)) + v * N := by rw [Weight.const_mul]; nlinarith
    have := (h.aux a oA).carry (ord (le.within.trans w) (le_sup_left.trans le_sup_left) (le.trans top)) (ord w le_sup_left top) sl sl
      (by positivity) u.level (C := 0) (by simp)
    simp only [exp_of_le (OrderHomClass.mono φ le), ← (e₂ (lattice_within_without (full Z k) e l)).2, sub_self, mul_zero, add_zero, u.eq] at this
    obtain ⟨-, -, ζ, -, -, -, z, tight⟩ := b.order
    simp only [E, f, Weight.div_const, Weight.map_add, m]
    grw [this, a.1.mean_mul _ (bdd_tubeLen _ _), tight e e₀.le, z]
    exact le_of_eq (by field_simp)

theorem Outer.mean_lap (u : T.Outer t δ) {f} (a : Tame f) : (mean T.𝒰 fun g => |T.Δ t 1 f g|) ≤ 4 * mean T.𝒰 fun g => |f g| := by
  have r := u.level.pos
  have h := mean_lap_sub (𝒰 := T.𝒰) (p := T.V.p) r a 1 0
  have := a.lap r T.V.p 1
  simp only [sub_zero] at h
  refine (Weight.mono _ (fun g => sub_le_iff_le_add.1 (abs_sub_abs_le_abs_sub _ ((t - T.S.critical + (1 : ℕ))⁻¹ * f g))) this.abs.2
    (Tame.bdd (by fun_prop))).trans ?_
  simp only [Weight.map_add, abs_mul, Weight.const_mul, abs_of_pos (inv_pos.2 r)]
  have := (mean T.𝒰).nonneg fun g => abs_nonneg (f g)
  grw [h, mean_abs_avg_le _ f, u.inv.2, u.le]; linarith

theorem Based.exists_term (b : T.Based A o η M (ball k)) (h : T.System A r n) {B} (i : T.Rebased I v B) (Z : Witness M A I θ) (a : T.Aux R ϱ n' Λ S)
    (c : S₀.Countable) (d : Disjoint S₀ S) (oA : ∀ z, On S₀ (A z)) (oI : ∀ z, On S₀ (I z)) (oM : Lies S₀ M) (lifts : T.Lifts I R ϱ Λ U t (D * δ) (D * (D * δ) * v) η')
    (m : MeasurableSet U) (u : T.Outer t δ) (θ₀ : 0 ≤ θ) (D₀ : 0 < D) (le : D * δ ≤ e) {N} (wN : N ≋ ball 0) :
    ∃ M' L E, M' ≋ ball 0 ∧ T.Ordered (fun z => A z ⊔ R z) L (ϱ * o ·) (ϱ * η) ∧ Tame E ∧ (∀ g, 0 ≤ E g) ∧ T.above U E ≤ r * ϱ * ((Z.length + (D * v)⁻¹) * η' / δ + 4 * θ) ∧
      ∀ g, ϱ * (D * T.gainAt t (full Z k) e g) - T.Δ t 1 (tubeExp (T.S.point t) (fun z => A z ⊔ R z) ((M ⊔ ball k) * Λ) N) g - E g ≤
        avg T.V.p (T.rise t (fun z => A z ⊔ R z) L M') g - T.Δ t 1 (tubeExp (T.S.point t) (fun z => A z ⊔ R z) M' N) g := by
  obtain ⟨Y, y, lifts⟩ := lifts
  have δ₀ := u.pos
  have wM := b.self.1
  have oA' z := On.compl (oA z) d.symm
  have sys := h.aux a oA'
  have lΛ := a.lies; have wΛ := a.lattice
  obtain ⟨X, ⟨σ, f, hX⟩, oX, ge, le', H⟩ := (full Z k).exists_rise wM.1 c a.2 d (by sites)
  obtain ⟨L, rise⟩ := H (D * δ) Λ Y (by positivity) lΛ wΛ.1 y
  specialize le' θ₀
  have wX : X * Λ ≋ ball 0 := lattice_mul (by within) wΛ
  have wM' : (M ⊔ ball k) * Λ ≋ ball 0 := lattice_mul wM wΛ
  have ord : T.Ordered (fun z => A z ⊔ R z) L (ϱ * o ·) (ϱ * η) := by
    refine (b.mul h a oA' (by sites) (by sites)).ordered (rise.le.within.trans wX.1) (by rw [← sup_mul_eq]; exact rise.base) (rise.le.trans ?_)
    have : X ≤ twist (-θ) M ⊔ ball k := by grw [← hX, full_lattice, Z.lattice_le θ₀]; simp [Lies.fixed oM f]
    grw [mul_le_mul_of_apart this (le_refl Λ), sup_mul_eq]
    exact sup_le_sup_right (span_le_iff.1 (by simp)) _
  have wL := ord.1
  set A' := fun z => A z ⊔ R z
  have := h.tame_rank; have := a.1.tame_rank; have := h.tame_gain i t (full Z k) e
  have := sys.tame_len T.ρ (X * Λ) L; have := a.1.tame_len T.ρ Λ (Y ⊔ twist (D * δ) Λ)
  have := i.tame_len a.1 c oI (fun z => On.compl (a.3 z) d) t Y (twist (D * δ) Λ)
  simp only [sup_comm (R _)] at this
  have tx := sys.tame_exp t (X * Λ) ((M ⊔ ball k) * Λ)
  have : Tame (T.Δ t 1 _) := tx.lap u.level.pos _ _
  refine ⟨X * Λ, L, fun g => (Z.length * (rankAt A g * tubeLen (T.S.point t) (fun z => I z ⊔ R z) Y (twist (D * δ) Λ) g) +
    avg T.V.p (tubeLen (T.S.point T.ρ) A' (X * Λ) L) g) / δ + |T.Δ t 1 (tubeExp (T.S.point t) A' (X * Λ) ((M ⊔ ball k) * Λ)) g| +
    |rankAt R g * (D * T.gainAt t (full Z k) e g) - ϱ * (D * T.gainAt t (full Z k) e g)|, wX, ord, by fun_prop, fun g => ?_, ?_, fun g => ?_⟩
  · have := h.rank_nonneg g
    have := (tubeLen_mem (L := Y) (L' := twist (D * δ) Λ) (T.S.point t) (fun z => I z ⊔ R z) g).1
    have := avg_mono (fun g => (tubeLen_mem (L := X * Λ) (L' := L) (T.S.point T.ρ) A' g).1) T.V.p g
    rw [avg_const] at this; positivity
  · have r₀ := h.pos
    have v₀ := i.isSystem.pos; have ϱ₀ := a.1.pos
    have f₁ := (T.above U).mono (f := tubeLen (T.S.point T.ρ) A' (X * Λ) L) (g := fun g => rankAt A g * ((Z.length + (D * v)⁻¹) *
        min (tubeLen (T.S.point T.ρ) R Λ (Y ⊔ twist (D * δ) Λ) g) (D * (D * δ) * v * ϱ) + |rankAt R g * (D * δ) - ϱ * (D * δ)|)) fun g => by
      have := h.rank_nonneg g
      obtain e | e := min_choice (tubeLen (T.S.point T.ρ) R Λ (Y ⊔ twist (D * δ) Λ) g) (D * (D * δ) * v * ϱ)
      · have := (tubeLen_mem (L := Λ) (L' := Y ⊔ twist (D * δ) Λ) (T.S.point T.ρ) R g).1
        grw [e, ← abs_nonneg, ← (by positivity : 0 ≤ (D * v)⁻¹), add_zero, add_zero, mul_left_comm]
        exact le_of_tendsto_of_tendsto' (tendsto_len _ A' (X * Λ) L g) (((h.tendsto (T.generic _) g).mul (tendsto_len _ R Λ _ g)).const_mul _) fun q =>
          (rise.outer (oA (g, q)) (Z.on_kernel · _) (a.3 _)).trans_eq (by rw [wM.span_eq, span_ball]; rfl)
      · grw [e, ← le_abs_self, ← Z.length.cast_nonneg (α := ℝ), len_mono_at le_rfl rise.ge g, sys.len_twist _ wX (by positivity),
          h.rank_sup a.1 oA fun z => On.compl (a.3 z) d]
        exact le_of_eq (by field_simp; ring)
    have f₂ := (mean T.𝒰).mono (f := fun g => |tubeExp (T.S.point t) A' (X * Λ) ((M ⊔ ball k) * Λ) g|) (g := fun g => rankAt A' g * θ) (fun g => by
      rw [exp_swap, abs_neg, exp_of_le (mul_le_mul_of_apart ge (le_refl Λ)), abs_of_nonneg (tubeLen_mem _ _ _).1, mul_comm _ θ, ← sys.len_twist t wX θ₀]
      exact len_mono_at le_rfl (by rw [← twist_mul]; exact mul_le_mul_of_apart (by simpa [twist_twist, -Hom.map_sup] using (twist θ).mono le') le_rfl) g)
      tx.abs.2 (sys.tame_rank.mul (.const _)).2
    have := fun f b => h.above_mul U f b
    simp (disch := fun_prop) only [Weight.map_add, Weight.div_const, Weight.const_mul, this, T.above_avg m _ (sys.tame_len T.ρ (X * Λ) L)] at f₁ ⊢
    have := (T.above U).nonneg fun g => (tubeLen_mem (L := Y) (L' := twist (D * δ) Λ) (T.S.point t) (fun z => I z ⊔ R z) g).1
    nth_grw 1 [(le_add_of_nonneg_right (by positivity) : (Z.length : ℝ) ≤ _ + (D * v)⁻¹)]
    grw [T.above_abs_le U _, a.1.mean_abs_mul _] at f₁
    grw [f₁, T.above_abs_le U _, T.above_abs_le U _, a.1.mean_abs_mul _, u.mean_lap tx, f₂, sys.mean_mul _, ← (div_le_iff₀ ϱ₀).2 lifts]
    exact le_of_eq (by simp; field_simp; ring)
  · have f₁ := le_of_tendsto_of_tendsto' (((tendsto_gain t (full Z k) e g).const_mul (D * δ)).mul (a.1.tendsto (T.generic t) g))
      ((tendsto_len _ A' (X * Λ) L g).add (((h.tendsto (T.generic _) g).mul
        (tendsto_len _ (fun z => I z ⊔ R z) Y (twist (D * δ) Λ) g)).const_mul (Z.length : ℝ))) fun q => by
      have := rise.inner (oA (g, q)) (Z.on_kernel · _) (Z.on_block (g, q)) (On.compl (oI _) d.symm) (a.3 (g, q))
      rw [wM.span_eq, wΛ.span_eq, span_ball] at this
      exact le_trans (mul_le_mul_of_nonneg_right (by grw [gain_anti _ (by positivity) le]) (exc_nonneg _ _)) this
    have f₂ := lap_linear u.level.pos tx.2 (sys.tame_exp t ((M ⊔ ball k) * Λ) N).2 1 1 T.V.p 1 g
    simp only [one_mul, exp_add (X * Λ) ((M ⊔ ball k) * Λ) N _ (wX.trans wM'.symm) (wM'.trans wN.symm)] at f₂
    dsimp only
    grw [sys.avg_rise u.level.outside wL wX, Δ, f₂, ← neg_le_abs (_ - _), ← le_abs_self, u.eq]
    rw [mul_right_comm D, mul_right_comm _ δ, ← le_div_iff₀ δ₀] at f₁
    simp only [add_div, sub_div, funext (exp_of_le rise.le)] at f₁ ⊢; linarith

end RankTwoForms.Leaf.Column.Setting
