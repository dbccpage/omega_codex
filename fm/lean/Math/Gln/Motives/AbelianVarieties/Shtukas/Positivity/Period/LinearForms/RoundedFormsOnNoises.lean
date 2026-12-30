import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Boxes
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Forms
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Fibre
open scoped ENNReal

variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m)

theorem bounds : (12 : ℝ) ≤ S.a ∧ 1 ≤ S.K ∧ 12 * S.K ≤ S.a ∧ (0 : ℝ) ≤ S.F.d * S.a ∧ (0 : ℝ) ≤ S.k ∧
    (S.top : ℝ) = 2 * S.a + 100 + S.F.d * S.a + 3 * S.k :=
  ⟨mod_cast S.twelve_le, S.cover.one_le, S.large, by positivity, by positivity, by simp [Setting.top, Setting.k]; ring⟩

def lin (z : m.O) (N : Fin S.k → ℤ) : S.A →ₗ[ℤ_[2]] ℤ_[2] :=
  formAt m.tr z ∘ₗ .fst _ _ _ - ∑ l, N l • (LinearMap.proj l ∘ₗ LinearMap.snd ℤ_[2] m.O (Fin S.k → ℤ_[2]))

theorem lin_apply (z N) (y : S.A) : lin S z N y = m.tr (y.1 * z) - ∑ l, N l * y.2 l := by simp [lin]

theorem tr_smul (c : ℤ) (y z : m.O) : m.tr (y * c • z) = c * m.tr (y * z) := by
  rw [mul_smul_comm, map_zsmul, zsmul_eq_mul]

theorem form_eq (i z w) : S.form i z w = lin S ((2 * (S.M i : ℤ) ^ 2) • z) fun l => round (S.M i * S.x i * w l) :=
  LinearMap.ext fun y => by rw [lin_apply, tr_smul]; simp [Setting.form]

theorem lin_smul (c : ℤ) (z N) : lin S (c • z) (fun l => c * N l) = c • lin S z N := LinearMap.ext fun y => by
  rw [lin_apply, tr_smul]; simp [lin_apply, mul_sub, Finset.mul_sum, mul_assoc]

theorem lin_add (z z' N N') : lin S (z + z') (fun l => N l + N' l) = lin S z N + lin S z' N' := LinearMap.ext fun y => by
  simp [lin_apply, mul_add, add_mul, Finset.sum_add_distrib]; ring

theorem lin_unit (z N l) : lin S z N (S.unit l) = (-N l : ℤ) := by simp [lin_apply, Setting.unit, Pi.single_apply]

theorem size_round (f : I → ℝ) : I.SizeLE (fun i => round (f i) - f i) 0 :=
  (Index.SizeLE.const (1 / 2)).of_le (.of_forall fun i => abs_sub_comm (f i) _ ▸ abs_sub_round _)

theorem size_rounded {f : I → ℝ} {b : ℝ} (h : I.SizeLE f b) (hb : 0 ≤ b) : I.SizeLE (fun i => round (f i)) b :=
  (((size_round f).mono hb).add h).cast (by simp) le_rfl

theorem sizeLE_M_mul_x : I.SizeLE (fun i => S.M i * S.x i) (3 + S.a) := S.size_M.sizeLE.mul S.size_x.sizeLE

theorem size_product {f g : I → ℝ} {b : ℝ} (hf : I.SizeLE f b) (hg : I.SizeLE g b) (hb : 0 ≤ b) :
    I.SizeLE (fun i => round (f i) * round (g i) - f i * g i) b :=
  (((size_rounded hg hb).negligible_mul (size_round f)).add (hf.mul_negligible (size_round g))).cast (fun _ => by ring) le_rfl

theorem form_value {z z' : I → m.O} {w v : I → Fin S.k → ℝ} {u : I → ℤ} {b : ℝ} (hb : 0 ≤ b)
    (hw : ∀ l, I.SizeLE (w · l) b) (hv : ∀ l, I.SizeLE (v · l) 3) (hu : ∀ᶠ i in I.𝒰, m.tr (z' i * z i) = u i) :
    ∃ c : I → ℤ, (∀ᶠ i in I.𝒰, S.form i (z i) (w i) (z' i, fun l => (round (v i l) : ℤ)) = c i) ∧
      I.SizeLE (fun i => c i - S.M i * (2 * S.M i * u i - S.x i * ∑ l, w i l * v i l)) (3 + S.a + b) := by
  have := bounds S
  refine ⟨fun i => 2 * (S.M i : ℤ) ^ 2 * u i - ∑ l, round (S.M i * S.x i * w i l) * round (v i l),
    hu.mono fun i h => by rw [form_eq, lin_apply, tr_smul]; simp [h], ?_⟩
  refine (Index.SizeLE.sum (s := Finset.univ) fun l _ =>
    size_product ((sizeLE_M_mul_x S).mul (hw l)) ((hv l).mono (by linarith)) (by linarith)).neg.cast (fun i => ?_) le_rfl
  push_cast
  simp only [Finset.sum_sub_distrib, mul_assoc (S.M i * S.x i : ℝ), ← Finset.mul_sum]
  ring

variable [StateTheory] [HeightAverageLaws] [ElementFunctorNoiseTheory] {φ : W.Fibre I} {τ b σ : ℝ}

def ev (y : φ.E fun i => Res ℤ_[2] S.A (S.n i)) (z : I → m.O) (N : I → Fin S.k → ℤ) :=
  φ.hom (fun i => Res.map (S.n i) (lin S (z i) (N i))) y

def Digits (τ : ℝ) (y : φ.E fun i => Res ℤ_[2] S.A (S.n i)) : Prop := ∀ l, φ.hom (S.flags.yr l) y ∈ φ.N (S.β (τ + 3))

def Kills (τ b : ℝ) (y : φ.E fun i => Res ℤ_[2] S.A (S.n i)) (z : I → m.O) (w : I → Fin S.k → ℝ) : Prop :=
  φ.hom (fun i => Res.map (S.n i) (S.form i (z i) (w i))) y ∈ φ.N (S.β (τ + 3 + S.a + b))

variable {S} {y : φ.E fun i => Res ℤ_[2] S.A (S.n i)} {z z' : I → m.O} {N N' : I → Fin S.k → ℤ} {w : I → Fin S.k → ℝ}

theorem kills_iff : Kills S τ b y z w ↔ ev S y (fun i => (2 * (S.M i : ℤ) ^ 2) • z i)
    (fun i l => round (S.M i * S.x i * w i l)) ∈ φ.N (S.β (τ + 3 + S.a + b)) := by simp only [Kills, ev, form_eq]

theorem ev_add (z z' N N') : ev S y (fun i => z i + z' i) (fun i l => N i l + N' i l) = ev S y z N + ev S y z' N' := by
  simp only [ev, lin_add, Res.map_add, hom_add]

theorem ev_smul (c : I → ℤ) (z N) : ev S y (fun i => c i • z i) (fun i l => c i * N i l) = times φ c (ev S y z N) := by
  simp only [ev, lin_smul, Res.map_zsmul, times, hom_hom]
  exact hom_ext (by simp) _

theorem ev_congr (h : ∀ᶠ i in I.𝒰, z i = z' i) (N) : ev S y z N = ev S y z' N := by
  rw [ev, ev, hom_congr (h.mono fun i h => by rw [h])]

theorem ev_sum {κ : Type*} (s : Finset κ) (z : κ → I → m.O) (N : κ → I → Fin S.k → ℤ) :
    ev S y (fun i => ∑ j ∈ s, z j i) (fun i l => ∑ j ∈ s, N j i l) = ∑ j ∈ s, ev S y (z j) (N j) := by
  induction s using Finset.cons_induction with
  | empty => simpa using ev_add (y := y) (fun _ => 0) (fun _ => 0) (fun _ _ => 0) fun _ _ => 0
  | cons j s _ ih => simp only [Finset.sum_cons]; rw [ev_add, ih]

theorem ev_eq (z N) : ev S y z N = φ.hom (fun i => Res.map (S.n i) (formAt m.tr (z i))) (φ.hom S.flags.y₂ y) -
    ∑ l, times φ (N · l) (φ.hom (S.flags.yr l) y) := by
  simp only [ev, lin, Res.map_sub, Res.map_sum, hom_sub, hom_sum, times, hom_hom, Res.map_comp, Res.map_zsmul]
  congr 1
  exact Finset.sum_congr rfl fun l _ => hom_ext (by simp [Flags.yr, Res.map_comp]) _

theorem ev_zero (N) : ev S y (fun _ => 0) N = -∑ l, times φ (N · l) (φ.hom (S.flags.yr l) y) := by
  have : formAt m.tr (0 : m.O) = 0 := LinearMap.ext (by simp)
  simp [ev_eq, this, Res.map_zero]

theorem ev_of_zero (h : φ.hom S.flags.y₂ y = 0) (z z' N) : ev S y z N = ev S y z' N := by simp [ev_eq, h]

theorem Digits.sum (h : Digits S τ y) (hN : ∀ l, I.SizeLE (fun i => N i l) b) (h0 : 0 ≤ τ) (le : τ + 3 + b ≤ σ)
    (hi : σ ≤ 100 * S.top) : ∑ l, times φ (N · l) (φ.hom (S.flags.yr l) y) ∈ φ.N (S.β σ) :=
  sum_mem fun l _ => S.times_β φ (hN l) (by linarith) le (by linarith) _ (h l)

theorem Digits.kills (h : Digits S τ y) {c : I → ℤ} {e : ℝ} (hc : I.IntSize c e) (hw : ∀ l, I.SizeLE (w · l) b)
    (hz : φ.hom (fun i => Res.map (S.n i) (formAt m.tr (z i))) (φ.hom S.flags.y₂ y) ∈ φ.N (S.β (τ + S.a + b)))
    (hN : ∀ l, I.SizeLE (fun i => N i l - c i * (S.M i * S.x i * w i l)) (e + S.a + b))
    (k : ev S y (fun i => c i • (2 * (S.M i : ℤ) ^ 2) • z i) N ∈ φ.N (S.β (τ + 3 + S.a + b + e)))
    (h0 : 0 ≤ τ) (hb : 0 ≤ b) (he : 0 ≤ e) (hi : τ + b + e ≤ 50 * S.top) : Kills S τ b y z w := by
  have := bounds S
  rw [kills_iff]
  refine S.cancel_β φ (τ' := τ + 6 + S.a + b) hc (by linarith) (by linarith) (by linarith) (by linarith) _ ?_ ?_
  · rw [ev_eq]
    refine sub_mem ?_ (h.sum (fun l => size_rounded ((sizeLE_M_mul_x S).mul (hw l)) (by linarith)) h0 (by linarith) (by linarith))
    convert S.times_β φ (τ' := τ + 6 + S.a + b) (b := 6) (c := fun i => 2 * (S.M i : ℤ) ^ 2)
      (((S.size_M.sizeLE.pow 2).const_mul 2).cast (by simp) (by norm_num)) (by linarith) (by linarith) (by linarith) _ hz
      using 1
    rw [times, hom_hom (fun i => (2 * (S.M i : ℤ) ^ 2) • AddMonoidHom.id _)]
    refine hom_ext (fun i x => ?_) _
    have : formAt m.tr ((2 * (S.M i : ℤ) ^ 2) • z i) = (2 * (S.M i : ℤ) ^ 2) • formAt m.tr (z i) :=
      LinearMap.ext fun _ => by rw [formAt_apply, tr_smul]; simp
    rw [this, Res.map_zsmul]; rfl
  · have d := h.sum (N := fun i l => c i * round (S.M i * S.x i * w i l) - N i l) (σ := τ + 3 + S.a + b + e)
      (fun l => ((((hc.sizeLE.of_le (m := fun i => c i) (.of_forall fun _ => le_rfl)).mul_negligible
        (size_round fun i => S.M i * S.x i * w i l)).mono (by linarith)).sub (hN l)).cast (fun i => by push_cast; ring) le_rfl)
      h0 (by linarith) (by linarith)
    have := add_mem k (neg_mem d)
    rw [← ev_zero, ← ev_add] at this
    simpa only [← ev_smul, add_zero, add_sub_cancel] using this

theorem Kills.sum {κ : Type*} (s : Finset κ) {z : κ → I → m.O} {w : κ → I → Fin S.k → ℝ} {c : κ → I → ℤ} {b : κ → ℝ}
    (h : ∀ j ∈ s, Kills S τ (b j) y (z j) (w j)) (hc : ∀ j ∈ s, I.SizeLE (fun i => c j i) (σ - b j)) (h0 : 0 ≤ τ)
    (hb : ∀ j, 0 ≤ b j) (hi : τ + σ ≤ 50 * S.top) :
    ev S y (fun i => ∑ j ∈ s, c j i • (2 * (S.M i : ℤ) ^ 2) • z j i)
      (fun i l => ∑ j ∈ s, c j i * round (S.M i * S.x i * w j i l)) ∈ φ.N (S.β (τ + 3 + S.a + σ)) := by
  have := bounds S
  rw [ev_sum]
  refine sum_mem fun j hj => ?_
  rw [ev_smul]
  exact S.times_β φ (hc j hj) (by linarith [hb j]) (by linarith) (by linarith) _ (kills_iff.1 (h j hj))

def Ann (S : Setting W I m) (τ : ℝ) (y : φ.E fun i => Res ℤ_[2] S.A (S.n i)) (v : I → Fin S.k → ℝ) : Prop :=
  (∀ l, I.SizeLE (v · l) 0) ∧ Kills S τ 0 y (fun _ => 0) v

theorem size_of_tendsto {f : I → ℝ} {c : ℝ} (h : Tendsto f I.𝒰 (𝓝 c)) : I.SizeLE f 0 :=
  (Index.SizeLE.const (|c| + 1)).of_le (h.abs.eventually_le_const (lt_add_one _))

section
variable (h : Digits S τ y) (y0 : φ.hom S.flags.y₂ y = 0) (h0 : 0 ≤ τ) (hi : τ ≤ 10 * S.top)
include h y0 h0 hi

theorem Digits.combine {κ : Type*} [Fintype κ] {v : κ → I → Fin S.k → ℝ} {c : κ → I → ℝ} (hv : ∀ j, Ann S τ y (v j))
    (hc : ∀ j, I.SizeLE (c j) 0) (e : ∀ᶠ i in I.𝒰, ∀ l, ∑ j, c j i * v j i l = w i l) : Ann S τ y w := by
  have := bounds S
  have hw (l) : I.SizeLE (w · l) 0 :=
    (Index.SizeLE.sum (s := Finset.univ) fun j _ => (hc j).mul_negligible ((hv j).1 l)).congr (e.mono fun _ e => e l)
  have k := Kills.sum (σ := 3) Finset.univ (c := fun j i => round (S.M i * c j i)) (fun j _ => (hv j).2)
    (fun j _ => (size_rounded (S.size_M.sizeLE.mul_negligible (hc j)) (by norm_num)).mono (by norm_num)) h0
    (fun _ => le_rfl) (by linarith)
  refine ⟨hw, h.kills (c := fun i => S.M i) (e := 3) (S.size_M.cast (by simp) rfl) hw (by simp [y0]) (fun l => ?_)
    (by rw [add_zero, ev_of_zero y0]; exact k) h0 le_rfl (by norm_num) (by linarith)⟩
  refine (Index.SizeLE.sum (s := Finset.univ) fun j _ => size_product (b := 3 + S.a + 0)
    ((S.size_M.sizeLE.mul_negligible (hc j)).mono (by linarith)) ((sizeLE_M_mul_x S).mul ((hv j).1 l)) (by linarith)).congr ?_
  filter_upwards [e] with i e
  push_cast
  rw [← e l, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Digits.small (span : ∀ u : Fin S.k → ℝ, u ≠ 0 → ∃ v v₀, Ann S τ y v ∧ Tendsto v I.𝒰 (𝓝 v₀) ∧ v₀ ⬝ᵥ u ≠ 0) (l) :
    φ.hom (S.flags.yr l) y ∈ φ.N (S.β τ) := by
  have := bounds S
  let L := {v₀ | ∃ v, Ann S τ y v ∧ Tendsto v I.𝒰 (𝓝 v₀)}
  have top : Submodule.span ℝ L = ⊤ := by
    by_contra ne
    obtain ⟨f, f0, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ne)
    have e (v : Fin S.k → ℝ) : f v = v ⬝ᵥ fun l => f fun j => if l = j then 1 else 0 := LinearMap.pi_apply_eq_sum_univ f v
    obtain ⟨v, v₀, a, t, ne⟩ := span (fun l => f fun j => if l = j then 1 else 0) fun z =>
      f0 (LinearMap.ext fun v => by rw [e, z]; simp)
    exact ne ((e v₀).symm.trans (le (Submodule.subset_span ⟨v, a, t⟩)))
  have all (v₀ : Fin S.k → ℝ) : v₀ ∈ L := by
    obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 (top ▸ Submodule.mem_top : v₀ ∈ Submodule.span ℝ L)
    choose v a t using fun j => (g j).2
    exact ⟨fun i => ∑ j, c j • v j i, h.combine y0 h0 hi a (fun j => .const (c j)) (by simp),
      tendsto_finsetSum _ fun j _ => (t j).const_smul _⟩
  choose v a t using fun j => all ((1 : Matrix (Fin S.k) (Fin S.k) ℝ) j)
  let V (i : I) : Matrix (Fin S.k) (Fin S.k) ℝ := .of fun j => v j i
  have tV : Tendsto V I.𝒰 (𝓝 1) := tendsto_pi_nhds.2 t
  have tI : Tendsto (fun i => (V i)⁻¹) I.𝒰 (𝓝 1⁻¹) :=
    (continuousAt_matrix_inv 1 (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (by simp))).tendsto.comp tV
  have k := (h.combine (w := fun _ => (1 : Matrix (Fin S.k) (Fin S.k) ℝ) l) y0 h0 hi a
    (fun j => size_of_tendsto (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 tI l) j)) (by
      filter_upwards [((continuous_id.matrix_det.tendsto 1).comp tV).eventually_ne (b₂ := 0) (by simp)] with i hi l'
      exact congrFun₂ (Matrix.nonsing_inv_mul (V i) (isUnit_iff_ne_zero.2 hi)) l l')).2
  rw [kills_iff, ev_of_zero y0 _ (fun _ => 0), ev_zero, neg_mem_iff, Finset.sum_eq_single l
    (fun l' _ ne => by simp [ne.symm, times]) (by simp)] at k
  refine S.cancel_β φ (b := 3 + S.a) ((S.size_M.mul S.size_x).cast (fun i => ?_) rfl) h0 (by linarith) (by linarith)
    (by linarith) _ (h l) (by rw [add_zero, add_assoc] at k; exact k)
  rw [Matrix.one_apply_eq, mul_one, ← Nat.cast_mul, round_natCast, Int.cast_natCast, Nat.abs_cast]

end
end ShtukaTheory.Positive.Forms
