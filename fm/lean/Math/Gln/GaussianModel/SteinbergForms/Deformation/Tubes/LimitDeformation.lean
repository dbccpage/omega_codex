import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.LimitProperties
import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.Vertices

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree.Half SteinbergRankThree.Half.Coef Filter Topology Setting
open GaussianFoundations (Lin Tensor)
open RankTwoForms (ValuedField)
open Maass (Scale)
open SteinbergRankThree (AdicField)
open Fintype (card)
open Matrix.GeneralLinearGroup (scalar)
open scoped NNReal

variable [Datum] {R : ℕ}

section

variable (a b h : GL (Fin n) ℚ_[ℓ]) (c : ℚ_[ℓ]ˣ)

theorem val_scalar_mul : (scalar _ c * h).1 = c.1 • h.1 := (Matrix.smul_eq_diagonal_mul ..).symm

theorem scalar_mul_smul (z : Hs m) : (scalar _ c * h) • z = h • z := by
  have e (i) : (scalar _ c * h).1 i = c.1 • h.1 i := congrFun (val_scalar_mul h c) i
  ext i; simp only [Hs.vec_smul, Hs.factor, e, map_smul, inv_mul_eq_div]; simp only [Algebra.smul_def]
  exact mul_div_mul_left _ _ ((map_ne_zero (algebraMap ℚ_[ℓ] Cl)).2 c.ne_zero)

theorem norm_det_scalar : ‖(scalar _ c * h).1.det‖ = ‖c.1‖ ^ n * ‖h.1.det‖ := by rw [val_scalar_mul]; simp

def IsNormal : Prop := b ∈ Set.range (scalar _ · * h) ∧ ‖b.1.det‖ ∈ Set.Ico 1 ((ℓ : ℝ) ^ n) ∧ (1 ∈ Set.range (scalar _ · * h) → b = 1)

@[irreducible] def normal : GL (Fin n) ℚ_[ℓ] := Classical.epsilon (IsNormal · h)

theorem isNormal : IsNormal (normal h) h := by
  have l : (1 : ℝ) < ℓ ^ n := one_lt_pow₀ one_lt_ell n_ne_zero
  rw [normal]; refine Classical.epsilon_spec (p := (IsNormal · h)) ?_
  by_cases o : 1 ∈ Set.range (scalar _ · * h)
  · exact ⟨1, o, by simpa, fun _ => rfl⟩
  obtain ⟨k, a, b⟩ := exists_mem_Ico_zpow (norm_pos_iff.2 h.det_ne_zero) l
  have p := zpow_pos (one_pos.trans l) k
  refine ⟨_, ⟨.mk0 (ℓ ^ k) (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)), rfl⟩, ?_, o.elim⟩
  rw [norm_det_scalar, Units.val_mk0, Padic.norm_p_zpow, zpow_neg, inv_pow, ← zpow_natCast (_ ^ k) n, zpow_comm, zpow_natCast]
  exact ⟨(one_le_inv_mul₀ p).2 a, by rwa [inv_mul_lt_iff₀ p, ← zpow_add_one₀ (one_pos.trans l).ne']⟩

@[simp] theorem normal_one : normal 1 = 1 := (isNormal 1).2.2 ⟨1, by simp⟩

@[simp] theorem normal_scalar : normal (scalar _ c * h) = normal h := by
  have : Set.range (scalar _ · * (scalar _ c * h)) = .range (scalar _ · * h) := by
    refine Eq.trans (congrArg _ (funext fun d => ?_)) ((mul_right_surjective c).range_comp _)
    rw [Function.comp_apply, map_mul, mul_assoc]
  simp only [normal, IsNormal, this]

variable {a}

theorem norm_det_le (b : IsBounded R a) : ‖a.1.det‖ ≤ ((ℓ : ℝ) ^ R) ^ n ∧ ‖a.1.det‖⁻¹ ≤ ((ℓ : ℝ) ^ R) ^ n := by
  have {M : Mat ℚ_[ℓ]} (h : ∀ j k, ‖M j k‖ ≤ ℓ ^ R) : ‖M.det‖ ≤ ((ℓ : ℝ) ^ R) ^ n := by
    rw [Matrix.det_apply]; refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun s _ => ?_
    grw [norm_units_zsmul, norm_prod, h]; simp
  exact ⟨this fun j k => (b j k).1, by simpa using this fun j k => (b j k).2⟩

theorem exists_normal_mul (b : IsBounded R a) : ∃ c, normal (h * a) = normal h * (scalar _ c * a) ∧ IsBounded (R + R) (scalar _ c * a) := by
  obtain ⟨⟨d, e : _ * _ = _⟩, p, -⟩ := isNormal h
  obtain ⟨⟨c, f : _ * _ = _⟩, q, -⟩ := isNormal (normal h * a)
  have l : (0 : ℝ) < ℓ := ell_pos
  have z := norm_pos_iff.2 a.det_ne_zero
  have y := norm_pos_iff.2 c.ne_zero
  have k {x : ℚ_[ℓ]} (h : ‖x‖ ^ n < ((ℓ : ℝ) ^ R) ^ n * ℓ ^ n) : ‖x‖ ≤ ℓ ^ R := by
    rw [← mul_pow, ← pow_succ] at h
    exact (Padic.norm_le_pow_iff_norm_lt_pow_add_one x R).2 (lt_of_pow_lt_pow_left₀ n (by positivity) h)
  rw [← f, norm_det_scalar, Units.val_mul, Matrix.det_mul, norm_mul] at q
  have u : ‖c.1‖ ≤ ℓ ^ R := k (by grw [← (norm_det_le b).2, lt_inv_mul_iff₀' z]; exact lt_of_le_of_lt (by grw [← p.1, one_mul]) q.2)
  have v : ‖c⁻¹.1‖ ≤ ℓ ^ R := k (by
    grw [← (norm_det_le b).1, Units.val_inv_eq_inv_val, norm_inv, inv_pow, inv_lt_iff_one_lt_mul₀' (by positivity), mul_comm ‖_‖]
    exact q.1.trans_lt (by gcongr; exact p.2))
  refine ⟨c, ?_, fun j k => ⟨?_, ?_⟩⟩
  · rw [← normal_scalar _ d, ← mul_assoc, e, ← f, ← mul_assoc, Matrix.GeneralLinearGroup.scalar_commute, mul_assoc]
  · grw [val_scalar_mul, Matrix.smul_apply, norm_smul, u, (b j k).1, pow_add]
  · grw [mul_inv_rev, ← map_inv, ← Matrix.GeneralLinearGroup.scalar_commute, val_scalar_mul, Matrix.smul_apply, norm_smul, v, (b j k).2, pow_add]

theorem exists_normal_move (s : Matrix.SpecialLinearGroup (Fin n) ℚ_[ℓ]) (h) : ∃ c, normal (s.toGL * h) = s.toGL * normal h * (scalar _ c * 1) ∧ ‖c.1‖₊ = 1 := by
  obtain ⟨⟨d, e : _ * _ = _⟩, p, -⟩ := isNormal h
  obtain ⟨⟨c, f : _ * _ = _⟩, q, -⟩ := isNormal (s.toGL * normal h)
  have y := norm_pos_iff.2 c.ne_zero
  have k {x : ℚ_[ℓ]} (h : ‖x‖ ^ n < (ℓ : ℝ) ^ n) : ‖x‖ ≤ 1 := (Padic.norm_le_pow_iff_norm_lt_pow_add_one x 0).2 (by simpa using lt_of_pow_lt_pow_left₀ n (by positivity) h)
  rw [← f, norm_det_scalar, Units.val_mul, Matrix.det_mul, show s.toGL.1.det = 1 from s.2, one_mul] at q
  refine ⟨c, ?_, NNReal.eq ((k (lt_of_le_of_lt (by grw [← p.1, mul_one]) q.2)).antisymm ((inv_le_one₀ y).1 (norm_inv c.1 ▸ k ?_)))⟩
  · rw [← normal_scalar _ d, ← mul_assoc, Matrix.GeneralLinearGroup.scalar_commute, mul_assoc, e, ← f, mul_one, Matrix.GeneralLinearGroup.scalar_commute]
  · rw [norm_inv, inv_pow, inv_lt_iff_one_lt_mul₀' (by positivity)]; exact q.1.trans_lt (by gcongr; exact p.2)

end

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] [Nonempty ι] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S : Setting ι}
  {g : G} {h : LocalGL₂} {z : Hs₂} {𝕜₀ 𝕜₁ : Coef} {θ : ℝ} {x x' : Series ι α} {p p' : Fibre σ (Option α)} {r : Width}

def _root_.SteinbergForms.Deform.weights (block : ι → Option (Fin 2)) (r : Width) (i : ι) : ℝ := (r ((block i).getD 0))⁻¹

namespace Scene

variable (Z : Scene α S)

variable (K) in
@[irreducible] def fibre (x : Series ι α) (g : G) (h : LocalGL₂) (z : Hs₂) : Fibre σ (Option α) :=
  Classical.epsilon fun p => IsEmpty p.Rel ∧ (z ∈ region Hs₂ S.R → Z.IsLimit K x g (fun j => normal (h j)) z p)

variable {Z} in
theorem IsLimit.of_near (L : Z.IsLimit K x g h z p) {g'} (L' : Z.IsLimit K x' g' h z p') (N : ∀ θ ≥ 0, p'.Near K p θ 0) : Z.IsLimit K x g h z p' :=
  { L' with near θ ε q := (L.near θ ε q).mono fun _ h => h.mono fun _ h => (((N _ (abs_nonneg θ)).depth (le_abs_self θ)).trans h).mono (by simp) }

variable (big : n ≤ S.R) (A : S.Above x 𝕜₀)

include big A

variable (K) in
theorem isLimit (g h z) : IsEmpty (Z.fibre K x g h z).Rel ∧ (z ∈ region Hs₂ S.R → Z.IsLimit K x g (fun j => normal (h j)) z (Z.fibre K x g h z)) := by
  rw [fibre]; apply Classical.epsilon_spec (p := fun p : Fibre σ (Option α) => IsEmpty p.Rel ∧ (z ∈ region Hs₂ S.R → Z.IsLimit K x g (fun j => normal (h j)) z p))
  by_cases m : z ∈ region Hs₂ S.R
  · exact (Z.exists_isLimit K A g (fun j => ⟨le_trans (isNormal (h j)).2.1.2.le (pow_le_pow_right₀ one_lt_ell.le big),
      (inv_le_one_of_one_le₀ (isNormal (h j)).2.1.1).trans (one_le_pow₀ one_lt_ell.le)⟩) m).imp fun _ L => ⟨L.free, fun _ => L⟩
  · exact ⟨blank .., inferInstanceAs (IsEmpty Empty), m.elim⟩

theorem fibre_of_takes (A' : S.Above x' 𝕜₁) {u} (T : x.Takes S.q S.Lifts x' u) (g) : Z.fibre K x (g * u) = Z.fibre K x' g := by
  have N {h z} {p p' : Fibre σ (Option α)} (L : Z.IsLimit K x (g * u) h z p) (L' : Z.IsLimit K x' g h z p') (θ) (t : 0 ≤ θ) : p.Near K p' θ 0 := .of_forall fun _ q =>
    let ⟨ε, q, l⟩ := exists_pos_mul_lt q (4 * θ * Z.Λ)
    (L.near_of_moves L' A A' t q.le (T ε q)).mono (by linarith)
  funext h z; rw [fibre, fibre]; congr! 4 with p m
  have a := (Z.isLimit K big A (g * u) h z).2 m
  have b := (Z.isLimit K big A' g h z).2 m
  exact ⟨fun L => b.of_near L (N L b), fun L => a.of_near L fun θ t => (N a L θ t).symm⟩

theorem fibre_frame {j a} (pos : r.Pos) (w : Z.w = weights S.block r) (b : IsBounded R a) (m : z ∈ region Hs₂ S.R) (l : R ≤ S.R) (u : z j ∈ region _ R)
    (v : a • z j ∈ region _ R) (t : 0 ≤ θ) :
    (Z.fibre K x g (h * Pi.mulSingle j a) z).Near K (Z.fibre K x g h ((Pi.mulSingle j a : LocalGL₂) • z)) θ (96 * card ι * R * Z.H * Z.Λ * r j) := by
  obtain ⟨c, e, b⟩ := exists_normal_mul (h j) b
  have L := (Z.isLimit K big A g h ((Pi.mulSingle j a : LocalGL₂) • z)).2 <| mem_region_pi.2 fun i => by
    by_cases e : i = j; exacts [by simpa [e] using region_mono l v, by simpa [e] using mem_region_pi.1 m i]
  have L' := (Z.isLimit K big A g (h * Pi.mulSingle j a) z).2 m
  refine (IsLimit.near_frame (Z := Z) (g := g) (h := fun j => normal (h j)) (z := z) (a := Pi.mulSingle j (scalar _ c * a)) (C := Pi.single j (R + R + R)) ?_ ?_ A t fun i => ?_).symm.mono ?_
  · convert L using 1; funext i; by_cases e : i = j <;> simp [e, scalar_mul_smul]
  · convert L' using 1; funext i; by_cases f : i = j <;> simp [e, f]
  · obtain rfl | e := eq_or_ne i j
    · simp only [Pi.single_eq_same, Pi.mulSingle_eq_same]
      exact .inr ⟨ℓ ^ (R + R), b, by grw [mem_region_iff_height.1 u, ← pow_add], by grw [scalar_mul_smul, mem_region_iff_height.1 v, ← pow_add]⟩
    · exact .inl ⟨1, by simp [e]⟩
  have := Z.Λ_pos; have := Z.one_le; have := pos j
  grw [Finset.sum_le_card_nsmul _ _ (6 * R * Z.H * r j) fun i _ => ?_]
  · simp; linarith
  rw [w, weights]; obtain _ | k := S.block i
  · simp; positivity
  · by_cases e : k = j <;> simp [e]; exacts [by linarith, by positivity]

end Scene

variable (S α) in
theorem exists_bounds (big : n ≤ S.R) (le : R ≤ S.R) (H Λ : ℝ) : ∃ c : ℕ, ∀ (x : Series ι α) (𝕜₀), S.Above x 𝕜₀ → 0 < Λ → ∃ B : Bounds, B.C = c ∧
    ∀ {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] (Z : Scene α S) (r : Width), r.Pos → Z.w = weights S.block r → Z.H = H → Z.Λ = Λ →
      ∃ X : Deformation (Option α) K R B r, X.fibre = Z.fibre K x := by
  obtain ⟨C, slow⟩ := Scene.exists_slow α S
  obtain ⟨δ, pos, an⟩ := Scene.exists_analytic α S
  obtain ⟨c, c₁, c₀⟩ := ((eventually_gt_atTop C).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (8 * Λ) (96 * card ι * R * H * Λ)))).exists
  obtain ⟨c₂, c₃⟩ := max_le_iff.1 c₀
  refine ⟨c, fun x 𝕜₀ A q => ⟨⟨c, fun ε => {u | ∀ᶠ γ in comap Γ.toG (𝓝 u), ∀ᶠ 𝕜 in atTop, S.Moves x x 𝕜 γ (ε / (4 * Λ))}, δ, c₁.pos, fun {ε} e => ?_, pos⟩, rfl, ?_⟩⟩
  · obtain ⟨V, v, M⟩ := A.small (ε / (4 * Λ)) (by positivity)
    exact (eventually_mem_nhds_iff.2 v).mono fun u v => ⟨V, v, fun γ m => eventually_atTop.2 ⟨_, M γ m⟩⟩
  rintro σ K _ _ _ Z r p w rfl rfl
  have L (g h) {z} (m : z ∈ region Hs₂ R) := (Z.isLimit K big A g h z).2 (region_mono le m)
  refine ⟨{
    fibre := Z.fibre K x
    free g h z := (Z.isLimit K big A g h z).1
    size_le g h z m := (L g h m).size.trans (by dsimp; linarith)
    scalar c g h := funext fun z => by simp only [Scene.fibre, Pi.mul_apply, normal_scalar]
    invariant γ g h z m θ t := ?_
    frame j a g h b z m m' θ t := (Z.fibre_frame big A p w b (region_mono le m) le (mem_region_pi.1 m j) (by simpa using mem_region_pi.1 m' j) t).mono
      (mul_le_mul_of_nonneg_right c₃ (p j).le)
    vertex j a g h b z m v θ t := ?_
    slow g h z m z' m' θ t η e d := ?_
    continuous g h u ε e n z m θ t := ?_
    analytic g h z m θ t ε e := an (fun z => (Z.isLimit K big A g h z).2) A t e z (region_mono le m) _ fun _ m => ⟨region_mono le m.1, m.2⟩ }, rfl⟩
  · choose d e b using fun j => exists_normal_move (Γ.toSL γ j) (h j)
    have := (L g h m).move (γ := γ)
    refine (Scene.IsLimit.near_frame (Z := Z) (g := Γ.toG γ * g) (h := unitMat γ.1 * fun j => normal (h j)) (z := z) (a := fun j => scalar _ (d j) * 1) (C := 0) ?_ ?_ A t fun i => ?_).symm.mono ?_
    · convert this using 1; exact funext fun j => (scalar_mul_smul ..).trans (one_smul ..)
    · convert L (Γ.toG γ * g) (unitMat γ.1 * h) m using 1; exact funext fun j => by simp only [Pi.mul_apply, ← Γ.toGL_toSL, e]
    · exact .inl ⟨_, b i, val_scalar_mul ..⟩
    · rw [Finset.sum_eq_zero fun i _ => by cases S.block i <;> simp]; simp
  · have := norm_det_le b
    simp only [pow_zero, one_pow, inv_le_one₀ (norm_pos_iff.2 a.det_ne_zero)] at this
    simpa using Z.fibre_frame (K := K) (g := g) (h := h) big A p w b (region_mono le m) zero_le v
      ((Lam.smul_mem_region_zero v).2 ⟨1, NNReal.eq (by simpa using this.1.antisymm this.2), fun j k => (b j k).1⟩) t
  · have {θ'} (l : θ ≤ θ') (t : 0 < θ') (k : ∀ j, θ' / (η * r j) ≤ (⌊θ / (η * r j)⌋₊ + 1 : ℕ)) := (slow (fun j => ⌊θ / (η * r j)⌋₊ + 1) (L g h m) (L g h m') A t.le (div_pos e t)
      (fun v => NNReal.coe_le_coe.1 <| (d v.1 v.2.castSucc).trans (by
        dsimp only
        rw [NNReal.coe_pow, NNReal.coe_inv, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by simp)]
        refine Real.rpow_le_rpow_of_exponent_le one_lt_ell.le ?_
        have := Nat.floor_le (div_nonneg ‹θ ≥ 0› (mul_pos e (p v.1)).le)
        have : (C + 1 : ℝ) ≤ c := mod_cast c₁
        push_cast; linarith)) fun i j (b : _ = _) => by
          have := p j
          grw [← k, w, weights, b, Option.getD_some]; exact le_of_eq (by field_simp)).symm.depth l
    refine .of_forall fun ε l => ?_
    obtain ⟨θ', a, b, k⟩ := (((Continuous.tendsto (f := fun θ => c * η * θ) (by fun_prop) θ).eventually_le_const l).and
      (eventually_all.2 fun j => ((continuous_id.div_const (η * r j)).tendsto θ).eventually_le_const (Nat.lt_succ_floor _))).exists_gt
    have z := t.le.trans_lt a
    exact (this a.le z k).mono (by grw [← b, ← c₂]; exact le_of_eq (by field_simp; ring))
  · have : (comap Γ.toG (𝓝 u)).NeBot := comap_neBot fun _ => Γ.denseRange_toG.mem_nhds
    exact ((L _ h m).near_of_moves (L g h m) A A t (by positivity) (Eventually.frequently n)).mono (le_of_eq (by field_simp))

end SteinbergForms.Deform.Tube
