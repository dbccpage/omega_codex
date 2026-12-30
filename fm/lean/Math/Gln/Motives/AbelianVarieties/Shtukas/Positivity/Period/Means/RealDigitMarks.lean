import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Means.Limits
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Means.MarkNoise
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.ChangeOfFrame
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Positive.Means
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct Setting
variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m)

theorem abs_round_le (x : ℝ) : |(round x : ℝ)| ≤ |x| + 1 := by
  linarith [abs_sub_abs_le_abs_sub (round x : ℝ) x, abs_sub_comm x (round x), abs_sub_round x]

theorem abs_flat_le (γ l) : |S.flat (S.F.π γ) l| ≤ 1 := abs_le_one_of_orthogonal (S.F.orthogonal γ) _ _

theorem simple_of {α : Type} {Ω : I → Type} (C : ∀ i, ℝ → S.X.Γ → W.Flag (Ω i)) (i : I) (u : ℝ) (r : S.X.G → α)
    (hr : S.X.Simple ⊤ fun θ => r θ.1) (f : m.O → α → W.Flag (Ω i)) (e : ∀ θ, C i u θ = f (m.V.ρ θ.2) (r θ.1))
    (h : ∀ z z', Res.mk ℤ_[2] (S.n i) z = Res.mk ℤ_[2] (S.n i) z' → f z = f z') : S.X.Simple (lev S i) (cutoff S C i u) := by
  classical
  have := simple_galois S (S.n i + (m.V.expo + 1))
    (fun σ => if σ ∈ m.V.frame then some (Res.mk ℤ_[2] (S.n i) (m.V.ρ σ)) else none) (fun σ τ k =>
      if_ctx_congr (stable_iff ((stable_frame m).mono (Nat.le_add_left ..)) σ k) (fun g => congrArg some (Res.mk_eq_mk.2
        (mults_antitone (Nat.le_add_right ..) (m.V.mul_ker_sub ((stable_frame m).sub _ g) k)))) fun _ => rfl) (Set.toFinite _)
  convert (this.pair hr).comp fun z => z.1.elim 0 fun o => f (Function.surjInv Res.mk_surjective o) z.2 with θ
  · exact (inf_top_eq _).symm
  · unfold cutoff
    split_ifs
    exacts [(e θ).trans (congrFun (h _ _ (Function.surjInv_eq Res.mk_surjective _).symm) _), rfl]

theorem simple_round (c : ℝ) : S.X.Simple ⊤ fun θ l => round (c * S.flat (S.F.π θ.1) l) := by
  refine ⟨inferInstance, isOpen_univ, fun _ _ _ _ => trivial, fun _ _ _ _ => rfl,
    (Set.Finite.pi fun _ => Set.finite_Icc (-⌈|c| + 1⌉) ⌈|c| + 1⌉).subset ?_, fun _ a => ?_⟩
  · rintro _ ⟨θ, rfl⟩ l -
    refine abs_le.1 ((Int.cast_le (R := ℝ)).1 (le_trans ?_ (Int.le_ceil _)))
    rw [Int.cast_abs]
    refine (abs_round_le _).trans ?_
    rw [abs_mul]
    nlinarith [abs_flat_le S θ.1 l, abs_nonneg c]
  obtain ⟨L, h⟩ := S.F.lipschitz
  refine measurable_pi_iff.2 (fun l => ?_) (measurableSet_singleton a)
  have : Continuous fun γ => S.flat (S.F.π γ) l := (LipschitzWith.of_dist_le' fun γ γ' => h γ γ' _ _).continuous
  simp only [round_eq]
  exact ((this.measurable.const_mul c).add_const _).floor

theorem error_le {k : ℕ} {M u c C : ℝ} {N Θ p : Fin k → ℝ} (hM : 1 ≤ M) (hu : |u| ≤ 2) (hp : ∀ l, |p l| ≤ 1)
    (h : ∀ l, |Θ l| ≤ C ∧ M * |N l - c * Θ l| ≤ C * |c|) :
    |∑ l, N l * round (M * u * p l) - c * round (M * u * ∑ l, Θ l * p l)| ≤ (k * (4 * C) + 1) * |c| := by
  have r (x : ℝ) : |x - round x| ≤ 1 := (abs_sub_round x).trans (by norm_num)
  have b (l) : |N l * round (M * u * p l) - c * (M * u * (Θ l * p l))| ≤ 4 * C * |c| := by
    have x : |(round (M * u * p l) : ℝ)| ≤ 3 * M := (abs_round_le _).trans (by
      rw [abs_mul, abs_mul, abs_of_pos (one_pos.trans_le hM), mul_assoc]
      nlinarith [mul_le_mul hu (hp l) (abs_nonneg _) two_pos.le])
    rw [show N l * round (M * u * p l) - c * (M * u * (Θ l * p l)) =
      (N l - c * Θ l) * round (M * u * p l) - c * (Θ l * (M * u * p l - round (M * u * p l))) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    linarith [(h l).2, mul_le_mul_of_nonneg_left x (abs_nonneg (N l - c * Θ l)), mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (abs_nonneg _) (r (M * u * p l))).trans (h l).1) (abs_nonneg c)]
  have := (Finset.abs_sum_le_sum_abs _ .univ).trans (Finset.sum_le_sum fun l _ => b l)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
  refine (abs_sub_le _ (c * (M * u * ∑ l, Θ l * p l)) _).trans ?_
  rw [← mul_sub, abs_mul]
  linarith [mul_le_of_le_one_right (abs_nonneg c) (r (M * u * ∑ l, Θ l * p l))]

theorem sum_unit (r : Fin S.k → ℤ) : ∑ l, r l • S.unit l = (0, fun l => (r l : ℤ_[2])) := by
  ext <;> simp [Setting.unit, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]

variable [Chebotarev] [HeightAverageLaws] [StateTheory] [NoisesExist] {B Out : Type} [AddCommGroup B] [Module ℤ_[2] B]
  [Module.Finite ℤ_[2] B] [AddCommGroup Out] [Module ℤ_[2] Out] [Module.Free ℤ_[2] Out] [Module.Finite ℤ_[2] Out]
  (e : S.A ⊗[ℤ_[2]] B ≃ₗ[ℤ_[2]] Out) {y y' : ∀ i, W.Flag (Res ℤ_[2] B (S.n i))}

def real (y : ∀ i, W.Flag (Res ℤ_[2] B (S.n i))) (i : I) (u : ℝ) (θ : S.X.Γ) : W.Flag (Res ℤ_[2] Out (S.n i)) :=
  S.mark e i (S.vec i (max 0 (min u 2)) θ) (y i)

theorem avg_eq : S.avg e y = FrameAverageFlag S (real S e y) := rfl

theorem mark_induction (P : (∀ i, W.Flag (Res ℤ_[2] Out (S.n i))) → Prop)
    (one : ∀ z : I → S.A, P fun i => W.along (S.dir e i (z i)) (y i))
    (add : ∀ a b, P a → P b → P fun i => (a i + b i : GaussianFoundations.Flag _)) (z : I → S.A) : P fun i => S.mark e i (z i) (y i) := by
  unfold Setting.mark
  induction List.finRange S.k with
  | nil => exact one z
  | cons l L ih => exact add _ _ (one fun _ => S.unit l) ih

theorem family (t : I.Tame y) : Family S (real S e y) := by
  refine ⟨fun i u => simple_of S _ i u (fun γ l => round (S.M i * max 0 (min u 2) * S.flat (S.F.π γ) l)) (simple_round S _)
    (fun z r => S.mark e i (z, fun l => (r l : ℤ_[2])) (y i)) (fun _ => rfl) fun z z' h => funext fun r => ?_,
    fun u z => mark_induction S e I.Tame (fun _ => Index.Tame.along (S := fun _ => W.toSystem) t _) (fun _ _ => .tame_add₃) _⟩
  obtain ⟨d, h⟩ := Res.mk_eq_mk.1 h
  have : S.dir e i (z, fun l => (r l : ℤ_[2])) = S.dir e i (z', fun l => (r l : ℤ_[2])) :=
    Res.map_eq_map.2 fun x => mem_mults .. |>.2 ⟨e ((d, 0) ⊗ₜ x), by
      change _ = e (_ ⊗ₜ x) - e (_ ⊗ₜ x)
      rw [← map_sub, ← sub_tmul, ← map_smul, smul_tmul', Prod.smul_mk, h, smul_zero, Prod.mk_sub_mk, sub_self]⟩
  simp only [Setting.mark, this]

theorem light_real {H : I → ℝ} (l : W.Light y H) (u : I → ℝ) (z : I → S.X.Γ) : W.Light (fun i => real S e y i (u i) (z i)) H :=
  mark_induction S e (W.Light · H) (fun _ => l.along _) (fun _ _ => .light_add₂) _

theorem along_dil {Y Y' : Type} [AddCommGroup Y] [Finite Y] [AddCommGroup Y'] [Finite Y'] (j : Y →+ Y') (y : W.Flag Y) (t : ℝ) :
    W.along j ((t : ℝ) • y) = ((t : ℝ) • W.along j y) := by
  unfold Spaces.along
  split_ifs
  · exact (congrArg _ (by rw [System.pushforward_inl_eq_map_inlFlagMap, System.pushforward_inl_eq_map_inlFlagMap, GaussianFoundations.Flag.map_smul])).trans (System.move_dil ..)
  · simp

theorem real_dil {t : ℝ} (p : 0 < t) : real S e (fun i => ((t : ℝ) • y i)) = fun i u θ => ((t : ℝ) • real S e y i u θ : GaussianFoundations.Flag _) := by
  funext i u θ
  simp only [real, Setting.mark, along_dil]
  induction List.finRange S.k with
  | nil => rfl
  | cons l L ih => simp only [List.foldr_cons, ih, flag_smul_add]

theorem unit_vec {u : I → ℝ} {θ : I → S.X.Γ} (h : ∀ᶠ i in I.𝒰, (θ i).2 ∈ m.V.G) :
    ∀ᶠ i in I.𝒰, IsUnit (S.vec i (u i) (θ i)).1 := h.mono fun _ => m.V.isUnit

theorem mor_dir (h : (W.generic I).State y) (h' : (W.generic I).State y') {z z' : I → S.A} (hz : ∀ᶠ i in I.𝒰, IsUnit (z' i).1)
    {c : I → ℤ} {r : I → Fin S.k → ℤ} (mc : (W.generic I).Mor y y' fun i => c i • .id _)
    (mr : ∀ l, (W.generic I).Mor y y' fun i => r i l • .id _)
    (eq : ∀ᶠ i in I.𝒰, z i = c i • z' i + (0, fun l => (r i l : ℤ_[2]))) :
    (W.generic I).Mor y (fun i => S.mark e i (z' i) (y' i)) fun i => S.dir e i (z i) := by
  have st := S.state_mark e h' hz
  refine (((S.mor_mark_vec e h' hz).comp mc h h' st).add
    (.finsetSum .univ fun l _ => (S.mor_mark_unit e h' hz l).comp (mr l) h h' st)).of_eq (eq.mono fun i eq => ?_)
  change _ = S.dirHom e i _
  rw [eq, ← sum_unit]
  simp only [map_add, map_sum, map_zsmul]
  exact AddMonoidHom.ext fun x => by simp [Setting.dirHom]

theorem mor_bounded (h : (W.generic I).State y) {r : I → ℤ} {C : ℝ} (le : ∀ᶠ i in I.𝒰, |(r i : ℝ)| ≤ C) :
    (W.generic I).Mor y y fun i => r i • .id _ := by
  obtain ⟨n, -, k⟩ := (Ultrafilter.eventually_exists_mem_iff (P := fun n i => r i = n) (Set.finite_Icc (-⌈C⌉) ⌈C⌉)).1
    (le.mono fun i le => ⟨r i, abs_le.1 (by exact_mod_cast le.trans (Int.le_ceil C)), rfl⟩)
  refine Fibre.Mor.of_eq (f := fun _ => n • .id _) ?_ (k.mono fun _ k => by rw [k])
  clear k
  induction n with
  | zero => simpa using Fibre.Mor.zero
  | succ n ih => simpa only [add_smul, one_smul] using ih.add h.self
  | pred n ih => simpa only [sub_smul, one_smul] using ih.sub h.self

theorem close (hM : ∀ᶠ i in I.𝒰, S.M i ≤ Real.exp (3 * I.U i)) (h : (W.generic I).State y) : Close S (real S e y) := by
  suffices k : ∀ (u u' : I → ℝ) (γ γ' : I → S.X.G) (σ : I → GalQ), (∀ᶠ i in I.𝒰, σ i ∈ m.V.G) →
      (∀ᶠ i in I.𝒰, |u i - u' i| + dist (γ i) (γ' i) ≤ Real.exp (-3 * I.U i)) → (W.generic I).Mor
      (fun i => real S e y i (u i) (γ i, σ i)) (fun i => real S e y i (u' i) (γ' i, σ i)) fun _ => .id _ from
    fun u u' γ γ' σ g d => (k u u' γ γ' σ g d).same (k u' u γ' γ σ g (by simpa only [abs_sub_comm, dist_comm] using d))
      (S.state_mark e h (unit_vec S g)) (S.state_mark e h (unit_vec S g))
  intro u u' γ γ' σ g d
  obtain ⟨L, lip⟩ := S.F.lipschitz
  refine S.mark_mor e h (unit_vec S g) (S.state_mark e h (unit_vec S g)) ?_ fun l => S.mor_mark_unit e h (unit_vec S g) l
  refine mor_dir S e h h (unit_vec S g) (c := fun _ => 1) (r := fun i l => round (S.M i * max 0 (min (u i) 2) * S.flat (S.F.π (γ i)) l) -
    round (S.M i * max 0 (min (u' i) 2) * S.flat (S.F.π (γ' i)) l)) (by simpa using h.self)
    (fun l => mor_bounded S h (C := 2 * |L| + 2) ?_) (.of_forall fun i => by ext <;> simp [Setting.vec])
  filter_upwards [hM, d] with i hM d
  have one := mul_le_mul hM d (by positivity) (by positivity)
  rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero] at one
  have a : |max 0 (min (u i) 2) - max 0 (min (u' i) 2)| ≤ |u i - u' i| := by grind
  have b : |S.flat (S.F.π (γ i)) l - S.flat (S.F.π (γ' i)) l| ≤ |L| * dist (γ i) (γ' i) := (lip ..).trans (by gcongr; exact le_abs_self _)
  have c : |max 0 (min (u' i) 2)| ≤ 2 := by grind
  have p := abs_flat_le S (γ i) l
  generalize max 0 (min (u i) 2) = v, max 0 (min (u' i) 2) = v', S.flat (S.F.π (γ i)) l = q, S.flat (S.F.π (γ' i)) l = q' at *
  have : |S.M i * v * q - S.M i * v' * q'| ≤ 2 * |L| + 1 := calc
    _ = |S.M i * ((v - v') * q + v' * (q - q'))| := by congr 1; ring
    _ ≤ S.M i * (|u i - u' i| * 1 + 2 * (|L| * dist (γ i) (γ' i))) := by
      rw [abs_mul, Nat.abs_cast]; gcongr; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]; gcongr
    _ ≤ _ := by
      have x : 0 ≤ |L| * (S.M i * |u i - u' i|) := by positivity
      have y : 0 ≤ S.M i * dist (γ i) (γ' i) := by positivity
      linarith [mul_le_mul_of_nonneg_left one (abs_nonneg L)]
  have x := abs_sub_round (S.M i * v * q)
  have y := abs_sub_round (S.M i * v' * q')
  rw [abs_le] at x y this ⊢
  push_cast
  constructor <;> linarith

theorem conj_dir (Φ : S.A →ₗ[ℤ_[2]] S.A) (i : I) (z : S.A) :
    (Res.map (S.n i) (e.conj (Φ.rTensor B))).comp (S.dir e i z) = S.dir e i (Φ z) :=
  Res.hom_ext fun x => by simp [Setting.dir_mk, LinearEquiv.conj_apply]

theorem stretch (hM : ∀ᶠ i in I.𝒰, S.M i ≤ Real.exp (3 * I.U i)) (h : (W.generic I).State y)
    {x' s a b a' b'} {y' : ∀ i, W.Flag (Res ℤ_[2] B (S.n i))} {σ C : ℝ} {c : I → ℤ} {Θ₂ : I → m.O →ₗ[ℤ_[2]] m.O}
      {Θ : I → Matrix (Fin S.k) (Fin S.k) ℝ} {N : I → Matrix (Fin S.k) (Fin S.k) ℤ} {ν : I → ℝ} :
    (∀ i, 0 < ν i) → Tendsto ν I.𝒰 (𝓝 1) → S.Fit x' s a b → S.Fit x' s a' b' → (W.generic I).State y' → 0 ≤ σ →
    (∀ z : I → ℤ, I.SizeLE (fun i => z i) σ → (W.generic I).Mor y y' fun i => z i • .id _) → I.SizeLE (fun i => c i) σ →
    (∀ᶠ i in I.𝒰, ∀ l l', |Θ i l l'| ≤ C ∧ S.M i * |N i l l' - c i * Θ i l l'| ≤ C * |(c i : ℝ)|) →
    (∀ᶠ i in I.𝒰, ∀ g ∈ m.V.G, ((a i).2 * g * (b i).2 ∈ m.V.frame ↔ (a' i).2 * g * (b' i).2 ∈ m.V.frame) ∧
      Θ₂ i (m.V.ρ ((a i).2 * g * (b i).2)) = m.V.ρ ((a' i).2 * g * (b' i).2)) →
    (∀ᶠ i in I.𝒰, ∀ g ∈ S.F.H,
      (Θ i).mulVec (S.flat (S.F.π ((a i).1 * g * (b i).1))) = (ν i)⁻¹ • S.flat (S.F.π ((a' i).1 * g * (b' i).1))) →
    (W.generic I).Mor (S.avg e y x' s a b) (S.avg e y' (ν * x') (ν * s) a' b')
      fun i => Res.map (S.n i) (e.conj ((S.turn (c i • Θ₂ i) (N i)).rTensor B)) := by
  rename' c => n
  intro pν tν f f' h' _ mor sz bd gal re
  refine ((support_frame_of_fit f).mor (family S e h.tame) ⟨f', ?_⟩ ((family S e h'.tame).stretch ν) fun u θ o hu => ?_).congr (.refl _)
    ((family S e h'.tame).same_stretch (close S e hM h') f' pν tν)
  · filter_upwards [gal, f.left, f.right, f'.left, f'.right] with i gal l r l' r'
    have k {a b g} (l : a ∈ m.V.G) (r : b ∈ m.V.G) (w : a * g * b ∈ m.V.frame) : g ∈ m.V.G :=
      (mul_mem_cancel_left l).1 ((mul_mem_cancel_right r).1 ((stable_frame m).sub _ w))
    exact Set.ext fun g => ⟨fun w => (gal g (k l'.2 r'.2 w)).1.2 w, fun w => (gal g (k l.2 r.2 w)).1.1 w⟩
  have g := unit_vec S (u := fun i => max 0 (min (u i) 2)) (((f.left.mul o).mul f.right).mono fun _ => And.right)
  have g' := unit_vec S (u := fun i => max 0 (min (u i / ν i) 2)) (((f'.left.mul o).mul f'.right).mono fun _ => And.right)
  have one (i) : (1 : ℝ) ≤ S.M i := Nat.one_le_cast.2 (S.M_pos i)
  refine S.mark_mor e h g (S.state_mark e h' g') ?_ fun l' => ?_ <;> simp only [conj_dir]
  · refine mor_dir S e h h' g' (mor n sz) (r := fun i l =>
      ∑ l', N i l l' * round (S.M i * max 0 (min (u i) 2) * S.flat (S.F.π (a i * θ i * b i).1) l') -
        n i * round (S.M i * max 0 (min (u i / ν i) 2) * S.flat (S.F.π (a' i * θ i * b' i).1) l))
      (fun l => mor _ ((sz.abs.const_mul (S.k * (4 * C) + 1)).of_le ?_)) ?_
    · have : Real.exp (1 / 2) < 2 * 1 := (Real.lt_log_iff_exp_lt (by norm_num)).1 (by rw [mul_one]; linarith [Real.log_two_gt_d9])
      filter_upwards [bd, re, o, hu, (tν.const_mul 2).eventually_const_le this] with i bd re o hu le
      have k : S.M i * max 0 (min (u i / ν i) 2) * S.flat (S.F.π (a' i * θ i * b' i).1) l =
          S.M i * max 0 (min (u i) 2) * (Θ i).mulVec (S.flat (S.F.π (a i * θ i * b i).1)) l := by
        rw [min_eq_left ((div_le_iff₀ (pν i)).2 (hu.2.trans le)), min_eq_left (by linarith), max_eq_right hu.1,
          max_eq_right (div_nonneg hu.1 (pν i).le)]
        simp only [Prod.fst_mul, re _ o.1, Pi.smul_apply, smul_eq_mul]
        ring
      rw [k]
      push_cast
      exact error_le (one i) (by clear * -; grind) (abs_flat_le S _) (bd l)
    · filter_upwards [gal, o] with i gal o
      ext <;> simp [Setting.turn, Setting.vec, (gal _ o.2).2, Matrix.mulVec, dotProduct]
  · refine mor_dir S e h h' g' (c := fun _ => 0) (by simpa using Fibre.Mor.zero) (r := fun i l => N i l l')
      (fun l => mor _ ((sz.abs.const_mul (2 * C)).of_le (bd.mono fun i bd => ?_)))
      (.of_forall fun i => by ext <;> simp [Setting.turn, Setting.unit])
    have := abs_sub_abs_le_abs_sub (N i l l' : ℝ) (n i * Θ i l l')
    rw [abs_mul] at this
    linarith [(bd l l').2, mul_le_mul_of_nonneg_left (bd l l').1 (abs_nonneg (n i : ℝ)),
      le_mul_of_one_le_left (abs_nonneg (N i l l' - n i * Θ i l l')) (one i)]

theorem averages (hM : ∀ᶠ i in I.𝒰, S.M i ≤ Real.exp (3 * I.U i)) (h : (W.generic I).State y) : S.Averages e y := by
  have c := family S e h.tame
  have sm : I.Sample fun i => Res ℤ_[2] Out (S.n i) := Shtuka.sample_res S.modulus
  have st {x' s a b} (f : S.Fit x' s a b) : (W.generic I).State (S.avg e y x' s a b) := by
    obtain ⟨b, p, w⟩ := h.whole
    have t := Fibre.state_whole (φ := W.generic I) sm p.le
    have k (f : ∀ i, Res ℤ_[2] B (S.n i) →+ Res ℤ_[2] Out (S.n i)) :=
      (Fibre.whole_mor le_rfl f).comp w h (Fibre.state_whole h.sample p.le) t
    exact (support_frame_of_fit f).state (C := real S e y) c p fun u θ g => ⟨S.state_mark e h (unit_vec S g),
      S.mark_mor e h (unit_vec S g) t (k fun i => S.dir e i _) fun _ => k fun i => S.dir e i _⟩
  refine ⟨st, fun f => (support_frame_of_fit f).rk (C := real S e y) c (st f) fun u θ g => ⟨S.state_mark e h (unit_vec S g), S.rk_mark e h (unit_vec S g)⟩,
    fun f => (support_frame_of_fit f).light (C := real S e y) c, c.regular three_pos (close S e hM h), fun n i u z => ?_, c.lipschitz,
    fun f p => .of_eq (.of_forall fun i => by rw [avg_eq, real_dil S e p]; exact frameAverageFlag_smul p (f.pos i)),
    fun l f k => (support_frame_of_fit f).into (C := real S e y) c h.tame k fun u θ g => S.mor_mark_unit e h (unit_vec S g) l, ?_, ?_,
    stretch S e hM h⟩
  · have := mark_induction S e (y := y) (fun Y => W.height (Y i) = 0) (fun _ => le_bot_iff.1 ((W.height_along ..).trans (n i).le))
      (fun _ _ a b => by simpa [a, b] using W.height_add_le₂ _ _ |>.trans (add_le_add a.le b.le)) fun i => S.vec i (max 0 (min u 2)) z
    unfold Setting.marks
    split_ifs
    exacts [by rw [W.height_dil, this, mul_zero], W.height_zero]
  · intro x' s a b Δ Y _ T f fit t l le k
    have := t.finite
    refine (support_frame_of_fit fit).out (C := real S e y) c t.tame l le (k.mono fun ω k o w => ?_)
    refine S.mark_mor e h (unit_vec S (w.mono fun _ w => (stable_frame m).sub _ w.2)) (state_in t _) ((k o).2.of_eq ?_) (k o).1
    filter_upwards [w, (support_frame_of_fit fit).large.pos] with i w p
    have : Real.exp (1 / 2) ≤ 2 := (Real.le_log_iff_exp_le two_pos).1 (by linarith [Real.log_two_gt_d9])
    rw [min_eq_left (((div_le_iff₀ p).2 (Galois.mem_window.1 w.1).2.2.2).trans this), max_eq_right (by positivity)]
  intro x' s a b a' b' y' σ C n Θ₂ Θ N f f' h' p mor sz bd gal re
  simpa only [one_mul] using stretch S e hM h (ν := 1) (fun _ => one_pos) tendsto_const_nhds f f' h' p mor sz bd gal (by simpa using re)

end ShtukaTheory.Positive.Means
