import Gln.GaussianModel.SteinbergRankThree.Adic.SupportDisjointness
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Sites

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Length
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {α : Type} [Finite α] (Y : α → K.Sub Unit) (c d : α → Bop K) {X : K.Mod Unit} {S : Set Site}
  {θ : Bop K} {u : α → Bop K} {t : ℝ}

def passes : K.Mod Unit := inter fun a => (c a).val.submodulePreimage (sub (Y a) ⊔ ball 0)

def opLen : ℝ := len (ball 0) (passes Y c)

theorem le_passes : X ≤ passes Y c ↔ ∀ a, (c a).val.act X ≤ sub (Y a) ⊔ ball 0 := by simp [passes, act_le_iff]

theorem within_passes : ball 0 ≲ passes Y c := within_inter_iff.2 fun a =>
  (c a).lattice_within.imp fun t h => act_le_iff.1 (le_sup_of_le_right (by rwa [act_twist]))

theorem core_passes : core (passes Y c) = inter fun a => (c a).val.preimage (Y a) := by simp [passes]

theorem passes_mul (θ : Bop K) : (passes Y fun a => c a * θ) = θ.val.submodulePreimage (passes Y c) :=
  eq_of_forall_le_iff fun X => by simp only [← act_le_iff, le_passes, map_mul, act_mul]

theorem passes_add (h : X ≤ passes Y c) (k : X ≤ passes Y d) : X ≤ passes Y fun a => c a + d a := by
  simp only [le_passes, map_add] at *
  exact fun a => (act_add_le ..).trans (sup_le (h a) (k a))

theorem opLen_mul (θ : Bop K) : (opLen Y fun a => c a * θ) = len θ.lattice (passes Y c) := by
  rw [opLen, passes_mul, Bop.lattice, len_act_eq _ _ _ (θ.lattice_within.trans (within_passes Y c))]

theorem exists_preact (A : K.Sub Unit) : ∃ f : K.Map Unit Unit, f.submodulePreimage (ball 0) = sub A ⊔ ball 0 := by
  obtain ⟨e, m, f, i⟩ := exists_proj_act (ball 0) A
  refine ⟨1 - e, le_antisymm ?_ (sup_le ?_ (act_le_iff.1 ((act_sub_le ..).trans (by simp [i]))))⟩
  · have := act_add_le e (1 - e) ((1 - e).submodulePreimage (ball 0))
    rw [add_sub_cancel, act_one] at this
    refine this.trans (sup_le_sup (span_le_iff.1 fun x h => ?_) (act_le_iff.2 le_rfl))
    rw [span_act] at h
    obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 h
    exact m y
  · refine le_trans ?_ (preact_mono _ (show sub ⊥ ≤ _ by simp))
    rw [preact_sub, sub_le_sub_iff_le]
    exact fun x h => Lin.Map.mem_preimage.2 (by simp [f x h])

theorem tendsto_passes : Tendsto (fun t => len (ball (-t)) (passes Y c) / t) atTop (𝓝 (1 - rk (core (passes Y c)))) := by
  choose e h using fun a => exists_preact (Y a)
  obtain ⟨f, k⟩ : ∃ f : K.Map Unit (α × Unit), f.submodulePreimage (ball 0) = passes Y c := by
    refine ⟨(Lin.Map.pi fun a => e a * (c a).val).comp (.ofMat (.pull Prod.snd)), ?_⟩
    ext x
    rw [mem_preact, ← pi_ball, Lin.Sub.mem_pi]
    simp [passes, ← h, mem_preact]
  have w : f.act (ball 0) ≲ ball 0 := (within_passes Y c).imp fun t h => by rwa [← act_twist, act_le_iff, k]
  convert tendsto_len_div_atTop _ w using 3 with t
  · rw [← k, ← len_act_eq _ _ _ (by rw [act_ball]; within), act_ball, len_twist_right t _ _ w |>.symm, twist_ball, add_zero]
  · have := f.rk_ker_add_range
    simp [← k] at this ⊢
    linarith

variable [Datum]

theorem ball_le_passes (h : ∀ a, ‖c a‖ ≤ (ℓ : ℝ) ^ t) : ball t ≤ passes Y c := (le_passes ..).2 fun a =>
  le_sup_of_le_right (by simpa using (Bop.norm_le_iff (t := -t).1 (by simpa using h a)).act_le t)

theorem passes_le_mul (o : ∀ a, On Sᶜ (Y a)) (s : ∀ a, (u a).On S) (n : ∀ a, ‖u a‖ ≤ 1) : passes Y c ≤ passes Y fun a => u a * c a :=
  (le_passes ..).2 fun a => by
    have := o a
    rw [map_mul, act_mul]
    exact (act_mono _ ((le_passes ..).1 le_rfl a)).trans ((s a).act_le (by sites) (n a))

theorem opLen_mul_le (n : ‖θ‖ ≤ 1) : (opLen Y fun a => c a * θ) ≤ opLen Y c :=
  (opLen_mul ..).trans_le (len_mono_left (Bop.norm_le_one_iff.1 n) _ (within_passes Y c))

theorem opLen_conj_le (o : ∀ a, On Sᶜ (Y a)) (s : θ.On S) (n : ‖θ‖ ≤ 1) : (opLen Y fun a => θ * c a * θ) ≤ opLen Y c :=
  (opLen_mul_le Y _ n).trans (len_mono_right _ (passes_le_mul Y c o (fun _ => s) fun _ => n) (within_passes Y c))

theorem opLen_mul_proj (o : ∀ a, On Sᶜ (Y a)) (k : ∀ a, (c a).On Sᶜ) (s : θ.On S) (n : ‖θ‖ ≤ 1) (p : θ * θ = θ) :
    (opLen Y fun a => c a * θ) = θ.rank * opLen Y c := by
  have l : Lies Sᶜ (passes Y c) := (Lies Sᶜ).inter fun a => Lies.lies_submodulePreimage (by have := o a; sites) (k a)
  have := len_act_pow (e := θ.val) (lies_ball _ 0) l (within_passes Y c) (by rwa [compl_compl]) (Bop.norm_le_one_iff.1 n) (by rw [← map_mul, p])
  rw [pow_unit, pow_unit] at this
  exact (opLen_mul ..).trans this

end SteinbergRankThree.Coordinates.Many.Length
