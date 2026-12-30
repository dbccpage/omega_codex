import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Tensor
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.RiemannRoch
set_option linter.unusedSectionVars false
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub Filter
open scoped UpperHalfPlane
variable {K : Lin} [Scalars K] {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {τ : ℍ} {d : ι → ℤ} {c : ι → ℂ} {d' : κ → ℤ} {c' : κ → ℂ}
  {φ : ℂ → ι → K.M} {n : ℤ} {a b : ℂ} {g : ℂ → ℂ} {y : α → ℂ} {A : ℂ → Matrix κ ι ℂ} {U U' : ℂ → K.Sub ι} {W : ℂ → K.Sub κ}

theorem mem_allSections : φ ∈ allSections K τ d c ↔ ∀ i (l : K.M →ₗ[ℂ] ℂ), (fun y => l (φ y i)) ∈ Sec τ (d i) (c i) :=
  mem_tensor (E := fun i => Sec τ (d i) (c i))

theorem isSpace_allSections : IsSpace (allSections K τ d c) := isSpace_tensor (E := fun i => Sec τ (d i) (c i))

namespace allSections

theorem automorphic (h : φ ∈ allSections K τ d c) (i) : Automorphic τ (d i) (c i) (φ · i) := fun p y =>
  Module.eval_apply_injective ℂ (LinearMap.ext fun l => by simpa using (mem_allSections.1 h i l).2 p y)

theorem mul_mem (k : g ∈ Sec τ n b) (h : φ ∈ allSections K τ d c) : (fun y => g y • φ y) ∈ allSections K τ (d · + n) (c · + b) :=
  mem_allSections.2 fun i l => by simpa [mul_comm] using Sec.mul (mem_allSections.1 h i l) k

theorem mulMat_mem (k : ∀ k i, (A · k i) ∈ Sec τ (d' k - d i) (c' k - c i)) (h : φ ∈ allSections K τ d c) :
    (fun y => matAct (A y) (φ y)) ∈ allSections K τ d' c' := mem_allSections.2 fun j l => by
  convert Submodule.sum_mem _ (t := .univ) fun i _ => Sec.cast (Sec.mul (k j i) (mem_allSections.1 h i l)) (sub_add_cancel ..) (sub_add_cancel ..)
  simp

theorem shift_mem (h : φ ∈ allSections K τ d c) (a : ℂ) : (fun y => φ (y + a)) ∈ allSections K τ d fun i => c i + d i * a :=
  mem_allSections.2 fun i l => Sec.shift (mem_allSections.1 h i l) a

theorem scale_mem (h : φ ∈ allSections K τ d c) (k : ℤ) : (fun y => φ (k * y)) ∈ allSections K τ (k ^ 2 * d ·) (k * c ·) :=
  mem_allSections.2 fun i l => Sec.scale (mem_allSections.1 h i l) k

theorem exists_div (h : φ ∈ allSections K τ d c) (ap : Apart τ y) (z : ∀ j, φ (y j) = 0) :
    ∃ ψ ∈ allSections K τ (d · - Fintype.card α) (c · + ∑ j, y j), φ = fun t => (∏ j, Isogeny.sigma τ (t - y j)) • ψ t := by
  let P (t) := ∏ j, Isogeny.sigma τ (t - y j)
  let E (i) := Sec τ (d i - Fintype.card α) (c i + ∑ j, y j)
  have m : φ ∈ tensor K fun i => (E i).map (.mulLeft ℂ P) := mem_tensor.2 fun i l =>
    let ⟨g, m, e⟩ := Sec.exists_factors (mem_allSections.1 h i l) ap (by simp [z]); ⟨g, m, (funext e).symm⟩
  have l : (tensor K fun i => (E i).map (.mulLeft ℂ P)) ≤ (tensor K E).map (mulFun P) := Submodule.span_le.2 <| by
    rintro _ ⟨g, v, m, rfl⟩
    choose u m e using m
    exact ⟨_, Submodule.subset_span ⟨u, v, m, rfl⟩, by ext; simp [← e, mul_smul]⟩
  exact (l m).imp fun _ k => ⟨k.1, k.2.symm⟩

theorem eq_zero (h : φ ∈ allSections K τ d c) (ap : Apart τ y) (l : ∀ i, d i < Fintype.card α) (z : ∀ j, φ (y j) = 0) : φ = 0 :=
  funext₂ fun t i => (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun f =>
    congrFun (Sec.eq_zero_of_lt_card (mem_allSections.1 h i f) ap (l i) (by simp [z])) t

theorem mem_of_generic {X : K.Sub ι} (h : φ ∈ allSections K τ d c) (z : ∃ᶠ y in generic ℂ, φ y ∈ X) (y : ℂ) : φ y ∈ X := by
  classical
  by_contra n
  obtain ⟨l, n, e⟩ := Submodule.exists_le_ker_of_notMem (p := Submodule.ofClass (R := ℂ) X) n
  have k : Differentiable ℂ fun y => ∑ i, l (Pi.single i (φ y i)) := .fun_sum fun i _ =>
    (mem_allSections.1 h i (l ∘ₗ LinearMap.single ℂ (fun _ => K.M) i)).1
  simp only [← map_sum, Finset.univ_sum_single] at k
  exact z ((generic_ne_zero_of k y n).mono fun _ n m => n (e m))

theorem eq_zero_of_generic (h : φ ∈ allSections K τ d c) (z : ∃ᶠ y in generic ℂ, φ y = 0) : φ = 0 := funext (mem_of_generic (X := ⊥) h z)

theorem eq_zero_of_mul (h : φ ∈ allSections K τ d c) (k : Differentiable ℂ g) (n : g ≠ 0) (z : (fun y => g y • φ y) = 0) : φ = 0 :=
  eq_zero_of_generic h ((generic_ne_zero k n).mono fun y => (smul_eq_zero.1 (congrFun z y)).resolve_left).frequently

theorem eq_bot (l : ∀ i, d i < 0) : allSections K τ d c = ⊥ :=
  le_bot_iff.1 fun _ h => eq_zero h (y := Empty.elim) (fun a => a.elim) (by simpa) (by simp)

theorem exists_eval (ap : Apart τ y) (l : ∀ i, Fintype.card α < d i) (w : α → ι → K.M) : ∃ φ ∈ allSections K τ d c, ∀ j, φ (y j) = w j := by
  classical
  choose g m e using fun i (a : α) => Sec.exists_eval ap (l i) (c i) fun b => if a = b then 1 else 0
  exact ⟨_, sum_mem_tensor (E := fun i => Sec τ (d i) (c i)) m fun i a => w a i, by simp [e]⟩

theorem values_eq_top (ap : Apart τ y) (l : ∀ i, Fintype.card α < d i) : values (allSections K τ d c) y = ⊤ :=
  top_le_iff.1 fun w _ => isSpace_allSections.mem_values.2 ((exists_eval ap l w.curry).imp fun _ k => ⟨k.1, by simp [k.2]⟩)

variable [Ranked K]

theorem dim_eq : dim (allSections K τ d c) = ∑ i, (Module.finrank ℂ (Sec τ (d i) (c i)) : ℝ) := dim_tensor (E := fun i => Sec τ (d i) (c i))

theorem dim_of_pos (l : ∀ i, 0 < d i) : dim (allSections K τ d c) = ∑ i, (d i : ℝ) :=
  dim_eq.trans (Fintype.sum_congr _ _ fun i => mod_cast finrank_sec (l i))

theorem le_dim : ∑ i, (d i : ℝ) ≤ dim (allSections K τ d c) := by
  rw [dim_eq]; gcongr; norm_cast; rw [finrank_sec_eq]; split_ifs <;> omega

end allSections

variable [Ranked K] [Complete K]

theorem lineSections_spec : lineSections τ d c U ∈ {B | IsSpace B ∧ B ≤ allSections K τ d c ∧ ∀ᶠ y in generic ℂ, B ≤ through y (U y)} := by
  rw [lineSections]
  set F := {B | IsSpace B ∧ B ≤ allSections K τ d c ∧ ∀ᶠ y in generic ℂ, B ≤ through y (U y)}
  have s : SupClosed F := fun _ a _ b => ⟨a.1.sup b.1, sup_le a.2.1 b.2.1, (a.2.2.and b.2.2).mono fun _ => sup_le_iff.2⟩
  have bd : BddAbove (dim '' F) := ⟨_, Set.forall_mem_image.2 fun _ a => a.1.dim_mono isSpace_allSections a.2.1⟩
  obtain ⟨u, -, t, m⟩ := exists_seq_tendsto_sSup (.image _ (show F.Nonempty from ⟨⊥, IsSpace.bot, by simp⟩)) bd
  choose B m e using m
  have p (n) : partialSups B n ∈ F := s.finsetSup'_mem Finset.nonempty_Iic fun i _ => m i
  obtain ⟨L, a, b, c, k, -⟩ := isSpace_allSections.exists_sup (p · |>.1) (partialSups B).mono (p · |>.2.1)
  have l : L ∈ F := ⟨a, c, (eventually_countable_forall.2 (p · |>.2.2)).mono fun y => k _ (isSpace_allSections.inf_through_one ..)⟩
  refine IsGreatest.csSup_mem ⟨l, fun R r => sup_eq_left.1 (a.eq_of_dim_le (s l r).1 le_sup_left ?_).symm⟩
  exact (le_csSup bd ⟨_, s l r, rfl⟩).trans (le_of_tendsto' t fun n => e n ▸ (m n).1.dim_mono a ((le_partialSups B n).trans (b n)))

theorem isSpace_lineSections : IsSpace (lineSections τ d c U) := lineSections_spec.1

namespace lineSections

theorem le_all : lineSections τ d c U ≤ allSections K τ d c := lineSections_spec.2.1

theorem le_iff {B : FunctionSpace K ℂ ι} (h : IsSpace B) :
    B ≤ lineSections τ d c U ↔ B ≤ allSections K τ d c ∧ ∀ᶠ y in generic ℂ, B ≤ through y (U y) :=
  ⟨fun l => ⟨l.trans le_all, lineSections_spec.2.2.mono fun _ => l.trans⟩, fun k => le_sSup ⟨h, k⟩⟩

variable (τ d c U) in
theorem le_through : ∀ᶠ y in generic ℂ, lineSections τ d c U ≤ through y (U y) := lineSections_spec.2.2

theorem map_mem {T : (ℂ → ι → K.M) →ₗ[ℂ] ℂ → κ → K.M} (t : IsLocal T) (a : ∀ φ ∈ allSections K τ d c, T φ ∈ allSections K τ d' c')
    (e : ∀ᶠ y in generic ℂ, ∀ φ ∈ lineSections τ d c U, T φ y ∈ W y) (h : φ ∈ lineSections τ d c U) : T φ ∈ lineSections τ d' c' W :=
  (le_iff (isSpace_lineSections.map t)).2
    ⟨Submodule.map_le_iff_le_comap.2 (le_all.trans a), e.mono fun _ h => Submodule.map_le_iff_le_comap.2 h⟩ ⟨φ, h, rfl⟩

theorem mul_mem (k : g ∈ Sec τ n b) (h : φ ∈ lineSections τ d c U) : (fun y => g y • φ y) ∈ lineSections τ (d · + n) (c · + b) U :=
  map_mem (.mulFun g) (fun _ => allSections.mul_mem k) ((le_through τ d c U).mono fun y l _ m => SMulMemClass.smul_mem (s := U y) _ (l m)) h

variable (τ d c U) in
theorem le_through_all : ∀ᶠ y in generic ℂ, ∀ n b, lineSections τ (d · + n) (c · + b) U ≤ through y (U y) := by
  filter_upwards [eventually_countable_forall.2 fun n => le_through τ (d · + n + 2) c U] with y h n b φ m
  obtain ⟨g, k, z⟩ := Sec.exists_avoid τ le_rfl (-b) (Set.countable_singleton y)
  exact (smul_mem_iff _ (z y rfl)).1 (@h n (fun y => g y • φ y) (by simpa using mul_mem k m))

theorem mono (l : ∀ᶠ y in generic ℂ, U y ≤ U' y) : lineSections τ d c U ≤ lineSections τ d c U' :=
  (le_iff isSpace_lineSections).2 ⟨le_all, ((le_through τ d c U).and l).mono fun y h => h.1.trans (through_mono y h.2)⟩

theorem congr (l : ∀ᶠ y in generic ℂ, U y = U' y) : lineSections τ d c U = lineSections τ d c U' :=
  le_antisymm (mono (l.mono fun _ => Eq.le)) (mono (l.mono fun _ => Eq.ge))

theorem top : lineSections τ d c (fun _ => ⊤) = allSections K τ d c := le_all.antisymm ((le_iff isSpace_allSections).2 (by simp))

theorem bot : lineSections τ d c (fun _ => (⊥ : K.Sub ι)) = ⊥ :=
  le_bot_iff.1 fun _ m => allSections.eq_zero_of_generic (le_all m) ((le_through τ d c _).mono fun _ l => l m).frequently

theorem inf : lineSections τ d c (fun y => U y ⊓ U' y) = lineSections τ d c U ⊓ lineSections τ d c U' :=
  le_antisymm (le_inf (mono (by simp)) (mono (by simp))) <| (le_iff (isSpace_lineSections.inf isSpace_lineSections)).2
    ⟨inf_le_left.trans le_all, ((le_through τ d c U).and (le_through τ d c U')).mono fun _ h => inf_le_inf h.1 h.2⟩

theorem mem_const {X : K.Sub ι} : φ ∈ lineSections τ d c (fun _ => X) ↔ φ ∈ allSections K τ d c ∧ ∀ y, φ y ∈ X := by
  refine ⟨fun m => ⟨le_all m, allSections.mem_of_generic (le_all m) ((le_through τ d c _).mono fun _ l => l m).frequently⟩, fun m => ?_⟩
  exact (le_iff (isSpace_allSections.inf_everywhere X)).2 ⟨inf_le_left, .of_forall fun y => inf_le_right.trans (iInf_le _ y)⟩ (by simpa)

theorem dim_const (X : K.Sub ι) : dim (lineSections τ (fun _ => n) (fun _ => b) fun _ => X) = Module.finrank ℂ (Sec τ n b) * rk X := by
  obtain ⟨q, g, m, k, e⟩ := exists_nodes (Sec τ n b)
  have v : values (lineSections τ (fun _ => n) (fun _ => b) fun _ => X) q = pi fun _ => X := by
    refine le_antisymm (isSpace_lineSections.values_le_pi.2 fun _ _ m => (mem_const.1 m).2 _) fun w h => ?_
    refine isSpace_lineSections.mem_values.2 ⟨_, mem_const.2 ⟨sum_mem_tensor (E := fun _ => Sec τ n b) (fun _ => m) fun i j => w (j, i),
      fun y => ?_⟩, by simp [k]⟩
    convert sum_mem (t := .univ) fun j _ => SMulMemClass.smul_mem (g j y) (Lin.Sub.mem_pi.1 h j); simp
  rw [isSpace_lineSections.dim_eq_rk (y := q) fun φ h z => funext₂ fun y i => ?_]
  · simp [v]
  · rw [eq_sum_of_tensor (E := fun _ => Sec τ n b) (le_all h) (e · · y)]; simp [z]

theorem mulMat_mem (k : ∀ k i, (A · k i) ∈ Sec τ (d' k - d i) (c' k - c i)) (l : ∀ᶠ y in generic ℂ, U y ≤ comapC (A y) (W y))
    (h : φ ∈ lineSections τ d c U) : (fun y => matAct (A y) (φ y)) ∈ lineSections τ d' c' W :=
  map_mem (.mulMat A) (fun _ => allSections.mulMat_mem k) (((le_through τ d c U).and l).mono fun _ l _ m => (mem_comapC _).1 (l.2 (l.1 m))) h

theorem mem_of_mulMat (l : ∀ᶠ y in generic ℂ, comapC (A y) (W y) ≤ U y) (h : φ ∈ allSections K τ d c)
    (m : (fun y => matAct (A y) (φ y)) ∈ lineSections τ d' c' W) : φ ∈ lineSections τ d c U :=
  (le_iff (isSpace_allSections.inf_comap (.mulMat A) isSpace_lineSections)).2
    ⟨inf_le_left, ((le_through τ d' c' W).and l).mono fun _ l _ m => l.2 ((mem_comapC _).2 (l.1 m.2))⟩ ⟨h, m⟩

theorem mem_of_mul {d' c'} (k : Differentiable ℂ g) (n : g ≠ 0) (h : φ ∈ allSections K τ d c)
    (m : (fun y => g y • φ y) ∈ lineSections τ d' c' U) : φ ∈ lineSections τ d c U :=
  (le_iff (isSpace_allSections.inf_comap (.mulFun g) isSpace_lineSections)).2
    ⟨inf_le_left, ((le_through τ d' c' U).and (generic_ne_zero k n)).mono fun y l _ m => (smul_mem_iff (U y) l.2).1 (l.1 m.2)⟩ ⟨h, m⟩

theorem shift_mem (h : φ ∈ lineSections τ d c U) (a : ℂ) :
    (fun y => φ (y + a)) ∈ lineSections τ d (fun i => c i + d i * a) fun y => U (y + a) :=
  map_mem (.pullFun (· + a)) (fun _ m => allSections.shift_mem m a)
    (((tendsto_generic (by fun_prop) (add_right_surjective a)).eventually (le_through τ d c U)).mono fun _ => id) h

theorem scale_mem (h : φ ∈ lineSections τ d c U) {k : ℤ} (z : k ≠ 0) :
    (fun y => φ (k * y)) ∈ lineSections τ (k ^ 2 * d ·) (k * c ·) fun y => U (k * y) :=
  map_mem (.pullFun (k * · : ℂ → ℂ)) (fun _ m => allSections.scale_mem m k)
    (((tendsto_generic (by fun_prop) (mul_left_surjective₀ (Int.cast_ne_zero.2 z))).eventually (le_through τ d c U)).mono fun _ => id) h

theorem prod_sigma_ne_zero (τ : ℍ) (y : α → ℂ) : (fun t => ∏ j, Isogeny.sigma τ (t - y j)) ≠ 0 := by
  obtain ⟨t, h⟩ := exists_notMem_of_countable (Set.countable_iUnion fun j => (countable_periods τ).preimage (sub_left_injective (b := y j)))
  exact Function.ne_iff.2 ⟨t, by simpa [Finset.prod_eq_zero_iff, sigma_eq_zero] using h⟩

theorem exists_div (h : φ ∈ lineSections τ d c U) (ap : Apart τ y) (z : ∀ j, φ (y j) = 0) :
    ∃ ψ ∈ lineSections τ (d · - Fintype.card α) (c · + ∑ j, y j) U, φ = fun t => (∏ j, Isogeny.sigma τ (t - y j)) • ψ t :=
  (allSections.exists_div (le_all h) ap z).imp fun _ k =>
    ⟨mem_of_mul (prod_sigma_mem τ .univ y).1 (prod_sigma_ne_zero τ y) k.1 (k.2 ▸ h), k.2⟩

variable (τ d c U)

theorem dim_poles (ap : Apart τ y) : dim (lineSections τ d c U) =
    dim (lineSections τ (d · - Fintype.card α) (c · + ∑ j, y j) U) + rk (values (lineSections τ d c U) y) := by
  have s := prod_sigma_mem τ .univ y
  rw [← isSpace_lineSections.dim_jointly y ⊥, excess_bot₂, add_left_inj, ← isSpace_lineSections.dim_map_eq (.mulFun _) fun _ m =>
    allSections.eq_zero_of_mul (le_all m) s.1 (prod_sigma_ne_zero τ y)]
  refine congrArg dim (le_antisymm (fun φ m => ?_) (Submodule.map_le_iff_le_comap.2 fun φ m => ⟨by simpa using mul_mem s m, ?_⟩))
  · exact (exists_div m.1 ap fun j => funext fun i => congrFun (Lin.Sub.mem_bot.1 m.2) (j, i)).imp fun _ k => ⟨k.1, k.2.symm⟩
  · exact Lin.Sub.mem_bot.2 (funext fun p => smul_eq_zero_of_left (Finset.prod_eq_zero (f := fun j => Isogeny.sigma τ (y p.1 - y j))
      (Finset.mem_univ p.1) (by simp)) _)

theorem dim_pole (a : ℂ) : dim (lineSections τ d c U) = dim (lineSections τ (d · - 1) (c · + a) U) + rk (value (lineSections τ d c U) a) := by
  rw [dim_poles τ d c U (y := fun _ : Unit => a) (Subsingleton.pairwise), isSpace_lineSections.value_eq_map (fun _ : Unit => a) (),
    rk_map_eq (by simp +contextual [funext_iff])]
  simp

theorem dim_le_twist (p : 0 < n) (b : ℂ) : dim (lineSections τ d c U) ≤ dim (lineSections τ (d · + n) (c · + b) U) := by
  obtain ⟨g, k, z⟩ := (Sec τ n b).exists_mem_ne_zero_of_ne_bot fun e => p.ne (by rw [← finrank_sec (τ := τ) (c := b) p, e]; simp)
  rw [← isSpace_lineSections.dim_map_eq (.mulFun g) fun _ m => allSections.eq_zero_of_mul (le_all m) k.1 z]
  exact (isSpace_lineSections.map (.mulFun g)).dim_mono isSpace_lineSections (Submodule.map_le_iff_le_comap.2 fun _ => mul_mem k)

theorem dim_twist_le {r : ℝ} (l : ∀ᶠ y in generic ℂ, rk (U y) ≤ r) (p : 2 ≤ n) (b : ℂ) :
    dim (lineSections τ (d · + n) (c · + b) U) ≤ dim (lineSections τ d c U) + n * r := by
  have s : ∀ᶠ a in generic ℂ, ∀ n b, dim (lineSections τ (d · + n) (c · + b) U) ≤ dim (lineSections τ (d · + (n - 1)) (c · + (b + a)) U) + r := by
    filter_upwards [l, le_through_all τ d c U] with a l h n b
    simpa [dim_pole τ (d · + n) (c · + b) U a, add_assoc, add_sub_assoc] using (rk_mono (isSpace_lineSections.le_through_iff.1 (h n b))).trans l
  induction n, p using Int.leInduction generalizing b with
  | base =>
    obtain ⟨a, h, k⟩ := (s.and ((tendsto_generic (φ := (-b - ·)) (by fun_prop) fun a => ⟨-b - a, by simp⟩).eventually s)).exists
    have h := h 2 b; have k := k 1 (b + a)
    norm_num at h k ⊢; linarith
  | succ n _ i =>
    obtain ⟨a, h⟩ := s.exists
    have h := h (n + 1) b
    rw [add_sub_cancel_right] at h; push_cast; linarith [i (b + a)]

end lineSections
