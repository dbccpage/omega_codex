import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.Defs
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.Basic
import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.Submodularity

set_option linter.unusedSectionVars false
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology SubsystemClass Lin.Sub
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {K X Y D E : ∀ n, SubsystemClass (Ω n)} {P : ∀ n, Sys (Ω n)} {α : Type*} {s : Finset α} {σ : ℝ} {C N A : ∀ n, (Ω n).Sub Unit}

theorem exists_subsystemClassMk (X : ∀ n, SubsystemClass (Ω n)) : ∃ C N A : ∀ n, (Ω n).Sub Unit, X = fun n => subsystemClassMk (C n) (N n) (A n) :=
  ⟨_, _, _, funext fun n => (X n).subsystemClassMk_part.symm⟩

theorem IsPart.tendsto (x : IsPart 𝓕 X) : Tendsto (fun n => (X n).share) 𝓕.𝒰 (𝓝 (limShare 𝓕 X)) :=
  𝓕.tendsto_lim (a := 0) (b := 1) (x.isOver.mono fun _ h => ⟨share_nonneg _, h.share_le_one⟩)

theorem IsPart.share_mem (x : IsPart 𝓕 X) : limShare 𝓕 X ∈ Set.Icc 0 1 := 𝓕.lim_mem (x.isOver.mono fun _ h => ⟨share_nonneg _, h.share_le_one⟩)

theorem limShare_eq (h : Tendsto (fun n => (X n).share) 𝓕.𝒰 (𝓝 σ)) : limShare 𝓕 X = σ := h.limUnder_eq

theorem limShare_congr (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : limShare 𝓕 X = limShare 𝓕 Y :=
  congrArg lim (map_congr (e.mono fun _ e => congrArg share e))

theorem IsPart.isSubsystem (x : IsPart 𝓕 fun n => subsystemClassMk (C n) (N n) (A n)) : 𝓕.IsSubsystem N A C (limShare 𝓕 fun n => subsystemClassMk (C n) (N n) (A n)) :=
  ⟨x.1.mono fun _ h => (over_subsystemClassMk.1 h).1, x.1.mono fun _ h => (over_subsystemClassMk.1 h).2.1, by simpa using x.tendsto⟩

theorem isPart_subsystemClassMk (r : 𝓕.Rational fun n => sys (N n) (A n)) (c : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (C n) ∧ C n ≤ N n) : IsPart 𝓕 fun n => subsystemClassMk (C n) (N n) (A n) :=
  ⟨(c.and r.over).mono fun _ h => over_subsystemClassMk.2 ⟨h.1.1, h.1.2, Sys.over_sys.1 h.2⟩, by simpa⟩

theorem IsPart.rational (x : IsPart 𝓕 X) (p : 0 < limShare 𝓕 X) : 𝓕.Rational fun n => (X n).sub := by
  obtain ⟨C, N, A, rfl⟩ := exists_subsystemClassMk X
  simpa using x.isSubsystem.rational (by simpa using x.2) p

theorem IsPart.of_whole (x : IsPart 𝓕 X) (e : ∀ᶠ n in 𝓕.𝒰, (X n).whole = (Y n).whole) (y : ∀ᶠ n in 𝓕.𝒰, (Y n).Over (𝓕.const n) (𝓕.field n)) : IsPart 𝓕 Y :=
  ⟨y, x.2.of_eventuallyEq e⟩

theorem IsPart.congr (x : IsPart 𝓕 X) (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : IsPart 𝓕 Y :=
  x.of_whole (e.mono fun _ e => e ▸ rfl) ((e.and x.1).mono fun _ h => h.1 ▸ h.2)

theorem IsPart.mul (x : IsPart 𝓕 X) (y : IsPart 𝓕 Y) : IsPart 𝓕 (X * Y) :=
  ⟨(x.1.and y.1).mono fun _ h => h.1.mul h.2, by simpa [Pi.mul_def] using x.2.mul y.2⟩

theorem IsPart.add (x : IsPart 𝓕 X) (y : IsPart 𝓕 Y) : IsPart 𝓕 (X + Y) :=
  ⟨(x.1.and y.1).mono fun _ h => h.1.add h.2, by simpa [Pi.mul_def] using x.2.mul y.2⟩

theorem limShare_mul (x : IsPart 𝓕 X) (y : IsPart 𝓕 Y) : limShare 𝓕 (X * Y) = limShare 𝓕 X * limShare 𝓕 Y := limShare_eq (by simpa using x.tendsto.mul y.tendsto)

theorem limShare_mono (x : IsPart 𝓕 X) (y : IsPart 𝓕 Y) (l : ∀ᶠ n in 𝓕.𝒰, X n ≤ Y n) : limShare 𝓕 X ≤ limShare 𝓕 Y :=
  le_of_tendsto_of_tendsto x.tendsto y.tendsto (l.mono fun _ => share_mono)

theorem isIdeal_full (p : 𝓕.Rational P) : IsIdeal 𝓕 fun n => full (P n) :=
  ⟨⟨Eventually.mono p.over fun _ => over_full.2, by simpa⟩, limShare_eq (tendsto_const_nhds.congr' (Eventually.mono p.over fun _ o => by simp [SubsystemClass.share, o.pos.ne']))⟩

theorem isIdeal_one : IsIdeal 𝓕 1 := by simpa [Sys.one_def, ← one_def, ← Pi.one_def] using isIdeal_full (𝓕 := 𝓕) .one

theorem IsPart.prod {X : α → ∀ n, SubsystemClass (Ω n)} (h : ∀ a ∈ s, IsPart 𝓕 (X a)) : IsPart 𝓕 (∏ a ∈ s, X a) := Finset.prod_induction _ _ (fun _ _ => .mul) isIdeal_one.1 h

theorem IsIdeal.congr (x : IsIdeal 𝓕 X) (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : IsIdeal 𝓕 Y := ⟨x.1.congr e, limShare_congr e ▸ x.2⟩

theorem IsIdeal.mul (x : IsIdeal 𝓕 X) (y : IsIdeal 𝓕 Y) : IsIdeal 𝓕 (X * Y) := ⟨x.1.mul y.1, by simp [limShare_mul x.1 y.1, x.2, y.2]⟩

theorem IsIdeal.add (x : IsIdeal 𝓕 X) (y : IsPart 𝓕 Y) : IsIdeal 𝓕 (X + Y) := ⟨x.1.add y, by
  simpa [x.2] using limShare_eq (X := X + Y) ((((x.tendsto.const_sub 1).mul (y.tendsto.const_sub 1)).const_sub 1).congr'
    ((x.isOver.and y.1).mono fun _ h => (h.1.share_add h.2).symm))⟩

theorem IsIdeal.prod {X : α → ∀ n, SubsystemClass (Ω n)} (h : ∀ a ∈ s, IsIdeal 𝓕 (X a)) : IsIdeal 𝓕 (∏ a ∈ s, X a) := Finset.prod_induction _ _ (fun _ _ => .mul) isIdeal_one h

theorem IsIdeal.pow (x : IsIdeal 𝓕 X) (m : ℕ) : IsIdeal 𝓕 (X ^ m) := by simpa using IsIdeal.prod (s := .range m) fun _ _ => x

theorem IsIdeal.mono (x : IsIdeal 𝓕 X) (y : ∀ᶠ n in 𝓕.𝒰, (Y n).Over (𝓕.const n) (𝓕.field n)) (l : ∀ᶠ n in 𝓕.𝒰, X n ≤ Y n) : IsIdeal 𝓕 Y :=
  have y := x.of_whole (l.mono fun _ => whole_eq_of_le) y
  ⟨y, y.share_mem.2.antisymm (x.2 ▸ limShare_mono x.1 y l)⟩

theorem IsIdeal.sub (x : IsIdeal 𝓕 X) : 𝓕.Rational fun n => (X n).sub := x.rational (x.2 ▸ one_pos)

theorem IsIdeal.divisor_eq (x : IsIdeal 𝓕 X) : divisor 𝓕 X = (NS.cls 𝓕 fun n => (X n).whole) - NS.cls 𝓕 fun n => (X n).sub := by simp [divisor, x.2]

theorem divisor_congr (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : divisor 𝓕 X = divisor 𝓕 Y := by
  simp only [divisor, NS.cls, limShare_congr e, Varieties.cls_congr (e.mono fun _ => congrArg whole), Varieties.cls_congr (e.mono fun _ => congrArg SubsystemClass.sub)]

theorem divisor_anti (x : IsPart 𝓕 X) (y : IsPart 𝓕 Y) (l : ∀ᶠ n in 𝓕.𝒰, X n ≤ Y n) : divisor 𝓕 Y ≤ divisor 𝓕 X := by
  simp only [divisor, NS.cls, Varieties.cls_congr (l.mono fun _ => whole_eq_of_le), ← map_smul]
  refine sub_le_sub_left (NS.mk_mono ?_) _
  obtain z | p := x.share_mem.1.eq_or_lt
  · rw [← z, zero_smul]; exact ((Varieties.Nef.cls _).smul y.share_mem.1).nonneg
  have le := limShare_mono x y l
  have q := p.trans_le le
  have (n : I) : X n ≤ Y n → ∃ C C' N A, C ≤ C' ∧ subsystemClassMk C N A = X n ∧ subsystemClassMk C' N A = Y n := id
  choose! C C' N A m ex ey using this
  have a : ∀ᶠ n in 𝓕.𝒰, (X n).sub = sys (C n) (A n) := l.mono fun n l => by simp [← ex n l]
  have b : ∀ᶠ n in 𝓕.𝒰, (Y n).sub = sys (C' n) (A n) := l.mono fun n l => by simp [← ey n l]
  have := Varieties.cls_pieces (C := C) ((y.rational q).of_eventuallyEq b) ((l.and x.1).mono fun n ⟨l, o⟩ => ⟨(over_subsystemClassMk.1 (ex n l ▸ o)).1, m n l⟩)
    ((x.tendsto.div y.tendsto q.ne').congr' ((l.and x.1).mono fun n ⟨l, o⟩ => by
      simpa [← ex n l, ← ey n l] using div_div_div_cancel_right₀ (over_subsystemClassMk.1 (ex n l ▸ o)).2.2.2.2.ne' ..))
  replace := smul_le_smul_of_nonneg_left ((le_add_of_nonneg_right ((Varieties.Nef.cls _).smul (sub_nonneg.2 ((div_le_one q).2 le))).nonneg).trans this) q.le
  rwa [smul_smul, mul_div_cancel₀ _ q.ne', ← Varieties.cls_congr a, ← Varieties.cls_congr b] at this

theorem divisor_full (p : 𝓕.Rational P) : divisor 𝓕 (fun n => full (P n)) = 0 := by simp [(isIdeal_full p).divisor_eq]

@[simp] theorem divisor_one : divisor 𝓕 1 = 0 := by simp [isIdeal_one.divisor_eq]

theorem divisor_nonneg (x : IsPart 𝓕 X) : 0 ≤ divisor 𝓕 X := divisor_full x.2 ▸ divisor_anti x (isIdeal_full x.2).1 (x.1.mono fun _ h => h.le_full)

theorem NS.cls_fun_mul {P Q : ∀ n, Sys (Ω n)} (p : 𝓕.Rational P) (q : 𝓕.Rational Q) : NS.cls 𝓕 (fun n => P n * Q n) = NS.cls 𝓕 P + NS.cls 𝓕 Q := NS.cls_mul p q

theorem divisor_mul_part (x : IsIdeal 𝓕 X) (y : IsPart 𝓕 Y) :
    divisor 𝓕 (X * Y) = (NS.cls 𝓕 fun n => (X n).whole) - limShare 𝓕 Y • (NS.cls 𝓕 fun n => (X n).sub) + divisor 𝓕 Y := by
  simp only [divisor, limShare_mul x.1 y, x.2, one_mul, Pi.mul_apply, whole_mul, SubsystemClass.sub_mul, NS.cls_fun_mul x.whole y.2]
  obtain z | p := y.share_mem.1.eq_or_lt
  · rw [← z]; module
  · rw [NS.cls_fun_mul x.sub (y.rational p)]; module

theorem divisor_mul (x : IsIdeal 𝓕 X) (y : IsIdeal 𝓕 Y) : divisor 𝓕 (X * Y) = divisor 𝓕 X + divisor 𝓕 Y := by
  rw [divisor_mul_part x y.1, y.2, one_smul, x.divisor_eq]

theorem divisor_prod {X : α → ∀ n, SubsystemClass (Ω n)} (h : ∀ a ∈ s, IsIdeal 𝓕 (X a)) : divisor 𝓕 (∏ a ∈ s, X a) = ∑ a ∈ s, divisor 𝓕 (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.forall_mem_cons] at h; rw [Finset.prod_cons, Finset.sum_cons, divisor_mul h.1 (.prod h.2), ih h.2]

theorem divisor_pow (x : IsIdeal 𝓕 X) (m : ℕ) : divisor 𝓕 (X ^ m) = (m : ℝ) • divisor 𝓕 X := by
  simpa [Nat.cast_smul_eq_nsmul] using divisor_prod (s := .range m) fun _ _ => x

theorem divisor_mul_full (x : IsIdeal 𝓕 X) (p : 𝓕.Rational P) : divisor 𝓕 (X * fun n => full (P n)) = divisor 𝓕 X := by
  rw [divisor_mul x (isIdeal_full p), divisor_full p, add_zero]

theorem divisor_add_le (h : IsIdeal 𝓕 K) (x : IsPart 𝓕 X) : divisor 𝓕 (K + X) ≤ divisor 𝓕 K := by
  rw [← divisor_mul_full h x.2]
  refine divisor_anti (h.1.mul (isIdeal_full x.2).1) (h.1.add x) (.of_forall fun i => ?_)
  obtain ⟨C, N, A, C', N', A', T, -, c, n, a, c', n', a', e, f⟩ := exists_pair (K i) (X i)
  rw [Pi.mul_apply, Pi.add_apply, ← e, ← f, whole_subsystemClassMk, full_sys, subsystemClassMk_mul c n a n' n' a', subsystemClassMk_add c n a c' n' a']
  exact subsystemClassMk_le le_sup_left

def Diamond {Ω : Lin} [Tensor Ω] (D X Y E : SubsystemClass Ω) : Prop :=
  ∃ C C' D' E' N A, X = subsystemClassMk C N A ∧ Y = subsystemClassMk C' N A ∧ D = subsystemClassMk D' N A ∧ E = subsystemClassMk E' N A ∧ D' ≤ C ⊓ C' ∧ E' ≤ C ⊔ C'

theorem divisor_submodular (d : IsPart 𝓕 D) (x : IsIdeal 𝓕 X) (y : IsPart 𝓕 Y) (e : IsPart 𝓕 E) (s : limShare 𝓕 D = limShare 𝓕 Y)
    (h : ∀ᶠ n in 𝓕.𝒰, Diamond (D n) (X n) (Y n) (E n)) : divisor 𝓕 X + divisor 𝓕 Y ≤ divisor 𝓕 E + divisor 𝓕 D := by
  have (n : I) (h : Diamond (D n) (X n) (Y n) (E n)) : ∃ _, _ := h
  choose! C C' D' E' N A ex ey ed ee lo hi using this
  replace x := x.congr (h.mono ex); replace y := y.congr (h.mono ey); replace d := d.congr (h.mono ed)
  rw [limShare_congr (h.mono ed), limShare_congr (h.mono ey)] at s
  have r : 𝓕.Rational fun n => sys (N n) (A n) := by simpa using y.2
  have c : 𝓕.IsSubsystem N A C 1 := x.2 ▸ x.isSubsystem
  have u := c.sup y.isSubsystem
  have a := divisor_anti e (isPart_subsystemClassMk r (u.const.and u.le)) (h.mono fun n h => ee n h ▸ subsystemClassMk_le (hi n h))
  have b := NS.mk_mono (r.cls_sup_le c y.isSubsystem (s ▸ d.isSubsystem) (h.mono lo))
  grw [← a, divisor_congr (h.mono ex), divisor_congr (h.mono ey), divisor_congr (h.mono ed)]
  simp only [map_add, map_smul] at b
  simp only [divisor, s, x.2, limShare_eq (X := fun n => subsystemClassMk (C n ⊔ C' n) (N n) (A n)) (by simpa using u.share), whole_subsystemClassMk, sub_subsystemClassMk, Pi.sup_apply]
  linear_combination (norm := exact le_of_eq (by module)) b

end RankTwoForms.Hybrid
