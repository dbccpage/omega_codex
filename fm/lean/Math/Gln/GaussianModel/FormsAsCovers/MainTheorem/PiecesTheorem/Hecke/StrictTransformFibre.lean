import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.ImagesCokernels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FibreLayers
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.SpecialFibreAngles

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Grand.GradedComplexes
open FormsAsCovers.Tests.Mods (tw twAdd twZero res)
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {E : 𝔸.Mod R} {h : G} {C θ ψ φ : ℝ} {y z w : Form 𝒜} {A : Rich 𝔸}
  {On : 𝔸.Mod R → Prop} {τ : 𝔸.Mod R → ℝ}

variable (σ On) in
structure IsSupport : Prop extends Tests.IsTriClass On where
  twist {E : 𝔸.Mod R} (g : G) : On E → On ((tw g).obj E)
  hi {E : 𝔸.Mod R} (θ : ℝ) : On E → On (σ.hi θ E)

variable (On) in
def Inherits (E Q : 𝔸.Mod R) : Prop := ∀ w : Form 𝒜, (∀ E, On E → Nonempty ((tw w.g).obj E ≅ E)) → Kills w (𝟙 E.obj) → Kills w (𝟙 Q.obj)

omit [Module ℝ G] in
theorem inherits {I Q} (t : IsExt I E Q) (a : σ.below φ I) (b : σ.above θ Q) (o : On Q) (l : φ ≤ θ + π := by linarith) : Inherits On E I ∧ Inherits On E Q :=
  let ⟨_, _, t⟩ := t
  ⟨fun _ e k => Tests.Mods.kills_sub t a (b.of_iso (e Q o).some.symm) k.tgt l, fun _ e k => Tests.Mods.kills_quot t a (b.of_iso (e Q o).some.symm) k.src l⟩

theorem shares {I Q} (F : IsFrame A h C σ) (b : σ.Between (-(3 / 2)) (1 / 2) E) (t : IsExt I E Q) (lo : σ.below (1 / 2) I) (hi : σ.above (-(3 / 2)) Q) :
    IsShare σ E I h C (145 * C ^ 2) A ∧ IsShare σ E Q h C (145 * C ^ 2) A := by
  have one := F.one_le
  have := size_nonneg h E
  have π₃ := pi_gt_three
  have base : IsPart σ E E := ⟨.base, b.mono⟩
  have big : size h I ≤ 144 * C ^ 2 * size h E := by grw [F.le_mass I, mass_sub_le t lo.mono hi, F.mass_le]; exact le_of_eq (by ring)
  have thin {δ : ℝ} {g} (s) (a : 0 ≤ δ) (b d) := (F.cut (g := g) s t lo.mono hi a b d).trans
    (mul_le_mul_of_nonneg_right (show C ≤ 144 * C ^ 2 by nlinarith) (by have := loss_nonneg h g s E; positivity))
  have sq : 1 ≤ C ^ 2 := one_le_pow₀ one
  obtain ⟨i, p, tri⟩ := id t
  refine ⟨.mono ⟨base.sub t lo.mono hi.mono, big, thin, fun s k => Tests.Mods.kills_sub tri lo ((F.gentle s).above hi) k.tgt⟩ (by linarith), base.quot t lo.mono hi.mono,
    by nlinarith [(isSize_size h).le₃ t], fun {δ g} s a b d => ?_, fun s k => Tests.Mods.kills_quot tri lo ((F.gentle s).above hi) k.src⟩
  nlinarith [(isSize_loss h g s).le₃ t, thin s a b d, loss_nonneg h g s E, mul_nonneg a this]

variable (F : IsFrame A h C σ) (on : IsSupport σ On)
include F on

theorem exists_step (s : IsSmall h C A y.g) (turn : ∀ θ E, On E → σ.above θ E → σ.above (θ - 1 / 20) ((tw w.g).obj E)) (o : On E) (b : σ.Between ψ (1 / 2) E)
    (b' : σ.below φ ((tw (-y.g)).obj E)) (k : Kills (y * w) (𝟙 E.obj)) (angle : -(3 / 2) ≤ θ ∧ θ + 1 / 20 ≤ ψ ∧ ψ ≤ φ ∧ φ ≤ 1 / 2) :
    ∃ I Q K, IsExt I E Q ∧ IsExt ((tw (-y.g)).obj E) I K ∧ σ.below θ K ∧ σ.above θ Q ∧ σ.Between ψ φ I ∧ On I ∧ On Q ∧ Kills y (𝟙 Q.obj) ∧ Kills w (𝟙 I.obj) ∧
      IsShare σ E I h C (145 * C ^ 2) A ∧ IsShare σ E Q h C (145 * C ^ 2) A := by
  have := pi_gt_three
  obtain ⟨_, _, _, _⟩ := angle
  have e : (tw y.g).obj ((tw (-y.g)).obj E) ≅ E := twAdd E rfl ≪≫ twZero _ (neg_add_cancel _)
  have oQ := on.hi θ (on.ext₃ (Tests.Mods.ext_res y _) (on.twist (-y.g) o) (on.iso e.symm o))
  obtain ⟨I, t, u, k, k'⟩ := Tests.Mods.kills_image (θ := θ) (ε := 1 / 20) ((F.gentle s).above (σ.above_hi θ _)) (turn _ _ oQ (σ.above_hi θ _))
    (turn _ _ (on.iso e.symm o) (b.above.of_iso e.symm)).mono (by norm_num) (by linarith) b'.mono (b.above.of_iso e.symm).mono (Tests.Mods.kills_twist_obj.2 k)
  replace t := t.iso₂ e
  have lo : σ.below φ I := u.below₂ b' (σ.below_lo θ _).mono
  exact ⟨I, _, _, t, u, σ.below_lo θ _, σ.above_hi θ _, ⟨t.above₁ b.above (σ.above_hi θ _), lo⟩, on.ext₁ t o oQ, oQ, k, k',
    shares F b.mono t lo.mono (σ.above_hi θ _).mono⟩

theorem exists_strict (s : IsSmall h C A y.g) (s' : IsSmall h C A z.g) (same : ∀ n E, On E → Nonempty ((tw ((y * z) ^ (n : ℕ)).g).obj E ≅ E))
    (add : ∀ ⦃I E Q⦄, IsExt I E Q → On I → On E → On Q → τ E = τ I + τ Q) (zero : ∀ Q, On Q → Kills y (𝟙 Q.obj) → τ Q = 0)
    (angle : -(3 / 2) ≤ θ ∧ θ + 1 / 20 ≤ ψ ∧ ψ ≤ φ ∧ φ ≤ 2 / 5) (n : ℕ) (o : On E) (b : σ.Between ψ φ E) (k : Kills ((y * z) ^ (n + 1)) (𝟙 E.obj)) :
    ∃ Q, On Q ∧ σ.Between θ (φ + 1 / 20) Q ∧ Kills z (𝟙 Q.obj) ∧ Inherits On E Q ∧
      IsShare σ E Q h C ((290 * C ^ 2) ^ (2 * (n + 1))) A ∧ |τ E| ≤ (n + 1) * |τ Q| := by
  have := two_le_pi; have := F.one_le
  obtain ⟨_, _, _, _⟩ := angle
  induction n using Nat.strong_induction_on generalizing E with | _ n ih =>
  rw [pow_succ', mul_assoc] at k
  obtain ⟨I, Q, K, t, u, bK, bQ, bI, oI, oQ, kQ, kI, sI, -⟩ := exists_step (θ := θ) (ψ := ψ) (w := z * (y * z) ^ n) F on s
    (fun _ E o a => ((F.gentle s').above a).of_iso ((same n _ (on.twist z.g o)).some.symm ≪≫ twAdd E rfl)) o b.mono ((F.gentle s.neg).below b.below) k
    (by and_intros <;> linarith)
  have low : σ.below φ ((tw (-z.g)).obj I) := (u.map (tw _)).below₂ (b.below.of_iso (.symm (twAdd E rfl ≪≫ (same 1 _ (on.twist _ o)).some.symm ≪≫ twAdd E rfl ≪≫
    twZero E (by rw [pow_one, ← neg_add]; exact neg_add_cancel _)))) ((F.gentle s'.neg).below bK).mono
  obtain ⟨J, V, -, v, -, -, bV, bJ, oJ, oV, kV, kJ, sJ, sV⟩ := exists_step (θ := θ) (ψ := ψ) F on s'
    (fun _ E o a => (a.of_iso (same n E o).some.symm).mono) oI bI.mono low kI (by and_intros <;> linarith)
  rw [add t oI o oQ, zero Q oQ kQ, add_zero, add v oJ oI oV]
  have i := (inherits t bI.below bQ oQ).1; have j := inherits v bJ.below bV oV
  have last (l : |τ J + τ V| ≤ (n + 1) * |τ V|) : ∃ Q, On Q ∧ σ.Between θ (φ + 1 / 20) Q ∧ Kills z (𝟙 Q.obj) ∧ Inherits On E Q ∧
      IsShare σ E Q h C ((290 * C ^ 2) ^ (2 * (n + 1))) A ∧ |τ J + τ V| ≤ (n + 1) * |τ Q| :=
    ⟨V, oV, ⟨bV, v.below₃ bJ.below bI.below⟩, kV, fun w e => j.2 w e ∘ i w e, (sI.trans sV (by positivity) (by positivity)).mono <|
      le_trans (by linarith [show 0 ≤ C ^ 4 by positivity]) (pow_le_pow_right₀ (m := 2) (by nlinarith) (by omega)), l⟩
  obtain _ | n := n
  · refine last (by rw [zero J oJ (kJ.of_dvd (by simp))]; simp)
  obtain ⟨W, oW, bW, kW, iW, sW, l⟩ := ih n n.lt_succ_self oJ bJ kJ
  obtain e | e := le_total |τ W| |τ V|
  · exact last (by grw [abs_add_le, l, e]; push_cast; linarith)
  · exact ⟨W, oW, bW, kW, fun w e => iW w e ∘ j.1 w e ∘ i w e,
      ((sI.trans sJ (by positivity) (by positivity)).trans sW (by positivity) (by positivity)).mono (le_of_eq (by ring)),
      by grw [abs_add_le, l, e]; push_cast; linarith⟩

end FormsAsCovers.Summit.Hecke
