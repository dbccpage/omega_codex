import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ThetaTail

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Finset FormsAsCovers.Language Transport Robustness.Hodge
open FormsAsCovers.Tests.Cox (IsomorphismClass ob ob_eq_ob_iff_nonempty_iso ext_ob_iff_isExt outIso isoClass_out)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] {y w : Form 𝒜} {X Y Z N I W : IsomorphismClass 𝔸 R} {h : G}

theorem ext_assoc (a : N.Ext X I) (b : X.Ext Y Z) : ∃ W, N.Ext Y W ∧ I.Ext W Z :=
  let ⟨X, x, y⟩ := IsExt.assoc a b; ⟨ob X, x.of_iso (.refl _) (.refl _) (outIso X).symm, y.of_iso (.refl _) (outIso X).symm (.refl _)⟩

theorem ext_assoc' (a : X.Ext Y Z) (b : N.Ext Z I) : ∃ W, X.Ext W N ∧ W.Ext Y I :=
  let ⟨X, x, y⟩ := IsExt.assoc' a b; ⟨ob X, x.of_iso (.refl _) (outIso X).symm (.refl _), y.of_iso (outIso X).symm (.refl _) (.refl _)⟩

theorem Annihilates₂.ext (t : X.Ext Y Z) : Annihilates₂ y X → Annihilates₂ w Z → Annihilates₂ (y * w) Y := Tests.Mods.kills_ext (FinPart.isExt_iff.1 t)

theorem exists_swap (t : X.Ext Y N) (k : Annihilates₂ y N) : ∃ N' K, IsomorphismClass.Ext N' Y (X.twist y.g) ∧ IsomorphismClass.Ext K N' N ∧ K.Ext X (X.twist y.g) ∧ Annihilates₂ (y ^ 2) K := by
  induction X using IsomorphismClass.ind with | _ X => induction Y using IsomorphismClass.ind with | _ Y => induction N using IsomorphismClass.ind with | _ N =>
  obtain ⟨i, _, t⟩ := ext_ob_iff_isExt.1 t
  obtain ⟨v, t⟩ := t.inv
  have shift {y : Form 𝒜} {N : 𝔸.Mod R} (k : Kills y (𝟙 N.obj)) : Kills y (𝟙 (N⟦(-1 : ℤ)⟧).obj) :=
    Tests.Mods.kills_iso (FinPart.shiftIso ..).symm ((Tests.Mods.kills_shift _).2 k)
  obtain ⟨u, e⟩ := t.desc (Shear.sec y.cen y.g X) (ObjectProperty.hom_ext _ ((shift (annihilates_ob_iff.1 k)).src (f := v.hom)))
  obtain ⟨N', _, a⟩ := IsTri.cocone u
  obtain ⟨_, c⟩ := IsTri.inv (f := Shear.sec y.cen y.g X) (g := ObjectProperty.homMk (Y := Tests.Mods.res y X) (Descent.toCone _)) (FinPart.isTri_iff.2 (Descent.tri_cone _))
  obtain ⟨_, _, b, -⟩ := t.octahedral_cocone a (e ▸ c)
  rw [Tests.Cox.twist_isoClass]
  exact ⟨_, _, ext_ob_iff_isExt.2 a.isExt, ext_ob_iff_isExt.2 b.isExt.of_inv, ext_ob_iff_isExt.2 c.isExt, annihilates_ob_iff.2 (shift (sq y ▸ Tests.Mods.kills_cone ..))⟩

theorem Made.collect {s t} (m : Made IsomorphismClass.Ext s t X) (x : ∀ N ∈ s, Annihilates₂ w N) {c : ℕ} (e : X.Ext Y W) (k : N.Ext W I) (z : Annihilates₂ (w ^ 3 ^ c) N) :
    ∃ N' I', IsomorphismClass.Ext N' Y I' ∧ Annihilates₂ (w ^ 3 ^ (c + (s.card + t.card))) N' ∧ ∀ Q : ℝ → IsomorphismClass 𝔸 R → Prop, (∀ ⦃a b X Y Z⦄, IsomorphismClass.Ext X Y Z → Q a X → Q b Z → Q (a + b) Y) →
      ∀ a μ, Q a I → (∀ N ∈ t, ∀ k ≤ 3 ^ (c + (s.card + t.card)), Q (μ N) (N.twist (k • w.g))) → Q (tot t μ + a) I' := by
  induction m generalizing Y W N I c with
  | good X =>
    obtain ⟨N', u, v⟩ := ext_assoc' e k
    exact ⟨N', I, v, ((x X (by simp)).ext u z).dvd (pow_succ' w _ ▸ pow_dvd_pow _ (Nat.pow_lt_pow_right (by simp) (by simp))), by simp +contextual⟩
  | bad X =>
    obtain ⟨_, u, v⟩ := ext_assoc' e k
    obtain ⟨N', K, e₁, e₂, -, dies⟩ := exists_swap u z
    obtain ⟨I', u, v⟩ := ext_assoc e₁ v
    exact ⟨N', I', u, (dies.ext e₂ z).dvd ((pow_succ ..).symm.trans (pow_mul w (3 ^ c) 3).symm).dvd, fun Q ext a μ x y => by
      simpa using ext v (y X (by simp) _ (Nat.pow_le_pow_right (by simp) (Nat.le_add_right ..))) x⟩
  | @ext s t s' t' _ _ _ u _ _ first second =>
    simp only [Multiset.mem_add, or_imp, forall_and] at x
    obtain ⟨V, u, v⟩ := ext_assoc u e
    obtain ⟨_, _, k, z, l₁⟩ := second x.2 v k z
    obtain ⟨_, _, k, z, l₂⟩ := first x.1 u k z
    rw [show c + ((s + s').card + (t + t').card) = c + (s'.card + t'.card) + (s.card + t.card) by simp; omega]
    exact ⟨_, _, k, z, fun Q ext a μ x y => by
      rw [tot_add, add_assoc]
      exact l₂ Q ext _ μ (l₁ Q ext a μ x fun N m k l => y N (by simp [m]) k (l.trans (Nat.pow_le_pow_right (by simp) (Nat.le_add_right ..)))) fun N m => y N (by simp [m])⟩

variable [NeZero r] [Algebra ℚ R] {A : Rich 𝔸}

theorem QuarterKernelsImages.exists_kernel {m σ} {E : 𝔸.Mod R} (q : QuarterKernelsImages A σ h w E m) (nef : h ∈ A.nef) (small : ∀ k ≤ 81, Dom A h (k • w.g)) :
    ∃ N I, IsExt N (σ.slice (-(π / 4)) (π / 4) E) I ∧ Kills (w ^ 81) (𝟙 N.obj) ∧ size h I ≤ cost r 1 * (cutConstantCost r * m) ∧
      Robustness.Hodge.Under A h (cost r 1 * (2 * cutConstantCost r)) I E ∧ ∀ y : Form 𝒜, Dom A h y.g → Kills y (𝟙 E.obj) → Nil y I.obj := by
  have := pi_pos
  obtain ⟨t, eq, made⟩ : ∃ t : Multiset _, t = {q.I (-1), q.I 0} ∧ Made IsomorphismClass.Ext {ob (q.N (-1)), ob (q.N 0)} (t.map ob) (ob (σ.slice (-(π / 4)) (π / 4) E)) :=
    ⟨_, rfl, .ext (ext_ob_iff_isExt.2 (by simpa [quarter] using (σ.cuts_slice (by linarith : -(π / 4) ≤ 0) (by linarith : 0 ≤ π / 4) E).1))
      (.ext (ext_ob_iff_isExt.2 (q.ext (-1))) (.good _) (.bad _)) (.ext (ext_ob_iff_isExt.2 (q.ext 0)) (.good _) (.bad _))⟩
  obtain ⟨O, z⟩ := HasZeroObject.zero (C := 𝔸.Mod R)
  obtain ⟨N, I, e, dies, all⟩ := made.collect (c := 0) (w := w) (by simp [annihilates_ob_iff, q.kills]) (ext_ob_iff_isExt.2 (.id_zero _ z)) (ext_ob_iff_isExt.2 (.id_zero O z))
    (annihilates_ob_iff.2 ((FinPart.isZero_iff.1 z).eq_of_src ..))
  rw [show 3 ^ _ = 81 by simp [eq]] at dies all
  simp only [Multiset.forall_mem_map_iff] at all
  replace z := z.of_iso (outIso O)
  have := cost_twist_constant_pos r 1; have := cutConstantCost_nonneg (r := r)
  have key {μ} (g : IsGauge h A μ) : μ I.out ≤ cost r 1 * tot t μ := by
    refine (all (fun a X => μ X.out ≤ a) (fun _ _ _ _ _ t x y => (g.semi.le_add t).trans (add_le_add x y)) 0 (fun N => cost r 1 * μ N.out)
      ((g.semi.iso z.isoZero).trans g.semi.zero).le fun N _ k l => ?_).trans (by rw [add_zero, tot_map]; exact tot_le_mul fun N _ => by rw [g.semi.iso (outIso N)])
    have d : Dom A ((1 : ℝ) • h) (k • w.g) := (one_smul ℝ h).symm ▸ small k l
    cases g with
    | size => exact (isSize_size h).iso (outIso _) |>.trans_le (size_tw nef d _)
    | loss s p l k => exact ((IsGauge.loss s p l k).semi.iso (outIso _)).trans_le (by 
      exact (add_le_add (loss_tw nef d ..) (mul_le_mul_of_nonneg_left (size_tw nef d _) p)).trans_eq (by ring))
  subst eq
  have sum (μ : 𝔸.Mod R → ℝ) : tot {q.I (-1), q.I 0} μ = μ (q.I (-1)) + μ (q.I 0) := by simp [tot]
  refine ⟨N.out, I.out, e.of_iso (.refl _) (outIso _) (.refl _), dies, by grw [key .size, ← q.small {-1, 0}, sum, sum_pair (by simp)],
    ⟨by positivity, fun μ g => by grw [key g, sum, (q.under _).2 g, (q.under _).2 g]; linarith⟩, fun y d k => ?_⟩
  refine all (fun _ X => Nil y X.out.obj) (fun _ _ _ _ _ => (Tests.Mods.nilClass y).fin.ext₂) 0 0 ((Tests.Mods.nilClass y).fin.zero z) fun N m _ _ => ?_
  obtain rfl | rfl : N = _ ∨ N = _ := by simpa using m
  all_goals exact Tests.Mods.nil_of_kills ((annihilates_ob_iff.2 ((q.like _).2.kills d k)).twist _)

end FormsAsCovers.Summit.Fibres.Finer
