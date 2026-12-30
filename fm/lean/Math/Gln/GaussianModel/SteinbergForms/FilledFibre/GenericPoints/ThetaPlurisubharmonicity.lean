import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericPoints.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.NearlyFilledSubspaces
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.AffinoidAtlas

noncomputable section
namespace SteinbergForms.Filling.Typical
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Local Local.Lengths Theta Chow
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Shtuka)
open Cells (apart)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {k K : Lin} [Tensor k] [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} [NeZero n] {G H Δ A S ι J β : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]} {θ : ℝ}
  {𝒜 : Subalgebra Cl (S → Cl)} {𝓤 : Filter (S × S)} {B : Set (Shtuka Cl n)}

theorem margins_onFactor [Fintype β] [DecidableEq β] {κ : β → σ → Type} {μ : σ → Type} [∀ b i, Fintype (κ b i)] {b} {a : S → ∀ i, Matrix (μ i) (κ b i) Cl}
    (h : Margins 𝒜 𝓤 θ a) : Margins 𝒜 𝓤 θ fun y => onFactor κ b (a y) := by
  classical
  refine ⟨fun y => (h.int y).onFactor, fun i u v => ?_, fun ε e => (h.slow ε e).imp fun U h => ⟨h.1, h.2.mono fun i ⟨E, c, h⟩ => ⟨E ×ˢ .univ, ?_, fun p m v s l d u o => ?_⟩⟩⟩
  · simp only [onFactor, Matrix.of_apply]; split; exacts [h.mem .., zero_mem 𝒜]
  · rw [Fintype.card_congr (Equiv.piSplitAt b (κ · i)), Fintype.card_prod, Finset.card_product, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right c (by positivity)
  · rw [onFactor_mulVec]
    exact h p m _ s (((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun _ => norm_le_pi_norm ..).trans l) (approxKernel_onFactor_iff.1 d u.2) _ (by simpa using o)

theorem subnorm_test [Finite J] {κ : σ → Type} {ρ : J → σ → Type} [∀ i, Fintype (κ i)] [HasChart κ] {a : B → ∀ j i, Matrix (ρ j i) (κ i) Cl}
    (h : ∀ j, Margins (analyticOn B) (weak (analyticOn B)) θ (a · j)) (Y : J → K.Sub Unit) (p : 0 ≤ θ) : HasFlatMinorants (analyticOn B) (weak (analyticOn B)) fun z => test (a z) Y θ := by
  classical
  obtain ⟨R, fit⟩ := Lengths.fits κ Y
  choose e o l i r using fun j => Bop.exists_proj_off R.sites.countable_toSet (fit.off j)
  have q (j) := (Bop.IsProj.mk (Bop.deep_zero_iff.2 (l j)) (i j)).compl
  have pre (j) : (1 - e j).val.submodulePreimage (ball θ) = sub (Y j) ⊔ ball θ := by
    refine le_antisymm (fun x m => ?_) (sup_le (act_le_iff.1 ?_) (act_le_iff.1 (by simpa using act_le_ball_add (Bop.deep_iff.1 (q j).deep) (le_refl (ball θ)))))
    · have a : sub.onMap (e j).val x ∈ sub (Y j) := by rw [← r, Lin.Map.range, ← act_sub]; exact Lin.Map.mem_image.2 ⟨x, by simp, rfl⟩
      exact Lin.Sub.mem_sup.2 ⟨_, a, _, Lin.Map.mem_preimage.1 m, by simp⟩
    · rw [act_sub, ← r, Lin.Map.range, ← Lin.Map.image_comp, show (1 - e j).val.comp (e j).val = ((1 - e j) * e j).val from rfl, one_sub_mul, i]; simp
  convert (subnorm_len (K := K) (X := (1 - e ·)) (w := fun _ _ => θ) fit.one h (fun j => Bop.deep_zero_iff.1 (q j).deep) (fun _ => (IsWeight.const θ).1)
    (fun _ _ => le_rfl) p).const_mul (inv_nonneg.2 p) using 2 with z
  rw [Local.test, length_chart fit, div_eq_inv_mul, opLength, opSol, sol]
  simp only [← pre, fun j => ((on_ordOp (K := K) R (square (a z j))).commute (Bop.On.one.sub (o j)) disjoint_compl_right).eq]
  congr! 4 with j
  exact eq_of_forall_le_iff fun M => by simp only [← act_le_iff, ← act_comp]; rfl

variable (𝒮 : Sections σ A toH mat)

theorem exists_good_margins (h : Leaf.Bounded B) (b : GL (Fin n) ℚ_[ℓ]) {r : ℝ} (p : 0 < r) : ∃ 𝒜 ∈ Leaf.Potential.fine B, ∀ᶠ C in atTop, ∀ V ∈ 𝒜, V ⊆ B → ∀ g w D,
    ∃ M : 𝒮.Reader (A × ℝ) (Shtuka Cl n) g w, (∀ z ∈ V, M.Good z id (tube (z.translate b) r) C D) ∧
      ∀ j, Margins (analyticOn V) (weak (analyticOn V)) D fun z => M.mat z j := by
  obtain ⟨𝒜, fin, chart, fine⟩ := exists_plain h b
  suffices ∀ U ∈ 𝒜, ∀ᶠ C in atTop, ∀ V ⊆ U ∩ B, ∀ g w D, ∃ M : 𝒮.Reader (A × ℝ) (Shtuka Cl n) g w, (∀ z ∈ V, M.Good z id (tube (z.translate b) r) C D) ∧
      ∀ j, Margins (analyticOn V) (weak (analyticOn V)) D fun z => M.mat z j from ⟨_, fine, (fin.eventually_all.2 this).mono fun _ h V ⟨U, m, o⟩ l =>
    h U m V (subset_inter (Leaf.Potential.subset_of_around o) l)⟩
  intro W m
  obtain ⟨j, c, q, big⟩ := (chart W m).2
  have t := tame_of_bounded h
  obtain ⟨⟨a, l⟩, d, o, off⟩ := And.intro t.exists_box t.off
  obtain ⟨U, ω, ch, X, -⟩ := exists_charts a fun _ : Unit => b
  obtain ⟨s, u, X⟩ := X j (min c d) (by positivity)
  obtain ⟨F, ch, su⟩ := ch j s u
  refine (𝒮.readableOn_chart su () p).mono fun C read V sub g w D => ?_
  have le : V ⊆ U j s u := fun z m => X z (l (sub m).2) (min_le_of_right_le (off z (sub m).2)) fun _ => min_le_of_left_le (big z (sub m).1)
  refine (read g w D).imp fun M ⟨slow, good⟩ => ⟨fun z m => good z (le m), fun j => ?_⟩
  obtain ⟨-, s, a, x, y, e⟩ := slow j
  simp only [e]
  exact margins_of_slow x y (fun v => mem_analyticOn (chart_analytic ch (t.mono fun _ m => (sub m).2) le v.1.2)) (fun v y => ch.saturated.le _ _ (le y.2))
    (fun y => ⟨y, le y.2, rfl⟩) le_rfl

variable (G H ι n) in
structure Factors where
  map : G →* H
  continuous : Continuous map
  adele : ι → H
  matrix : ι → GL (Fin n) ℚ_[ℓ]
  ratio : ι → ℝ
  pos (l) : 0 < ratio l

namespace Factors
variable (F : Factors n G H ι) [Finite ι] {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {C : Set G}

abbrev leaves (g : G) (l : ι) : H := F.map g * F.adele l
abbrev tubes (z : Shtuka Cl n) (l : ι) : Tubes n := tube (z.translate (F.matrix l)) (F.ratio l)

theorem eventually_covers (fin : ∀ {C}, IsCompact C → ((Γ : Set (G × SL(n, ℚ_[ℓ]))) ∩ C).Finite) (rat : ∀ γ ∈ Γ, ∃ δ, toH δ = F.map γ.1 ∧ (mat δ).1 = γ.2)
    (c : IsCompact C) (b : Leaf.Bounded B) : ∀ᶠ E in atTop, ∀ V ∈ 𝓝 (1 : H), ∀ D, ∃ U ∈ 𝓝 (1 : G), ∃ r > 0, ∀ x ∈ C ×ˢ B, ∀ y ∈ C ×ˢ B, x.1⁻¹ * y.1 ∈ U →
      apart x.2 y.2 ≤ r → ∀ γ ∈ Γ, (γ.1 * x.1, γ.2 • x.2) ∈ C ×ˢ B →
        ∀ l, Sections.Covers toH mat V E D (F.leaves y.1 l) (F.tubes y.2 l) (F.leaves (γ.1 * x.1) l) (F.tubes (γ.2 • x.2) l) := by
  obtain ⟨P, p, moves⟩ := b.exists_isCompact b
  have t := tame_of_bounded b
  filter_upwards [(tendsto_id.atTop_div_const two_pos).eventually <| eventually_all.2 fun l => ((t.translate (F.matrix l).det_ne_zero).shift (F.pos l)).and <|
    (fin ((c.mul c.inv).prod p)).eventually_all.2 fun γ _ =>
      ((t.smul (b := γ.2.1) (by simp)).translate (F.matrix l).det_ne_zero).tube_smul (b := γ.2⁻¹.1) (by rw [γ.2⁻¹.2]; simp) (F.pos l), eventually_ge_atTop 0] with E h o V v D
  choose δ δ0 near using fun l => (h l).1 D
  choose τ τ0 move using fun l => exists_apart_translate (F.matrix l).1 (δ0 l)
  obtain ⟨r, small, r0⟩ := ((eventually_all.2 fun l => Ioc_mem_nhdsGT (τ0 l)).and self_mem_nhdsWithin).exists
  have := F.continuous
  refine ⟨_, eventually_all.2 fun l => (Continuous.tendsto' (f := fun u => (F.adele l)⁻¹ * F.map u⁻¹ * F.adele l) (by fun_prop) 1 1 (by simp)).eventually_mem v, r, r0,
    fun x i y j u a γ g m l => ?_⟩
  obtain ⟨δ, e, f⟩ := rat γ g
  refine ⟨δ, ⟨_, u l, by simp [leaves, e, mul_assoc]⟩, fun s k w z => ⟨act γ.2⁻¹.1 w, near l _ ⟨_, i.2, rfl⟩ _ ⟨_, j.2, rfl⟩
    (move l _ _ ((Cells.apart_comm ..).trans_le (a.trans (small l).2))) s k ?_, by rw [f]; exact act_act_inv γ.2.toGL w⟩⟩
  have := (h l).2 γ ⟨g, ⟨_, m.1, _, inv_mem_inv.2 i.1, by simp⟩, moves _ _ i.2 m.2⟩ ((γ.2 • x.2).translate (F.matrix l)) ⟨_, ⟨_, i.2, rfl⟩, rfl⟩ (s + E / 2)
    (by linarith [k.1]) w (by rwa [add_assoc, id, add_halves])
  rwa [γ.2⁻¹.2, norm_one, mul_one, ← Shtuka.translate_smul, ← Shtuka.sl_smul, inv_smul_smul] at this

end Factors
end SteinbergForms.Filling.Typical
