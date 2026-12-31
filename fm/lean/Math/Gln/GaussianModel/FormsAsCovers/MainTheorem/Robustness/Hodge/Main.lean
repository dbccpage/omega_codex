import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.ThickComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.ProductRanks
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.IsomorphismClasses

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Slicing Grand.GradedComplexes FormsAsCovers.Bound.Layers Finset FormsAsCovers.Language Transport
open FormsAsCovers.Boundary.Hodge (mulBy rank_slice)
open FormsAsCovers.Tests.Mods (row Avoids avoidsClass)
open FormsAsCovers.Shear (tw)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r]
  {𝔸 𝔸' : Axes 𝒜 r} [Same 𝔸 𝔸'] {R : Type} [Ring R] [BigLength R] [Module ℝ G] {A : Rich 𝔸} {σ : Stability (𝔸.Mod R)} {h q Ω W : G} {θ : ℝ}
  {X : 𝔸.Mod R} {d y : Form 𝒜}

variable (r) in
def sliceCostConst : ℝ := (scale r).C ^ 2 * (17 * localCostSliceConstant r + 1)

variable (r) in
def imageCostMassFactor : ℝ := 2 * (scale r).C ^ 2 * localCostSliceConstant r + 6 * (scale r).C ^ 3 * (localCostSliceConstant r + 1)

structure IsSplit (A : Rich 𝔸) (h q : G) (C : ℝ) (y : Form 𝒜) (E I N : 𝔸.Mod R) : Prop where
  image : Like A h q I E
  kernel : Like A h q N E
  image_le : Under A h C I E
  kernel_le : Under A h C N E
  kills : Kills y (𝟙 N.obj)
  test ⦃t : 𝔸.Mod R → ℝ⦄ : AddsNear A h q E t → t E = t I + t N

namespace IsPlain
variable (f : IsPlain 𝔸' A σ)
include f

theorem under_slice (θ) (E : 𝔸.Mod R) : Under A 𝔸'.h (sliceCostConst r) (σ.slice θ (θ + π / 4) E) E := by
  have := (scale r).one_le_C; have := localCostSliceConstant_pos (r := r); have := size_nonneg 𝔸'.h E
  have sz : size 𝔸'.h (σ.slice θ (θ + π / 4) E) ≤ (scale r).C * ((scale r).C * size 𝔸'.h E) := by grw [f.le_mass, σ.mass_hi_le, σ.mass_lo_le, f.mass_le]
  unfold sliceCostConst
  refine ⟨by positivity, ?_⟩
  rintro _ (_ | @⟨δ, g, s, p, l, d⟩)
  · grw [sz, ← sub_nonneg]; ring_nf; positivity
  have := loss_nonneg 𝔸'.h g s E
  dsimp only
  grw [f.loss_slice p l d, Stability.rk_le_mass, Stability.rk_le_mass, (mass_gap ..).1, sz, ← sub_nonneg]; ring_nf; positivity

theorem avoids_lo (n : y.g ∈ A.nef) (k : Avoids y X.obj) : Avoids y (σ.lo θ X).obj := by
  have b := σ.below_lo θ X
  have comm {X Y : 𝔸.Mod R} (u : X ⟶ Y) : u ≫ mulBy y Y = mulBy y X ≫ (tw 𝔸 R y.g).map u := ObjectProperty.hom_ext _ (comp_times _)
  obtain ⟨u, e⟩ := (σ.isCut θ X).lift (f.convex n b) ((tw 𝔸 R y.g).map (σ.loι θ X) ≫ k.iso.inv)
  replace e : u ≫ σ.loι θ X ≫ mulBy y X = _ := (Category.assoc ..).symm.trans (k.iso.eq_comp_inv.1 e)
  obtain ⟨v, w⟩ := (tw 𝔸 R y.g).map_surjective (u ≫ mulBy y _)
  obtain rfl : v = 𝟙 _ := b.hom_ext ((tw 𝔸 R y.g).map_injective (by rw [Functor.map_comp, w, Category.assoc, ← comm, e, Category.id_comp]))
  exact ((isFin _).ι.mapIso ⟨mulBy y _, u, b.hom_ext ((cancel_mono k.iso.hom).1 (show _ ≫ mulBy y X = _ ≫ mulBy y X by
    rw [Category.assoc, Category.assoc, e, Category.id_comp, comm])), w.symm.trans ((tw 𝔸 R y.g).map_id _)⟩).isIso_hom

theorem like_lo (θ) (E : 𝔸.Mod R) : Like A 𝔸'.h 𝔸'.h (σ.lo θ E) E := by
  obtain ⟨a, above⟩ := σ.exists_above E
  obtain ⟨n, l⟩ := exists_nat_ge ((θ - a) / (π / 4))
  rw [div_le_iff₀ (by positivity)] at l
  induction n generalizing θ with
  | zero => exact .zero (isZero_lo.2 (above.mono (by simpa using l)))
  | succ n ih =>
    obtain ⟨θ, rfl⟩ := add_right_surjective (π / 4) θ
    obtain ⟨c, u⟩ := (ih θ (by push_cast at l; linarith)).1
    have v := f.under_slice θ E
    exact ⟨⟨_, add_nonneg u.1 v.1, fun μ m => by grw [m.semi.le_add (σ.cuts_lo (a := θ) (by angles) E).1, u.2 m, v.2 m, add_mul]⟩,
      fun _ d k => (k.cuts (f.turns d).above (by linarith [two_le_pi]) (σ.cuts ..)).1, fun _ => f.avoids_lo⟩

theorem like_slice (θ) (E : 𝔸.Mod R) : Like A 𝔸'.h 𝔸'.h (σ.slice θ (θ + π / 4) E) E :=
  ⟨⟨_, f.under_slice θ E⟩, fun _ d k => (((f.like_lo ..).2 d k).cuts (f.turns d).above (by linarith [two_le_pi]) (σ.cuts ..)).2,
    fun y n k => (avoidsClass y).fin.ext₃ (σ.isExt ..) (f.avoids_lo n (f.avoids_lo n k)) (f.avoids_lo n k)⟩

theorem sum_le {μ} (m : IsGauge 𝔸'.h A μ) {J} {E : 𝔸.Mod R} (e : σ.mass E = ∑ k ∈ J, σ.mass (quarter σ k E)) : ∑ k ∈ J, μ (quarter σ k E) ≤ sliceCostConst r * μ E := by
  have := (scale r).one_le_C; have := localCostSliceConstant_pos (r := r); have := size_nonneg 𝔸'.h E
  have sz : ∑ k ∈ J, size 𝔸'.h (quarter σ k E) ≤ (scale r).C * ((scale r).C * size 𝔸'.h E) := by grw [sum_le_sum fun _ _ => f.le_mass _, ← mul_sum, ← e, f.mass_le]
  unfold sliceCostConst
  obtain _ | @⟨δ, g, s, p, l, d⟩ := m
  · grw [sz, ← sub_nonneg]; ring_nf; positivity
  have := loss_nonneg 𝔸'.h g s E
  dsimp only
  grw [sum_add_distrib, ← mul_sum, f.sum_loss_le p l d, sz, ← sub_nonneg]; ring_nf; positivity

theorem exists_kernel (d : Dom A 𝔸'.h y.g) (b : σ.Between θ (θ + π / 4) X) : ∃ I N, IsExt N X I ∧ Like A 𝔸'.h 𝔸'.h I X ∧ Like A 𝔸'.h 𝔸'.h N X ∧
    Kills y (𝟙 N.obj) ∧ Under A 𝔸'.h (imageCostMassFactor r) I X ∧
    size 𝔸'.h I ≤ (scale r).C * (6 * rankAt ((scale r).lines R) (θ - 3 * π / 8) ((sight 𝔸').map (mulBy y X))) := by
  have := (scale r).one_le_C; have := localCostSliceConstant_pos (r := r); have := size_nonneg 𝔸'.h X; have := two_le_pi
  obtain ⟨I, L, p, q, i, e, t, mid, low, ⟨φ, C, cone, cut⟩, mass⟩ := Hodge.exists_image f.sees (mulBy y X) b ((f.turns d).above b.1).mono
  have le : size 𝔸'.h I ≤ (scale r).C * (6 * rankAt ((scale r).lines R) (θ - 3 * π / 8) ((sight 𝔸').map (mulBy y X))) := by grw [f.le_mass, f.mass_le_slice_mass, mass]
  have sz : size 𝔸'.h I ≤ (scale r).C * (6 * ((scale r).C ^ 2 * size 𝔸'.h X)) := by
    grw [le, ← Category.id_comp ((sight 𝔸').map _), rankAt_comp_le, Stability.rk_le_mass, mass_sight]
  have u : Under A 𝔸'.h (imageCostMassFactor r) I X := by
    unfold imageCostMassFactor
    refine ⟨by positivity, ?_⟩
    rintro _ (_ | @⟨δ, g, s, p, l, d⟩)
    · grw [sz, ← sub_nonneg]; ring_nf; positivity
    have := loss_nonneg 𝔸'.h g s X
    dsimp only
    grw [f.loss_image p l d t.isExt mid low, sz, ← sub_nonneg]; ring_nf; positivity
  have unit ⦃z : Form 𝒜⦄ (n : z.g ∈ A.nef) (k : Avoids z X.obj) : Avoids z I.obj :=
    (avoidsClass z).fin.ext₂ t.isExt k (cut ▸ f.avoids_lo n ((avoidsClass z).fin.ext₃ cone k (k.twist _)))
  obtain ⟨v, t⟩ := t.inv
  replace low := low.shift (θ := θ + 5 * π / 8) (-1)
  have like : Like A 𝔸'.h 𝔸'.h I X := ⟨⟨_, u⟩, fun _ d k => Kills.of_comp' t (f.turns d).above low mid.1 (u := 𝟙 _) k.src, unit⟩
  refine ⟨I, _, t.isExt, like, ⟨Like.refl.under_of (fun _ m => m.le₁ t.isExt) like, fun _ d k => Kills.of_comp t (f.turns d).above low mid.1 k.tgt,
    fun z n k => (avoidsClass z).fin.ext₁ t.isExt k (unit n k)⟩, Kills.of_comp t (f.turns d).above low mid.1 ?_, u, le⟩
  exact congrArg (·.hom) (show v ≫ mulBy y X = 0 by rw [← e, t.zero_assoc, zero_comp])

end IsPlain

variable [Algebra ℚ R]

theorem exists_split (am : IsAmple A h) (small : Dom A h (factors r • y.g)) (E : 𝔸.Mod R) :
    ∃ I N, IsSplit A h h ((1 + imageCostMassFactor r) * sliceCostConst r) (y ^ factors r) E I N ∧
      size h I ≤ (scale r).C * (6 * (ghostCostConstant r * ∑ k ∈ range (factors r), ∑ n ∈ range (reach r + 1), rankRow y E (n • h + k • y.g))) := by
  obtain ⟨σ, f⟩ := exists_plain (𝔸' := am.axes) R am
  obtain ⟨J, quarters⟩ := exists_quarterKernelsImages σ E
  have mass := quarters σ.mass (fun _ => σ.mass_zero) (fun _ => σ.mass_iso) fun _ => σ.mass_cuts
  choose I N ext i n kills under le using fun k : ℤ => f.exists_kernel (y := y ^ factors r) small (σ.between_slice (k * (π / 4)) _ E)
  replace i k := (i k).trans (f.like_slice ..)
  replace n k := (n k).trans (f.like_slice ..)
  obtain ⟨I', li, -, si, ti⟩ := exists_sum J i
  obtain ⟨N', ln, k, sn, tn⟩ := exists_sum J n
  have := (under 0).1; have := (f.under_slice 0 E).1; have := (scale r).one_le_C
  have key {X : ℤ → 𝔸.Mod R} {Y} (s : ∀ μ, Rate.Fast.IsSemi μ → μ Y ≤ ∑ i ∈ J, μ (X i)) (l : ∀ μ, Rate.Fast.IsSemi μ → ∀ k, μ (X k) ≤ μ (quarter σ k E) + μ (I k)) :
      Under A h ((1 + imageCostMassFactor r) * sliceCostConst r) Y E := ⟨by positivity, fun μ m => by
    grw [mul_assoc, ← f.sum_le m mass, s μ m.semi, mul_sum]
    exact sum_le_sum fun k _ => by grw [l μ m.semi, (under k).2 m, one_add_mul]⟩
  refine ⟨I', N', ⟨li, ln, key si fun _ m _ => le_add_of_nonneg_left (m.nonneg _), key sn fun _ m k => m.le₁ (ext k), k _ kills, fun t a => ?_⟩, ?_⟩
  · rw [quarters t (fun _ => a.zero) (fun _ => a.iso) fun _ c => a c.1 (f.like_lo ..) (f.like_lo ..) (f.like_slice ..), ti t a, tn t a, add_comm, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => a (ext k) (n k) (f.like_slice ..) (i k)
  have low : σ.Lowers σ.toSlicing (tw 𝔸 R (y ^ factors r).g).obj (π / 8) := ((f.turns small).mono (by linarith [two_le_pi])).above
  have ranks := sum_ranks_le am.axes y J E
  rw [IsAmple.axes_h] at ranks le
  grw [si _ (isSize_size h).1, ← ranks, mul_sum, mul_sum]
  exact sum_le_sum fun k _ => by grw [le, rank_slice f.sees low (y := mulBy (y ^ factors r)) fun _ => ObjectProperty.hom_ext _ (comp_times _)]

variable (r) in
irreducible_def hodgeCostConstant : ℝ := letI K : ℝ := (factors r + 1) * (reach r + 1)
  max (changeCostConstant r K * ((1 + imageCostMassFactor r) * sliceCostConst r))
    (cost r K * ((scale r).C * (6 * (ghostCostConstant r * (factors r * ((reach r + 1) * cost r (2 * reach r + 1)))))))

theorem exists_hodge {P : Type} (X : Tests.Cox 𝔸 P) (nef : Ω ∈ A.nef) (am : IsAmple A (q + Ω)) (pos : 0 ≤ X.ord Ω) (le : X.ord Ω ≤ X.ord W) (dom : Dom A q W)
    (E : 𝔸.Mod R) : ∃ I N, IsSplit A (q + Ω) q (hodgeCostConstant r) (X.form W) E I N ∧ size (q + Ω) I ≤ hodgeCostConstant r * size q E := by
  obtain ⟨κ, p, e⟩ : ∃ κ > (0 : ℝ), (factors r + 1) * (reach r + 1) * κ = 1 := ⟨_, by positivity, mul_inv_cancel₀ (by positivity)⟩
  have one : (1 : ℝ) ≤ (factors r + 1) * (reach r + 1) := one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  have l : κ ≤ 1 := by nlinarith
  have n := dom.nef
  have small {x y : ℝ} (p : 0 ≤ x) (l : x ≤ y) : Dom A (y • q) (x • W) := (dom.smul p).of_le n l
  have eff {g x} (p : (0 : ℝ) ≤ x) (l : 0 ≤ X.ord g) : 0 ≤ X.ord (x • g) := by simpa using smul_nonneg p l
  have W0 := pos.trans le
  have D0 : 0 ≤ X.ord (W - Ω) := by simpa
  have am' : IsAmple A (q + κ • Ω) := by convert (am.smul p).add (A.nef.smul_mem (sub_nonneg.2 l) n) using 1; module
  have rest : 0 ≤ (reach r + 1) * κ := by positivity
  have dvd : X.form (κ • (W - Ω)) ^ reach r ∣ X.form (((reach r + 1) * κ) • W) := by
    rw [← X.form_smul (eff p.le D0)]
    refine Dvd.intro _ (X.form_sub (eff (by simp) (eff p.le D0)) (sub_nonneg.1 ?_))
    convert add_nonneg (eff p.le W0) (eff (x := reach r * κ) (by positivity) pos) using 1
    simp only [map_smul, map_sub]; module
  obtain ⟨I, N, s, sz⟩ := exists_split (y := X.form (((reach r + 1) * κ) • W)) am' (by
    rw [X.form_g]; exact ((small (x := factors r * ((reach r + 1) * κ)) (y := 1) (by positivity)
      (by linarith)).add (.zero (A.nef.smul_mem p.le nef))).congr) E
  have d₁ : Dom A (((factors r + 1) * (reach r + 1) : ℝ) • (q + κ • Ω)) (q + Ω) := .of_nef am.nef <| by
    convert A.nef.smul_mem (sub_nonneg.2 one) n using 1; linear_combination (norm := module) e • Ω
  have d₂ : Dom A (((factors r + 1) * (reach r + 1) : ℝ) • (q + Ω)) (q + κ • Ω) :=
    .of_le (x := 1) am.nef (.of_nef am'.nef (by convert A.nef.smul_mem (sub_nonneg.2 l) nef using 1; module)) one
  have change {c} {Y : 𝔸.Mod R} (u : Under A (q + κ • Ω) c Y E) := u.change am'.nef am.nef one d₁ d₂
  have like {Y : 𝔸.Mod R} : Like A (q + κ • Ω) (q + κ • Ω) Y E → Like A (q + Ω) q Y E := fun ⟨⟨_, u⟩, k, v⟩ =>
    ⟨⟨_, change u⟩, fun _ d => k (d.mono (by simpa using A.nef.smul_mem p.le nef)), v⟩
  rw [hodgeCostConstant_def]
  refine ⟨I, N, ⟨like s.1, like s.2, (change s.3).mono (le_max_left ..), (change s.4).mono (le_max_left ..), s.kills.of_dvd ?_,
    fun t a => s.test fun _ _ _ e x y z => a e (like x) (like y) (like z)⟩, ?_⟩
  · rw [← X.form_smul (eff rest W0)]
    refine Dvd.intro _ (X.form_sub (eff (by simp) (eff rest W0)) ?_)
    rw [smul_smul, map_smul]; exact smul_le_of_le_one_left W0 (by linarith)
  have := cost_twist_constant_pos r ((factors r + 1) * (reach r + 1)); have := (scale r).one_le_C; have := size_nonneg q E
  grw [size_le am'.nef d₁, sz, ← le_max_right, sum_le_card_nsmul _ _ _ fun k a => sum_le_card_nsmul _ _ (cost r (2 * reach r + 1) * size q E) fun j b =>
    (rankRow_le ((pow_dvd_pow _ (mem_range_succ_iff.1 b)).trans dvd) E _).trans (row_le n ?_ E)]
  · simp [mul_assoc]
  replace a : (k : ℝ) ≤ factors r := mod_cast (mem_range.1 a).le
  replace b : (j : ℝ) ≤ reach r := mod_cast mem_range_succ_iff.1 b
  rw [pow_g, X.form_g, X.form_g]
  exact ((Dom.of_abs (x := j) (y := reach r) n (by simpa using b)).add
    (small (x := j * κ + k * ((reach r + 1) * κ)) (y := reach r + 1) (by positivity) (by nlinarith))).congr

end FormsAsCovers.Summit.Robustness.Hodge
