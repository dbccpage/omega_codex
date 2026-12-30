import Gln.GaussianModel.FormsAsCovers.Sheaf.SequenceRing.Tower
import Gln.GaussianModel.FormsAsCovers.Sheaf.Roof.Defs
import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Growth
import Gln.GaussianModel.AllRanks.Transport.LengthCategory
import Gln.GaussianModel.Ramanujan.LengthCategory.Ultraproduct
import Gln.GaussianModel.QuaternionForms.Length.GaugeConstruction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Sheaf

open GaussianFoundations.Laurent Grand Function Filter Topology FormsAsCovers.Sheaf.Ring CategoryTheory Limits RamanujanBound
open Grand.Transport (modest inside)
open Grand.GradedComplexes (Rees)
open QuaternionForms (Rk Gauge)
open scoped ENNReal

theorem rank_modest {Λ ι : Type} [Ring Λ] [Infinite ι] (ℓ : Gauge Λ) {M N : (modest ℓ ι).FullSubcategory} (f : M ⟶ N) {X : ModuleCat.{0} Λ}
    (e : M.obj ⟶ X) (m : X ⟶ N.obj) [Epi e] [Mono m] (w : e ≫ m = f.hom) : rank f = (Transport.size ℓ X).toReal :=
  let Y : (modest ℓ ι).FullSubcategory := ⟨X, (modest ℓ ι).prop_of_epi e M.2⟩
  have := (modest ℓ ι).ι.epi_of_epi_map (f := ObjectProperty.homMk (Y := Y) e) ‹_›
  have := (modest ℓ ι).ι.mono_of_mono_map (f := ObjectProperty.homMk (X := Y) m) ‹_›
  rank_eq_len (Y := Y) (ObjectProperty.homMk e) (ObjectProperty.homMk m) (ObjectProperty.hom_ext _ w)

theorem Tower.isRank_of {P C : Type*} [Category P] [Preadditive P] [HasFiniteBiproducts P] [Category C] [Abelian C] [SemiLength C] (F : P ⥤ C) [F.Additive] {ρ : Ranks P}
    (h : ∀ ⦃V W : P⦄ (f : V ⟶ W), RamanujanBound.rank (F.map f) = ρ f) : IsRank ρ where
  comp a f b := by simpa only [← h, Functor.map_comp] using (rank_comp_le_right (F.map a) _).trans (rank_comp_le_left (F.map f) (F.map b))
  sum {_ _ V W} f := by
    have := Abelian.hasFiniteBiproducts (C := C)
    simp only [← h, ← rank_biproduct_map]
    refine rank_congr (F.mapBiproduct V) (F.mapBiproduct W) (biproduct.hom_ext _ _ fun j => ?_)
    simp only [Functor.mapBiproduct_hom, Category.assoc]
    erw [biproduct.map_π, biproduct.lift_π, biproduct.lift_π_assoc]
    rw [← F.map_comp, ← F.map_comp, biproduct.map_π]

namespace Tower

variable {I G : Type} [AddCommGroup G] [Module ℚ G] [DecidableEq G] (T : Tower I G)

abbrev term (i : I) : GrMod T.ring (ModuleCat.{0} (Grand.Variety.Values T.K)ᵐᵒᵖ) :=
  GradedComplexes.filtMod T.ring ((Pi.evalRingHom (fun i => (T.Y i).Lim) i).comp (Rees.val T.filt)) (fun a => (T.Y i).Γ (T.deg i a))
    fun a b _ h _ m => by simpa using Rees.val_mem h i _ _ m

abbrev gauge (i : I) : Gauge (Grand.Variety.Values T.K)ᵐᵒᵖ := ENNReal.ofReal (T.size i)⁻¹ • Rk

abbrev Spaces (i : I) := (modest (T.gauge i) (ℕ ⊕ (T.Y i).Amb)).FullSubcategory

omit [DecidableEq G] in
theorem size_eq (i) {M : Type} [AddCommGroup M] [Module (Grand.Variety.Values T.K)ᵐᵒᵖ M] (N : Submodule (Grand.Variety.Values T.K)ᵐᵒᵖ M) :
    Transport.size (T.gauge i) (.of _ N) = .ofReal (T.size i)⁻¹ * Rk N ⊥ := congrArg (ENNReal.ofReal (T.size i)⁻¹ * ·) (Rk.top_bot_subtype N)

abbrev spaces (i : I) : GrMod T.ring (T.Spaces i) := inside _ (T.term i) fun _ =>
  ⟨(T.size_eq i _).trans_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Rk_ne_top _ le_rfl _)), Cardinal.mk_le_of_injective (Sum.inr_injective.comp Subtype.val_injective)⟩

abbrev Γ : GrMod T.ring (BddFamily T.𝒰 T.Spaces) where
  obj a := ⟨fun i => (T.spaces i).obj a, isBdd_of_tendsto ((T.tends_vol a).2.congr fun i =>
    .trans (by simp [div_eq_inv_mul]) (congrArg ENNReal.toReal (T.size_eq i ((T.Y i).Γ (T.deg i a))).symm))⟩
  act a b := .mk' (fun x => BddFamily.homMk fun i => (T.spaces i).act a b x) fun _ _ => BddFamily.hom_ext fun i => map_add ((T.spaces i).act a b) ..
  act_of_ne m n := BddFamily.hom_ext fun i => (T.spaces i).act_of_ne m n
  act_one a := BddFamily.hom_ext fun i => (T.spaces i).act_one a
  act_mul c y m e := BddFamily.hom_ext fun i => (T.spaces i).act_mul c y m e

attribute [local instance] Abelian.hasFiniteBiproducts

theorem rank_spaces (i) {V W : Free T.ring} (f : V ⟶ W) :
    RamanujanBound.rank ((Free.val (T.spaces i)).map f) = (Rk (T.image (fun k j => Rees.val _ (Free.mat f k j)) V.deg i) ⊥).toReal / T.size i := by
  let N := T.image (fun k j => Rees.val _ (Free.mat f k j)) V.deg i
  let e j : (T.term i).obj (V.deg j) ⟶ .of _ N := ModuleCat.ofHom <| (col fun k => Rees.val _ (Free.mat f k j) i).restrict (q := N) fun ξ x =>
    ⟨Pi.single j ξ, fun l _ => by by_cases e : l = j <;> simp [e, x], by ext; simp [Pi.single_apply]⟩
  let m k : .of _ N ⟶ (T.term i).obj (W.deg k) := ModuleCat.ofHom <| (LinearMap.proj k).restrict (p := N) <| by
    rintro _ ⟨ξ, x, rfl⟩
    simpa using sum_mem (t := .univ) (S := (T.Y i).Γ (T.deg i (W.deg k))) fun j _ => by simpa using Rees.val_mem (Free.mat_mem f k j) i _ _ (x j trivial)
  have : Epi (biproduct.desc e) := (ModuleCat.epi_iff_surjective _).2 <| by
    rintro ⟨_, ξ, x, rfl⟩
    refine ⟨∑ j, biproduct.ι (fun j => (T.term i).obj (V.deg j)) j ⟨ξ j, x j trivial⟩, ?_⟩
    refine (map_sum ..).trans ((Finset.sum_congr (g := fun j => e j ⟨ξ j, x j trivial⟩) rfl fun j _ => congr($(biproduct.ι_desc e j) ⟨ξ j, x j trivial⟩)).trans ?_)
    ext; simp [e]
  have : Mono (biproduct.lift m) := (ModuleCat.mono_iff_injective _).2 fun x y h => Subtype.ext <| funext fun k => by
    have e x : biproduct.π (fun k => (T.term i).obj (W.deg k)) k (biproduct.lift m x) = m k x := congr($(biproduct.lift_π m k) x)
    exact congrArg Subtype.val ((e x).symm.trans (h ▸ e y))
  have w : biproduct.desc e ≫ biproduct.lift m = (Free.val (T.term i)).map f := biproduct.hom_ext _ _ fun k => biproduct.hom_ext' _ _ fun j => by
    simp only [Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, biproduct.matrix_π, biproduct.ι_desc]
    exact ModuleCat.hom_ext (LinearMap.ext fun ξ => Subtype.ext (congrArg (Rees.val T.filt · i • ξ.1) (DirectSum.decompose_of_mem_same T.ring (Free.mat_mem f k j)).symm))
  let u : Free.val (T.spaces i) ⋙ ObjectProperty.ι _ ≅ Free.val (T.term i) := Free.valIso (T.spaces i) _
  rw [rank_modest _ _ (u.hom.app V ≫ biproduct.desc e) (biproduct.lift m ≫ u.inv.app W) (by rw [Category.assoc, reassoc_of% w]; exact NatIso.naturality_2 u f), size_eq]
  simp [div_eq_inv_mul, N]

theorem rank_Γ {V W : Free T.ring} (f : V ⟶ W) : RamanujanBound.rank ((Free.val T.Γ).map f) = T.ρ f :=
  tendsto_nhds_unique (BddFamily.tendsto_rank _) <| (T.tends_rank ..).2.congr fun i =>
    let u := Free.valIso T.Γ (BddFamily.eval T.𝒰 T.Spaces i)
    ((rank_congr (u.app V) (u.app W) (u.hom.naturality f).symm).trans (T.rank_spaces i f)).symm

theorem isRank : IsRank T.ρ := isRank_of (Free.val T.Γ) fun _ _ => T.rank_Γ

variable {K E : Type} [OpField K] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] {d : ℕ} (Y : Grand.Variety K E d)

abbrev of (𝒰 : Ultrafilter I) (H : I → Val E → ℝ) (φ : I → E) (p : ∀ i, IsPolytope (H i)) (a : ∀ i, Ring.Absorbs Y (H i))
    (huge : Tendsto (fun i => Y.vol (H i) / Y.vol (H i + Toric.seg (φ i))) 𝒰 (𝓝 0)) : Tower I (ℚ × ℚ) where
  𝒰 := 𝒰
  K := K
  E _ := E
  d := d
  Y _ := Y
  deg i := .mk' (fun q => (q.1 : ℝ) • H i + (q.2 : ℝ) • Toric.seg (φ i)) fun _ _ => by simp only [Prod.fst_add, Prod.snd_add, Rat.cast_add]; module
  H := (1, 0)
  f := (0, 1)
  φ := φ
  deg_f := by simp
  polytope := by simpa
  absorbs := by simpa
  le q := (exists_nat_ge (max (q.1 : ℝ) q.2)).imp fun n l i => by
    simpa using add_le_add (smul_le_smul_of_nonneg_right (le_of_max_le_left l) (a i).nonneg) (smul_le_smul_of_nonneg_right (le_of_max_le_right l) (Toric.seg_nonneg (φ i)))
  huge := by simpa

omit [Algebra ℚ K] in
theorem vol_ratio_le {H : Val E → ℝ} (p : IsPolytope H) (a : Ring.Absorbs Y H) {φ : E} {c : ℝ} (pos : 0 < c) (l : (1 + c) * Y.vol H ≤ Y.vol (H + Toric.seg φ))
    {N : ℕ} (n : 0 < N) : Y.vol H / Y.vol (H + Toric.seg (N • φ)) ≤ (c * N)⁻¹ := by
  have := vol_add_smul_le Y p (Toric.isPolytope_seg (N • φ)) (q := (N : ℚ)⁻¹) (by simp) (Nat.cast_inv_le_one N)
  rw [← Toric.seg_smul (by simp), ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity), Nat.cast_smul_eq_nsmul] at this
  grw [sub_le_self _ a.vol_pos.le] at this
  refine div_le_of_le_mul₀ (by simp) (by positivity) ?_
  rw [mul_inv, mul_assoc, le_inv_mul_iff₀ pos]; push_cast at this; linarith

end Tower

theorem Grows.compare {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {Y : Grand.Variety.Pads K E} {H Q : Val E → ℝ} {e} (h : Grows Y Q e) (ax : Y.Axioms)
    {c : ℕ} (pos : 0 < c) (le : H ≤ c • Q) (unit : ∀ δ > (0 : ℝ), ∃ u ∈ Y.𝒜 (δ • H - (δ / c) • Q), IsUnit u) : Grows Y H fun δ => c * e (δ / c) := fun δ p n => by
  obtain ⟨u, m, hu⟩ := unit δ p
  have l : δ / c ≤ δ := div_le_self p.le (mod_cast pos)
  filter_upwards [(h (δ / c) (by positivity) (n * c)).filter_mono (Y.sections_mono (a := n • H) (by rw [mul_smul]; gcongr))]
    with N ⟨μ, one, R, ⟨σ, y, hσ, small, all⟩, few⟩
  refine ⟨μ, one, Pigeon.raise (R.weaken l) (by linarith) (Nat.le_mul_of_pos_left _ pos), ⟨σ * u, y, hσ.mul hu, small.trans l, fun s k => ?_⟩,
    le_trans (Grand.Variety.excess_mono ?_ le_rfl le_rfl) (few.trans l)⟩
  · obtain ⟨b, i, dvd⟩ := all s k
    exact ⟨b * Grand.Variety.od u, by simpa using! Y.mul_mem i (ax.move_mem GaussianFoundations.TestsBoundedBy.odd m), by simpa [sub_mul, mul_assoc] using dvd.mul_right (Grand.Variety.od u)⟩
  · have := one_add_mul_le_pow (a := (n + 1 : ℝ)) (by linarith) c
    have c1 : (1 : ℝ) ≤ c := mod_cast pos
    rw [pow_mul]; gcongr
    rw [show (n + 2 : ℝ) = 1 + (n + 1) by ring]; push_cast; linarith

end FormsAsCovers.Sheaf
