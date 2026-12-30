import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickAlongDivisor.TwistColimit
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickAlongDivisor.Socle
import Gln.GaussianModel.FormsAsCovers.NearClass.Thick.Main
import Gln.GaussianModel.FormsAsCovers.NearClass.InverseImage.Amplitude

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Language.True
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Filter Topology FormsAsCovers.Tests FormsAsCovers.Tests.Mods Finset Infinity.Thickness
open RamanujanBound.Descent (tri_cone)
open FormsAsCovers.Near (ThickOn)
open scoped ENNReal

variable {G B S P R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  [Ring R] [BigLength R]

variable (𝔸) in
def tot (f : G → ℤ → ℝ≥0∞) (a : G) : ℝ≥0∞ := ∑ n ∈ range (r + 1), ∑' j, f (n • 𝔸.h + a) j

theorem tot_le {f g a b} (h : ∀ c j, f (c + a) j ≤ g (c + b) j) : tot 𝔸 f a ≤ tot 𝔸 g b := sum_le_sum fun _ _ => ENNReal.tsum_le_tsum (h _)

theorem tot_iSup {u : ℕ → G → ℤ → ℝ≥0∞} (m : Monotone u) (a) : tot 𝔸 (fun a j => ⨆ n, u n a j) a = ⨆ n, tot 𝔸 (u n) a := by
  refine .trans (sum_congr rfl fun k _ => ?_) (ENNReal.finsetSum_iSup_of_monotone fun _ _ _ l => ENNReal.tsum_le_tsum (m l _))
  simp only [ENNReal.tsum_eq_iSup_sum]
  exact (iSup_congr fun _ => ENNReal.finsetSum_iSup_of_monotone fun j _ _ l => m l (k • 𝔸.h + a) j).trans iSup_comm

theorem homologyLength_restriction (y : Form 𝒜) (E : 𝔸.Mod R) (a j) : (res y E).obj.hl a j + hrank (E.obj.times y.cen y.g) a j + hrank (E.obj.times y.cen y.g) a (j + 1) =
    E.obj.hl (a + y.g) j + E.obj.hl a (j + 1) := by
  obtain ⟨d, t⟩ := tri_cone (E.obj.times y.cen y.g)
  have s := Pretriangulated.rot_of_distTriang _ t
  rw [← cohomologyLength_twist₂, ← cohomologyLength_shift₂, cohomologyLength_eq_hrank_add (tri_cone (E.obj.times y.cen y.g))]
  erw [cohomologyLength_eq_hrank_add (isTri_of_mem s), cohomologyLength_eq_hrank_add (isTri_of_mem (Pretriangulated.rot_of_distTriang _ s)), hrank_neg, hrank_shift]
  show hrank (RamanujanBound.Descent.toCone (E.obj.times y.cen y.g)) a j + hrank d a j + _ + _ = _ + (hrank d a j + hrank (E.obj.times y.cen y.g) a (j + 1))
  ring

theorem tot_res (y : Form 𝒜) (E : 𝔸.Mod R) (a) :
    tot 𝔸 (res y E).obj.hl a + 2 * tot 𝔸 (hrank (E.obj.times y.cen y.g)) a = tot 𝔸 E.obj.hl (a + y.g) + tot 𝔸 E.obj.hl a := by
  have shift (f : ℤ → ℝ≥0∞) : ∑' j, f (j + 1) = ∑' j, f j := (Equiv.addRight 1).tsum_eq f
  simp only [two_mul, tot, ← sum_add_distrib, ← add_assoc]
  exact sum_congr rfl fun n _ => by simpa only [ENNReal.tsum_add, shift] using tsum_congr (L := .unconditional ℤ) (homologyLength_restriction y E (n • 𝔸.h + a))

theorem tendsto_neg_lag_nhdsGT_zero : Tendsto (-lag ·) atTop (𝓝[>] 0) := by
  simpa only [lag, neg_neg, Function.comp_def] using tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)

variable [NeZero r] [Module ℝ G] [Algebra ℚ R] (K : Cox 𝔸 P) {γ : G} (pos : 0 ≤ K.ord γ)

include K in
theorem total_homologyLength_eq_norm (E : 𝔸.Mod R) (a) : tot 𝔸 E.obj.hl a = .ofReal ‖(tw a).obj E‖ := by
  obtain ⟨N, z⟩ := Near.Inverse.exists_cohomology_amplitude K.toAmple ((tw a).obj E)
  rw [FinPart.norm_def, ENNReal.ofReal_toReal ((tw a).obj E).2.ne, esize_eq N fun j l _ _ => z _ j l]
  exact sum_congr rfl fun _ _ => tsum_congr fun _ => (cohomologyLength_twist₂ ..).symm

theorem esize_almost (E : 𝔸.Mod R) : esize ((derive 𝔸 𝔸 (almost R K pos)).obj E.obj) ≤ .ofReal (2 ^ Cox.const r 0 * ‖E‖) := by
  obtain ⟨N, z⟩ := Near.Inverse.exists_cohomology_amplitude K.toAmple E
  obtain ⟨u, mono, eq, le, -⟩ := exists_ranks K pos E.obj
  rw [esize_eq N fun j l _ _ => (eq ..).trans (ENNReal.iSup_eq_zero.2 fun n => nonpos_iff_eq_zero.1 ((le ..).2.trans_eq (z _ j l)))]
  refine (le_of_eq (by simp only [tot, eq, add_zero])).trans ((tot_iSup (𝔸 := 𝔸) mono 0).trans_le (iSup_le fun n => ?_))
  have small (g : G) : ∀ᶠ m in atTop, (1 : ℝ) • 𝔸.h + lag m • g ∈ K.nef := by
    obtain ⟨c, k⟩ := K.absorbs g
    filter_upwards [((tendsto_neg_lag_nhdsGT_zero.mono_right nhdsWithin_le_nhds).mul_const c).eventually_le_const (u := 1) (by simp)] with m l
    convert add_mem (K.nef.smul_mem (neg_nonneg.2 (lag_lt_zero m).le) k) (K.nef.smul_mem (sub_nonneg.2 l) K.mem) using 1; module
  obtain ⟨m, l, p, q⟩ := ((eventually_ge_atTop n).and ((small γ).and (small (-γ)))).exists
  rw [smul_neg, ← sub_eq_add_neg] at q
  exact (tot_le (g := E.obj.hl) (b := lag m • γ) fun c j => by rw [add_zero]; exact (mono l c j).trans (le ..).2).trans ((total_homologyLength_eq_norm K E _).trans_le
    (ENNReal.ofReal_le_ofReal (by simpa only [mul_one] using K.mass_twist (n₀ := 0) (M := E) le_rfl p q (.refl _))))

instance : KeepsFin (derive 𝔸 𝔸 (almost R K pos)) := ⟨fun h => (esize_almost K pos ⟨_, h⟩).trans_lt ENNReal.ofReal_lt_top⟩

variable (R) in
abbrev along : 𝔸.Mod R ⥤ 𝔸.Mod R := FinPart.map (derive 𝔸 𝔸 (almost R K pos))

theorem norm_along (E : 𝔸.Mod R) : ‖(along R K pos).obj E‖ ≤ 2 ^ Cox.const r 0 * ‖E‖ :=
  ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) E.norm_nonneg) (esize_almost K pos E)

theorem thick_along (E : 𝔸.Mod R) : ThickOn K γ ((along R K pos).obj E) := by
  obtain ⟨u, mono, eq, -, big⟩ := exists_ranks K pos E.obj
  rw [show (derive 𝔸 𝔸 (almost R K pos)).obj E.obj = ((along R K pos).obj E).obj from rfl] at eq big
  generalize (along R K pos).obj E = F at *
  obtain ⟨c, c0, le⟩ := exists_twist_le (R := R) K.toAmple γ
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (FinPart.norm_nonneg _), fun η p => ?_⟩
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt p (c * 3)
  have bdd : BddAbove ((fun s : ℝ => ‖(tw (s • γ)).obj F‖) '' .Ioo 0 1) := ⟨c * ‖F‖, Set.forall_mem_image.2 fun s m => le s ((abs_of_pos m.1).trans_le m.2.le) F⟩
  obtain ⟨_, ⟨s, m, rfl⟩, top⟩ := exists_lt_of_lt_csSup ((Set.nonempty_Ioo.2 one_pos).image fun s : ℝ => ‖(tw (s • γ)).obj F‖) (sub_lt_self _ p)
  have sup := tot_iSup (𝔸 := 𝔸) mono (s • γ)
  simp only [← eq] at sup
  obtain ⟨n, near⟩ := lt_iSup_iff.1 ((ENNReal.lt_add_right (a := .ofReal ‖(tw (s • γ)).obj F‖) (by simp) (ENNReal.ofReal_pos.2 p).ne').trans_eq
    ((congrArg (· + _) ((total_homologyLength_eq_norm K F _).symm.trans sup)).trans (ENNReal.iSup_add _)))
  filter_upwards [big n, Ioo_mem_nhdsGT m.1] with δ big d
  have m' : s - δ ∈ Set.Ioo 0 1 := ⟨sub_pos.2 d.2, by linarith [m.2, d.1]⟩
  have e : (s - δ) • γ + δ • γ = s • γ := by module
  have k := tot_res (K.form (δ • γ)) F ((s - δ) • γ)
  rw [total_homologyLength_eq_norm K (res _ F), total_homologyLength_eq_norm K F, total_homologyLength_eq_norm K F] at k
  rw [show (s - δ) • γ + (K.form (δ • γ)).g = _ from e] at k
  have l : ENNReal.ofReal (‖(tw ((s - δ) • γ)).obj (res (K.form (δ • γ)) F)‖ + 2 * (‖(tw (s • γ)).obj F‖ - ε)) ≤ _ := le_trans (ENNReal.ofReal_add_le.trans <|
    add_le_add le_rfl <| (ENNReal.ofReal_mul zero_le_two).trans_le <| mul_le_mul' (ENNReal.ofReal_ofNat 2).le <| (ENNReal.ofReal_sub _ p.le).trans_le <|
      (tsub_le_iff_right.2 near.le).trans <| 
        tot_le (g := hrank (F.obj.times (K.form (δ • γ)).cen (δ • γ))) (b := (s - δ) • γ) fun a j => by rw [← e, ← add_assoc]; exact big _ j) k.le
  rw [← ENNReal.ofReal_add (FinPart.norm_nonneg _) (FinPart.norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (FinPart.norm_nonneg _) (FinPart.norm_nonneg _))] at l
  have back := le (-(s - δ)) (by rw [abs_neg, abs_of_pos m'.1]; exact m'.2.le) ((tw ((s - δ) • γ)).obj (res (K.form (δ • γ)) F))
  rw [FinPart.isNorm.iso (twAdd _ rfl ≪≫ twZero _ (by module))] at back
  have := le_csSup bdd ⟨_, m', rfl⟩
  dsimp only at this top
  linear_combination back + c * (l + this + top.le) + small

theorem hl_along_le_and_le_iSup_hrank {E : 𝔸.Mod R} (h : ThickOn K γ E) (a j) : ((along R K pos).obj E).obj.hl a j ≤ E.obj.hl a j ∧
    E.obj.hl a j ≤ ⨆ n, hrank (E.obj.times (K.form (-lag n • γ)).cen (-lag n • γ)) (a + lag n • γ) j := by
  obtain ⟨u, mono, eq, le, -⟩ := exists_ranks K pos E.obj
  obtain ⟨c, -, bound⟩ := exists_twist_le (R := R) K.toAmple γ
  have zero (j) : Tendsto (fun n => (res (K.form (-lag n • γ)) E).obj.hl (a + lag n • γ) j) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff fun _ => cohomologyLength_ne_top₂ (res _ E).2 _ _).1 <| squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n => by
      grw [hl_toReal_le_norm_twist, ← FinPart.isNorm.iso (twAdd _ rfl), bound _ (by rw [abs_of_neg (lag_lt_zero n), lag, neg_neg]; exact inv_le_one_of_one_le₀ (by simp)), ← norm_res_tw])
      (g := fun n => c * ‖res (K.form (-lag n • γ)) ((tw a).obj E)‖) (mul_zero c ▸ (Tendsto.comp (Thick.twist K.toAmple h a) tendsto_neg_lag_nhdsGT_zero).const_mul c)
  have lim := tendsto_atTop_iSup (f := (u · a j)) fun _ _ l => mono l a j
  have e (n) : ((𝔸.twist R (-lag n • γ)).obj E.obj).hl (a + lag n • γ) j = E.obj.hl a j := by simp
  have t (n) := tri_cone (E.obj.times (K.form (-lag n • γ)).cen (-lag n • γ))
  refine ⟨(eq a j).trans_le ((le_of_tendsto_of_tendsto' lim ((zero (j + -1)).add_const _) fun n => (le ..).2.trans ?_).trans_eq (zero_add _)),
    (ge_of_tendsto' ((zero j).const_add _) fun n => ?_).trans_eq (add_zero _)⟩
  · rw [← e n, ← cohomologyLength_shift₂]; exact cohomologyLength_le_add (t n).isExt.inv ..
  · rw [← e n, cohomologyLength_eq_hrank_add (t n)]; exact add_le_add (le_iSup_of_le n le_rfl) (hrank_le_tgt ..)

theorem along_iso {E : 𝔸.Mod R} (h : ThickOn K γ E) : Nonempty ((along R K pos).obj E ≅ E) := by
  obtain ⟨f, big⟩ := exists_onto K pos E.obj
  obtain ⟨X, p, s⟩ := IsTri.cocone f
  obtain ⟨g, t⟩ := s.rot
  have le (a j) := (hl_along_le_and_le_iSup_hrank K pos h a j).2.trans (iSup_le (big · a j))
  have ne (a j) := ne_top_of_le_ne_top (cohomologyLength_ne_top₂ E.2 a j) (hrank_le_tgt f a j)
  have ker (a j) : hrank p a j ≤ 0 := ENNReal.le_of_add_le_add_right (ne a j)
    (by rw [← cohomologyLength_eq_hrank_add s, zero_add]; exact (hl_along_le_and_le_iSup_hrank K pos h a j).1.trans (le a j))
  obtain ⟨w, m⟩ := id s
  have m₁ := Pretriangulated.rot_of_distTriang _ m
  have coker (a j) : hrank w a j ≤ 0 := ENNReal.le_of_add_le_add_left (ne a j) ((cohomologyLength_eq_hrank_add (isTri_of_mem m₁) a j).ge.trans ((le a j).trans le_self_add))
  have := t.isIso_left.2 <| Axes.Large.isZero_iff.2 fun a j => nonpos_iff_eq_zero.1 <|
    (cohomologyLength_eq_hrank_add (isTri_of_mem (Pretriangulated.rot_of_distTriang _ m₁)) a j).trans_le <|
      add_nonpos (coker a j) (((hrank_neg ..).trans (hrank_shift ..)).trans_le (ker ..))
  exact ⟨ObjectProperty.isoMk _ (asIso f)⟩

end FormsAsCovers.Language.True
