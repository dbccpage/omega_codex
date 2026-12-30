import Gln.GaussianModel.RankTwo.Points.Balance.Exponents
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SmithForm

noncomputable section
namespace RankTwoForms.Heights.Exponents
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Planes Filter Topology ValuedField Points Balance

variable {ι κ α : Type} [Finite ι] [Finite κ]

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y Z : K.Mod ι}

theorem tendsto_len_truncate (w : Y ≲ Z) : Tendsto (fun s => len Y (Y ⊓ ball (-s) ⊔ Z)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le (len_nonneg ..), fun ε e => ?_⟩
  obtain ⟨t, p, l⟩ := w.exists_pos
  obtain ⟨A, -, small, s, h⟩ := exists_within_near (Y := Y) (M := ball 0 ⊔ sub (core Y)) (by simp) (le_core_iff.2 le_sup_right) (div_pos e p)
  filter_upwards [eventually_ge_atTop s] with r big
  have : sub A ⊓ Y ≤ Y ⊓ ball (-r) ⊔ Z := by
    grw [← big, ← le_core_iff.1 w.core_le, inf_sup_assoc_of_le _ (le_core_iff.1 le_rfl), inf_comm]
    simpa using twist_le_iff.1 h
  have k := len_twist_eq_freeRk (Y ⊔ sub A) p.le
  rw [Hom.map_sup, twist_sub, len_sup_of_le le_sup_right, ← len_inf', sup_inf_assoc_of_le _ (twist_le Y p.le)] at k
  refine (len_mono_right Y (sup_le (le_sup_of_le_right l) this)).trans_lt (k.trans_lt ((lt_div_iff₀' p).1 (small.trans_le' ?_)))
  simp only [freeRk, exc, Hom.map_sup span, span_sub]; gcongr; exact le_core_iff.2 le_sup_right

theorem abs_len_ball_sub_le {t} (p : 0 ≤ t) (l : ball t ≤ Z) (i : Z ≤ ball 0) (A B) :
    |len (ball 0) (Z ⊔ sub A) - len (ball 0) (Z ⊔ sub B)| ≤ t * dist A B := by
  have h (A B) : len (ball 0) (Z ⊔ sub A) - len (ball 0) (Z ⊔ sub B) ≤ t * dist B A := by
    grw [← len_inf' _ (Z ⊔ sub B), sup_inf_assoc_of_le _ i, ← lat, len_triangle _ (Z ⊔ lat B) _, add_sub_cancel_left, sup_comm, len_sup_of_le le_sup_left,
      len_le_of_sub_le p (le_sup_of_le_left (by grw [lat_le_ball]; simpa)) le_sup_right, span_lat, excess_le_dist₂]
  exact abs_sub_le_iff.2 ⟨dist_comm A B ▸ h .., h ..⟩

end

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W)

structure Planar (g : F.Pt → ℝ) : Prop where
  isPlanar : F.IsPlanar g
  measurable : Measurable g
  bdd : Bdd g

def Even (A : F.Pt → F.K.Mod ι) : Prop := ∀ ⦃Y Z⦄, Y ≲ Z → Planar F fun z => len Y (Z ⊔ A z)

variable {F} {f g : F.Pt → ℝ} {A : F.Pt → F.K.Mod ι}

theorem Planar.const (c) : Planar F fun _ => c := ⟨⟨_, measurable_const, .const c, by simp⟩, measurable_const, .const c⟩

theorem Planar.sub (h : Planar F f) (k : Planar F g) {d : F.Pt → ℝ} (e : ∀ z, f z = g z + d z) : Planar F d := by
  obtain ⟨⟨φ, _, _, a⟩, _, _⟩ := h; obtain ⟨⟨ψ, _, _, b⟩, _, _⟩ := k
  obtain rfl : d = fun z => f z - g z := by simp [e]
  refine ⟨⟨fun Λ => φ Λ - ψ Λ, by fun_prop, by fun_prop, le_antisymm (le_trans ?_ (add_nonpos a.le b.le)) (F.w.nonneg fun _ => abs_nonneg _)⟩,
    by fun_prop, by fun_prop⟩
  rw [← Weight.map_add]; exact F.w.mono fun z => by grind

theorem Planar.lim {Y Z : F.K.Mod ι} {f : ℝ → F.Pt → ℝ} (w : Y ≲ Z) (h : ∀ s ≥ 0, Planar F (f s))
    (t : ∀ z, Tendsto (f · z) atTop (𝓝 (len Y (Z ⊔ A z)))) : Planar F fun z => len Y (Z ⊔ A z) :=
  have b : Bdd fun z => len Y (Z ⊔ A z) := .of_mem fun _ => ⟨len_nonneg .., len_mono_right _ le_sup_left w⟩
  have h (n : ℕ) := h n n.cast_nonneg; have t (z) := (t z).comp tendsto_natCast_atTop_atTop
  ⟨.of_tendsto (h · |>.1) (h · |>.2) (h · |>.3) b t, measurable_of_tendsto_metrizable (h · |>.2) (tendsto_pi_nhds.2 t), b⟩

namespace Even

theorem of_full {A : F.Pt → F.K.Sub ι} (h : ∀ t > 0, ∀ Z, ball t ≤ Z → Z ≤ ball 0 → Planar F fun z => len (ball 0) (Z ⊔ sub (A z))) :
    Even F fun z => sub (A z) := by
  have full {s Z} (w : ball 0 ≲ Z) (l : Z ≤ ball s) : Planar F fun z => len (ball s) (Z ⊔ sub (A z)) := by
    obtain ⟨t, p, k⟩ := Within.exists_pos (show ball 0 ≲ twist (-s) Z by within)
    convert h t p (twist (-s) Z) (by simpa using k) (by simpa [twist_le_iff]) using 2
    rw [← len_twist (-s) _ _]; simp
  have bounded {Y Z} (w : ball 0 ≲ Z) (y : Y ≲ ball 0) (z : Z ≲ ball 0) : Planar F fun z => len Y (Z ⊔ sub (A z)) := by
    obtain ⟨s, l⟩ : Y ⊔ Z ≲ ball 0 := by within
    rw [twist_le_iff, twist_ball] at l
    exact (full w (le_sup_right.trans l)).sub (full (by within) l) fun _ => by rw [sup_assoc]; exact len_eq_of_le_left (le_sup_left.trans l) _
  have large {Y Z} (w : ball 0 ≲ Z) (y : Y ≲ ball 0) : Planar F fun z => len Y (Z ⊔ sub (A z)) := by
    refine .lim (y.trans w) (fun s _ => bounded (Z := Z ⊓ ball (-s)) (by within) y (by within)) fun z => ?_
    have e (s) := len_eq_of_le_right Y (sup_le_sup_right (inf_le_left (a := Z) (b := ball (-s))) (sub (A z)))
    simp only [e]
    refine (tendsto_const_nhds.add (squeeze_zero' (.of_forall fun _ => len_nonneg ..) ?_
      (tendsto_len_truncate (Y := Z ⊓ (Y ⊔ sub (A z))) (Z := Z ⊓ ball (-0) ⊔ sub (A z)) (by within)))).trans_eq (by rw [add_zero])
    filter_upwards [eventually_ge_atTop 0] with s l
    have := ball_le_ball (K := F.K) (ι := ι) (neg_le_neg l)
    rw [← len_sup_of_le (Y := Z ⊓ _) (W := sub (A z)) (by order), sup_comm (Z ⊓ (Y ⊔ _)), ← sup_inf_assoc_of_le _ le_sup_right]
    exact len_mono (by order) (by order)
  intro Y Z w
  refine .lim (f := fun s z => len (Y ⊓ ball (-s)) (Z ⊔ sub (A z))) w (fun s _ => .lim (by within)
    (fun t _ => large (Y := Y ⊓ ball (-s)) (Z := Z ⊔ ball t) (by within) (by within)) fun z => ?_) fun z => ?_
  · simpa only [sup_right_comm _ (sub _)] using tendsto_len_sup_ball (Y ⊓ ball (-s)) (Z ⊔ sub (A z))
  · refine Tendsto.congr (fun s => ?_) (((tendsto_len_truncate (Y := Y) (Z := Z ⊔ sub (A z)) (by within)).const_sub _).trans_eq (congrArg 𝓝 (sub_zero _)))
    linarith [len_eq_of_le_left (inf_le_left (a := Y) (b := ball (-s))) (Z ⊔ sub (A z))]

theorem iff_inf : Even F A ↔ ∀ ⦃Y Z⦄, Y ≲ Z → Planar F fun z => len (Y ⊓ A z) Z := by
  refine ⟨fun h Y Z w => (Planar.const (len Y Z)).sub (h (Y := Y) (Z := Z ⊓ Y) (by within)) fun z => ?_,
    fun h Y Z w => (Planar.const (len Y Z)).sub (h (Y := Y ⊔ Z) (Z := Z) (by within)) fun z => ?_⟩
  · rw [← len_inf' Y Z, ← len_split (A z) inf_le_right, len_inf_of_le inf_le_left, add_comm]
  · rw [← len_sup Y Z, ← len_split (A z) le_sup_right, len_sup_of_le le_sup_left]

theorem inf (h : Even F A) (R) : Even F fun z => R ⊓ A z := iff_inf.2 fun Y Z w => by simpa only [inf_assoc] using iff_inf.1 h (Y := Y ⊓ R) (by within)

theorem map (h : Even F A) (f : Mat ι κ) : Even F fun z => (A z).map f := iff_inf.2 fun Y Z w => by
  convert iff_inf.1 h (w.comap f) using 2
  rw [inf_comm, inf_comm (Y.comap f), ← len_map _ _ _ (by rw [map_inf_comap]; within), map_inf_comap]

theorem comap (h : Even F A) (f : Mat κ ι) : Even F fun z => (A z).comap f := fun Y Z w => by
  convert h (w.map f) using 2 with z
  rw [len_map _ _ _ ((w.map f).trans_le le_sup_left)]; congr 1
  refine le_antisymm (sup_le (map_le_iff.1 le_sup_left) (by dsimp only; gcongr; exact le_sup_right)) fun x m => ?_
  obtain ⟨_, ⟨y, i, rfl⟩, a, k, e⟩ := Lin.Sub.mem_sup.1 (Lin.Sub.mem_comap.1 m)
  exact Lin.Sub.mem_sup.2 ⟨y, i, x - y, by simpa [← e], by simp⟩

end Even

variable [Grid.HasModels F] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {f : SitedFieldEmbedding S.const.lin F.K}

theorem even_block (h : F.FiniteDegrees R f) [Finite α] (p : α → Equiv.Perm Site) (m : α → Member) :
    Even F fun z => sub (blockOf (F.value Y.toRules z) p m) := .of_full fun t pos Z lo hi => by
  have := Fintype.ofFinite α
  have i (m) : HasLim (F.value Y.toRules · m) := .of_on Y.countable fun _ => F.on_member ..
  have : HasLim fun z => blockOf (F.value Y.toRules z) p m := by unfold blockOf; infer_instance
  have level {G : Component.Grids F.K F.w} (h : ∀ s, ∃ b, G.RowBound ((F.sample R f).plain s) b) :
      Level G fun z => len (ball 0) (Z ⊔ sub (blockOf (F.value Y.toRules z) p m)) := by
    refine FiniteDeg.level (FiniteDeg.sigma (A := fun a z => perm (p a) (F.value Y.toRules z (m a))) fun a => ?_) hi (by within) .rfl
    obtain ⟨b, h⟩ := h {m a}
    refine finiteDeg_of_rowBound (b := b) ?_
    convert h
    simp only [Sample.plain, Multiset.map_singleton, Multiset.prod_singleton]
    exact (sample_eq_iff.2 ⟨p a, by simp, by simp⟩).symm
  have b : Bdd fun z => len (ball 0) (Z ⊔ sub (blockOf (F.value Y.toRules z) p m)) := .of_mem fun _ => ⟨len_nonneg .., len_mono_right _ (le_sup_left (a := Z))⟩
  refine ⟨F.isPlanar_of_level b ⟨fun z z' t d => by simp only [(Prod.mk.inj (F.data_eq_of_tendsto Y.toRules t d)).2], fun ε q => ?_⟩
    (level (h · |>.1)) (level (h · |>.2)), ?_, b⟩
  · have c (m : Member) : Continuous fun u => m * .translate u :=
      continuous_induced_rng.2 ((continuous_const_mul m.g).prodMk (continuous_pi fun i => continuous_const (y := m.leg i * 1)))
    have near (a : α) : ∀ᶠ u in 𝓝 1, ∀ z, dist (F.value Y.toRules z (m a)) (F.value Y.toRules z (m a * .translate u)) < ε / t / (Fintype.card α + 1) :=
      ((c (m a)).tendsto' 1 (m a) (by simp)).eventually (Metric.equicontinuousAt_iff_right.1 (F.equicontinuous_value _ (m a)) _ (by positivity))
    filter_upwards [eventually_all.2 near] with u k z
    grw [abs_len_ball_sub_le pos.le lo hi, dist_comm]
    simp only [blockOf, dist_sigma, Emb.dist_eq, F.value_translate]
    grw [Finset.sum_le_card_nsmul _ _ _ fun a _ => (k a z).le, nsmul_eq_mul, Finset.card_univ]; field_simp; linarith
  obtain ⟨C, e⟩ := exists_image Z
  replace e : (lat C).map .snd = Z := by
    rw [← inf_of_le_left hi, ← e, Lin.Sub.relImage, ← map_inf_comap, lat, ← ball_prod]; congr 1; ext; simp [-ball_prod]; tauto
  have d := ValuedLimit.Definable.block (A := F.value Y.toRules) (fun m => F.definable_value _ m) p m
  have k (B) : len (ball 0) (Z ⊔ sub B) = len (ball 0 : F.K.Mod (Σ _ : α, Unit)) (ball t) - t * test t (.pull (.inl ∘ .inr) + .snd) (C.prod B) := by
    have : (lat (C.prod B)).map (.pull (.inl ∘ .inr) + .snd) = Z ⊔ lat B := by
      rw [← e, lat_prod]; ext x
      refine ⟨fun ⟨y, h, e⟩ => Lin.Sub.mem_sup.2 ⟨_, ⟨_, h.1, rfl⟩, _, h.2, ?_⟩, fun h => ?_⟩
      · simpa [funext_iff] using e
      obtain ⟨_, ⟨a, i, rfl⟩, b, k, rfl⟩ := Lin.Sub.mem_sup.1 h
      exact ⟨Sum.elim a b, by simpa using ⟨i, k⟩, by simp [funext_iff]⟩
    rw [test, mul_div_cancel₀ _ pos.ne', this, ← len_inf', sup_inf_assoc_of_le _ hi, eq_sub_iff_add_eq]
    exact len_add (le_sup_of_le_left lo) (sup_le hi (lat_le_ball _)) (by within)
  simpa only [k] using ((((ValuedLimit.Definable.const C).prod d).measurable_test _).const_mul t).const_sub _

theorem even_formula (h : F.FiniteDegrees R f) [Finite α] (p : α → Equiv.Perm Site) (m : α → Member) (C : F.K.Sub (_ ⊕ ι)) :
    Even F fun z => sub (C.relImage (blockOf (F.value Y.toRules z) p m)) := by
  simpa [Lin.Sub.relImage, inf_comm] using (((even_block h p m).comap .fst).inf (sub C)).map .snd

end RankTwoForms.Heights.Exponents
