import Gln.GaussianModel.QuaternionForms.Length.Level.Additivity
import Gln.GaussianModel.QuaternionForms.Length.Packing.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function MulOpposite Filter Topology Submodule Levels
open scoped ENNReal Pointwise

variable {E M N ι : Type} [VField E] [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] [AddCommGroup N] [Module (𝒪 E)ᵐᵒᵖ N]
  {X X' Y Y' Z : Submodule (𝒪 E)ᵐᵒᵖ M} {x : M} {a b c e : 𝒪 E} {s t : ℝ} {α : Type*} (f : M →ₗ[(𝒪 E)ᵐᵒᵖ] N)

namespace Levels
variable {I J : RIdeal (𝒪 E)} {n : ℕ}

def pw (n : ℕ) (I : RIdeal (𝒪 E)) : Submodule (𝒪 E)ᵐᵒᵖ (Fin n → 𝒪 E) := .pi .univ fun _ => I

@[simp] theorem mem_piIdeal {x} : x ∈ pw n I ↔ ∀ i, x i ∈ I := by simp [pw]
theorem piIdeal_top : pw n (⊤ : RIdeal (𝒪 E)) = ⊤ := by ext; simp
theorem piIdeal_mono (h : I ≤ J) : pw n I ≤ pw n J := Submodule.pi_mono fun _ _ => h
theorem piIdeal_inf : pw n I ⊓ pw n J = pw n (I ⊓ J) := by ext; simp [forall_and]
theorem piIdeal_sup : pw n I ⊔ pw n J = pw n (I ⊔ J) := by simp only [pw, ← iSup_map_single, Submodule.map_sup, iSup_sup_eq]
theorem mulUniformizer_power : mulϖ s (pw n I) = pw n (mulϖ s I) := by simp only [pw, ← iSup_map_single, mulϖ_iSup, map_mulϖ]
theorem gauge_piIdeal (G : Gauge (𝒪 E)ᵐᵒᵖ) : G (pw n I) (pw n J) = n * G I J := by simp [pw]
theorem mem_piIdeal_img {x} : x ∈ pw n (img a) ↔ ∃ y : Fin n → 𝒪 E, a • y = x := by simp [mem_img, Dvd.dvd, Classical.skolem, funext_iff, eq_comm]

theorem exists_diag [Countable α] (f : α → Module.End (𝒪 E)ᵐᵒᵖ (Fin n → 𝒪 E)) :
    ∃ S : Module.End (𝒪 E)ᵐᵒᵖ (Fin n → 𝒪 E), Involutive S ∧ ∀ k, ∃ a : 𝒪 E, ∀ x, S (f k (S x)) = a • x := by
  choose m e using fun k => Mx.exists_lin (f k)
  obtain ⟨S, a, i, h⟩ := Mx.exists_scalar (𝒪.ofConst E) m
  refine ⟨Mx.lin (S.map (𝒪.ofConst E)), fun x => by simp [← Matrix.map_mul, i], fun k => ⟨a k, fun x => funext fun j => ?_⟩⟩
  simp only [e, Mx.lin_apply, Matrix.mulVec_mulVec, ← mul_assoc, h, Matrix.mulVec_diagonal]; rfl

theorem exists_surjective_comap_eq_piIdeal {X Y : Submodule (𝒪 E)ᵐᵒᵖ (Fin n → 𝒪 E)} (g : X.FG) (h : Y.FG) :
    ∃ S : Module.End (𝒪 E)ᵐᵒᵖ (Fin n → 𝒪 E), Surjective S ∧ (∃ a, X.comap S = pw n (img a)) ∧ ∃ b, Y.comap S = pw n (img b) := by
  obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (Mx.exists_eq_img g) (Mx.exists_eq_img h)
  obtain ⟨S, i, h⟩ := exists_diag ![Mx.lin x, Mx.lin y]
  have k j : ∃ a, (![Mx.lin x, Mx.lin y] j).range.comap S = pw n (img a) := (h j).imp fun a e => by
    ext z; simp only [mem_piIdeal_img, ← e, i.eq_iff]; exact i.surjective.exists
  exact ⟨S, i.surjective, k 0, k 1⟩

theorem exists_onto (g : X.FG) : ∃ (n : ℕ) (f : (Fin n → 𝒪 E) →ₗ[(𝒪 E)ᵐᵒᵖ] M), Submodule.map f ⊤ = X := by
  obtain ⟨n, f, e⟩ := (fg_iff_exists_fin_linearMap _ _).1 g
  exact ⟨n, f ∘ₗ (LinearEquiv.piCongrRight fun _ => opLinearEquiv _).toLinearMap, by simpa⟩

theorem exists_presentation [Module.FinitePresentation (𝒪 E)ᵐᵒᵖ M] (g : X.FG) :
    ∃ (n : ℕ) (f : (Fin n → 𝒪 E) →ₗ[(𝒪 E)ᵐᵒᵖ] M), Surjective f ∧ (∃ a, X.comap f = pw n (img a)) ∧ ∃ b, f.ker = pw n (img b) := by
  obtain ⟨n, f, e⟩ := exists_onto (Module.Finite.fg_top (R := (𝒪 E)ᵐᵒᵖ) (M := M))
  obtain ⟨S, o, h⟩ := exists_surjective_comap_eq_piIdeal (fg_comap f g) (fg_comap f fg_bot)
  exact ⟨n, f ∘ₗ S, (f.range_eq_top.1 (by simpa using e)).comp o, h⟩

variable {f} in
theorem comap_mulϖ_top (o : Surjective f) : (mulϖ s ⊤).comap f = mulϖ s ⊤ ⊔ f.ker := by
  rw [← comap_map_eq, map_mulϖ, Submodule.map_top, f.range_eq_top.2 o]

theorem level_eq_comap : mulϖ s ⊤ ⊔ Y = (mulϖ s ⊤).comap Y.mkQ := by rw [comap_mulϖ_top Y.mkQ_surjective, ker_mkQ]

def lev (s : ℝ) (X Y : Submodule (𝒪 E)ᵐᵒᵖ M) : ℝ≥0∞ := Len X (mulϖ s X ⊔ Y)

theorem lev_anti (h : Y' ≤ Y) : lev s X Y ≤ lev s X Y' := Len.anti_right (sup_le_sup_left h _)
theorem lev_le_Len : lev s X Y ≤ Len X Y := Len.anti_right le_sup_right
theorem lev_of_nonpos (p : s ≤ 0) : lev s X Y = 0 := Len.eq_zero (le_sup_of_le_left (mulϖ_of_nonpos p).ge)
theorem lev_ne_top (g : X.FG) : lev s X Y ≠ ∞ := Len_ne_top g le_sup_left
theorem lev_map (Y) : lev s (X.map f) Y = lev s X (Y.comap f) := by rw [lev, lev, Len.map_left, ← map_mulϖ, comap_map_sup]
theorem level_piIdeal : lev s (pw n I) (pw n J) = n * lev s I J := by rw [lev, lev, mulUniformizer_power, piIdeal_sup, gauge_piIdeal]
theorem lev_img : lev s ⊤ (img a) = .ofReal (lenTo s (a : E)) := Len_top_mulϖ_sup_img s a

variable {f} in
theorem lev_comap (o : Surjective f) {X Y} : lev s (Submodule.comap f X) (Submodule.comap f Y) = lev s X Y := by
  rw [← lev_map, map_comap_eq_of_surjective o]

theorem lev_sup_self : lev s (X ⊔ Y) Y = lev s X Y := by
  rw [lev, lev, mulϖ_sup, sup_assoc, sup_eq_right.2 (mulϖ_le s Y), Len.sup_left, Len.eq_zero (X := Y) (by simp [← sup_assoc]), add_zero]

theorem lev_le_of_fg {r} (h : ∀ Z ≤ X, Z.FG → lev s Z Y ≤ r) : lev s X Y ≤ r :=
  Len.le_of_fg fun Z l g => le_trans (by rw [lev]; gcongr) (h Z l g)

instance : Nonempty {Z // Z ≤ Y ∧ Z.FG} := ⟨⊥, bot_le, fg_bot⟩

theorem lev_eq_iInf (g : X.FG) : lev s X Y = ⨅ Z : {Z // Z ≤ Y ∧ Z.FG}, lev s X Z.1 := by
  refine le_antisymm (le_iInf fun Z => lev_anti Z.2.1) ((Len_iSup_right g fun a b => ?_).ge.trans (Len.anti_right ?_))
  · exact ⟨⟨a.1 ⊔ b.1, sup_le a.2.1 b.2.1, a.2.2.sup b.2.2⟩, sup_le_sup_left le_sup_left _, sup_le_sup_left le_sup_right _⟩
  · rw [← sup_iSup]; exact sup_le_sup_left (fun y m => mem_iSup_of_mem ⟨_, by simpa, fg_span_singleton y⟩ (mem_span_singleton_self y)) _

theorem exists_lenTo (g : X.FG) (Y) :
    ∃ (n : ℕ) (ι : Type) (_ : Nonempty ι) (a : ι → E), ∀ s, (lev s X Y).toReal = ⨅ i, n * lenTo s (a i) := by
  obtain ⟨n, f, rfl⟩ := exists_onto g
  have (Z : {Z // Z ≤ Y.comap f ∧ Z.FG}) : ∃ a : E, ∀ s, (lev s ⊤ Z.1).toReal = n * lenTo s a := by
    obtain ⟨S, o, -, a, e⟩ := exists_surjective_comap_eq_piIdeal fg_bot Z.2.2
    exact ⟨a, fun s => by rw [← lev_comap o, e, Submodule.comap_top, ← piIdeal_top, level_piIdeal, lev_img]; simp⟩
  choose a e using this
  refine ⟨n, _, inferInstance, a, fun s => ?_⟩
  rw [lev_map, lev_eq_iInf Module.Finite.fg_top, ENNReal.toReal_iInf fun _ => lev_ne_top Module.Finite.fg_top]; simp only [e]

theorem lev_le_top {X Y : Submodule (𝒪 E)ᵐᵒᵖ (Fin n → 𝒪 E)} : lev s X Y ≤ lev s ⊤ Y := lev_le_of_fg fun X _ g => by
  rw [lev_eq_iInf (X := ⊤) Module.Finite.fg_top]
  refine le_iInf fun ⟨Z, l, h⟩ => (lev_anti l).trans ?_
  obtain ⟨S, o, ⟨a, ea⟩, c, ec⟩ := exists_surjective_comap_eq_piIdeal g h
  obtain ⟨d, e⟩ := exists_eq_img (I := img a ⊔ img c) ((fg_span_singleton _).sup (fg_span_singleton _))
  obtain ⟨b, rfl⟩ := img_le_img.1 (le_sup_right.trans e.le)
  rw [← lev_comap o, ← lev_comap o (X := ⊤), ea, ec, Submodule.comap_top, ← piIdeal_top, level_piIdeal, level_piIdeal, ← lev_sup_self, e, img, ← map_gen_top, lev_map]
  gcongr
  refine (lev_anti (Y' := img b) (by simp)).trans ?_
  rw [lev_img, lev_img]; exact ENNReal.ofReal_le_ofReal (lenTo_le_of_rks fun r _ _ => rks_int_mul_le d.2 r b)

end Levels

theorem Len_level_mono (g : X.FG) (l : Z ≤ X ⊔ Y) (s : ℝ) : Len Z (mulϖ s Z ⊔ Y) ≤ Len X (mulϖ s X ⊔ Y) := by
  obtain ⟨n, f, rfl⟩ := exists_onto g
  have := lev_le_top (s := s) (X := (Z ⊔ Y).comap f) (Y := Y.comap f)
  rwa [← lev_map, ← lev_map, ← lev_sup_self, Submodule.map_comap_eq, sup_comm, ← sup_inf_assoc_of_le _ le_sup_right,
    inf_eq_right.2 (sup_le (by simpa [sup_comm] using l) le_sup_left), lev_sup_self] at this

theorem Saturated.Len_level (h : Saturated Y) (g : X.FG) (s : ℝ) : Len X (mulϖ s X ⊔ Y) = .ofReal s * Rk X Y := by
  obtain p | p := le_total s 0
  · simpa [ENNReal.ofReal_of_nonpos p] using! lev_of_nonpos p
  obtain ⟨n, f, rfl⟩ := exists_onto g
  obtain ⟨S, o, -, a, q⟩ := exists_surjective_comap_eq_piIdeal fg_bot (Saturated.fg (h.comap f))
  rw [← lev, lev_map, Rk.map_left, ← lev_comap o, ← Rk.comap_eq o, q, Submodule.comap_top, ← piIdeal_top, level_piIdeal, gauge_piIdeal]
  obtain _ | n := n
  · simp
  have k := ((h.comap f).comap S).comap (LinearMap.pi fun _ => .id)
  obtain ⟨e, i, r⟩ := saturated_iff_img.1 (show Saturated (img a) by convert k; rw [q]; ext; simp)
  rw [r, lev_img, Rk_top_img, lenTo_of_regular (b := 1) (by simp) (by simpa using congrArg 𝒪.val i) p, ENNReal.ofReal_mul p, mul_left_comm]; rfl

theorem Len_top_mulϖ [IsLat (𝒪 E) M] (s : ℝ) : Len ⊤ (mulϖ s (⊤ : Submodule (𝒪 E)ᵐᵒᵖ M)) = .ofReal s * Rk (⊤ : Submodule (𝒪 E)ᵐᵒᵖ M) ⊥ := by
  rw [← saturated_bot.Len_level Module.Finite.fg_top, sup_bot_eq]

theorem Len_top_level [IsLat (𝒪 E) (M ⧸ Y)] (s : ℝ) : Len ⊤ (mulϖ s ⊤ ⊔ Y) = .ofReal s * Rk ⊤ Y := by
  rw [level_eq_comap, ← Len.range_left, range_mkQ, Len_top_mulϖ, Rk.top_bot_quotient]

namespace Levels

theorem closed_field : Len.Closed ((𝒪 E)ᵐᵒᵖ ∙ (1 : E)) := fun _ h x m =>
  mem_span_field.2 ⟨x, by simpa [Len_span_one] using gauge_eq_zero.1 h x m, by simp⟩

theorem closed_mulϖ : Len.Closed (mulϖ s (⊤ : RIdeal (𝒪 E))) := fun _ h x m =>
  mem_mulϖ_top.2 (poleAt_eq_zero.1 ((Len_img_mulϖ s x).symm.trans (gauge_eq_zero.1 h x m)))

theorem closed_sup_img (s : ℝ) (a : 𝒪 E) : Len.Closed (mulϖ s ⊤ ⊔ img a) := by
  obtain ⟨b, h⟩ := exists_splits s (a : E)
  convert (closed_field.comap (gen b)).inf ((closed_mulϖ (s := s)).comap (gen (1 - 𝒪.mk _ h.left)))
  refine le_antisymm (sup_le (fun c m => ?_) (img_le.2 ?_)) fun x ⟨m, k⟩ => ?_
  · rw [mem_mulϖ_top] at m
    exact ⟨mem_span_field.2 ⟨b * c, le_v_mul_of_le (r := 0) h.inv m (by simp), by simp⟩, mem_mulϖ_top.2 ((atLeast E s).mul_mem_left _ m)⟩
  · exact ⟨mem_span_field.2 ⟨_, h.right, by simp⟩, by simpa [sub_mul] using h.rest⟩
  · obtain ⟨c, p, e⟩ := mem_span_field.1 m
    obtain rfl : b * x = c := by simpa using e
    exact sup_comm (img a) _ ▸ mem_img_sup.2 ⟨.mk _ p, by simpa [sub_mul, mul_assoc] using k⟩

theorem Len_le_iSup (a b : 𝒪 E) : Len (img a) (img b) ≤ ⨆ s, Len (img a) (mulϖ s ⊤ ⊔ img b) := by
  obtain ⟨C, c, _⟩ := Saturated.exists_isCompl (Rk.closed_closure (img a ⊔ img b))
  have g : (img b ⊔ C).FG := (fg_span_singleton b).sup (saturated_of_isCompl c).fg
  obtain ⟨⟨d, ed⟩, b', eb⟩ := And.intro (exists_eq_img (I := img a ⊔ _) ((fg_span_singleton a).sup g)) (exists_eq_img g)
  obtain ⟨e, rfl⟩ := img_le_img.1 (eb.ge.trans (le_sup_right.trans ed.le))
  have r : ‖(d : E)‖ = 1 := by
    have := Rk.sup_sup C (Rk.closure (img a ⊔ img b)) C (img a ⊔ img b)
    rw [c.sup_eq_top, sup_comm C, sup_assoc, ed] at this
    exact (GaussianFoundations.Laurent.rank_le_one _).antisymm (by simpa using this)
  have l : Len (img a) (img b) ≤ len (e : E) := by
    have := Len.smul_le d (img 1) (img e)
    rwa [smul_img, smul_img, mul_one, ← ed, ← eb, img_one, Len_top_img, Len.sup_self, ← Len.self_inf,
      show img a ⊓ (img b ⊔ C) = img a ⊓ img b from ?_, Len.self_inf] at this
    rw [← inf_eq_left.2 (le_sup_left : img a ≤ img a ⊔ img b), inf_assoc, inf_comm (_ ⊔ _), sup_inf_assoc_of_le _ le_sup_right,
      (c.disjoint.mono_right (Rk.le_closure _)).eq_bot]; simp
  refine l.trans ((len_eq_iSup _).trans_le (iSup_le fun t => ?_))
  have k := ENNReal.tendsto_ofReal ((((tendsto_rks_atTop (d : E)).const_sub 1).const_mul (t : ℝ)).const_sub (lenTo t (e : E)))
  rw [r, sub_self, mul_zero, sub_zero] at k
  refine le_of_tendsto k ((eventually_ge_atTop 0).mono fun s p => le_iSup_of_le (s + t) ?_)
  have h := Len.triangle ⊤ (mulϖ (s + t) ⊤ ⊔ img d) (mulϖ (s + t) ⊤ ⊔ img (d * e))
  rw [Len_top_mulϖ_sup_img, Len_top_mulϖ_sup_img, ← tsub_le_iff_left, ← ENNReal.ofReal_sub _ (lenTo_nonneg ..), ← ed, ← eb, sup_left_comm, Len.sup_self] at h
  refine (ENNReal.ofReal_le_ofReal ?_).trans (h.trans (Len.anti_right (sup_le_sup_left le_sup_left _)))
  rw [𝒪.coe_mul]
  linarith [add_le_lenTo_mul d.v_nonneg e.v_nonneg p t.cast_nonneg, lenTo_sub_le (r := s + t) p (by simp) (d : E)]

end Levels

variable [Module.FinitePresentation (𝒪 E)ᵐᵒᵖ (M ⧸ Y)]

theorem closed_level (s : ℝ) : Len.Closed (mulϖ s ⊤ ⊔ Y) := by
  obtain ⟨n, f, o, -, a, e⟩ := exists_presentation (E := E) (M := M ⧸ Y) fg_bot
  have : Len.Closed ((mulϖ s ⊤).comap f) := by
    rw [comap_mulϖ_top o, e, ← piIdeal_top, mulUniformizer_power, piIdeal_sup, pw, ← iInf_comap_proj]; exact .iInf fun _ => (closed_sup_img s a).comap _
  rw [level_eq_comap]
  exact .comap (fun X h => (comap_le_comap_iff_of_surjective o).1 (this ((Len.comap_eq o ..).trans h))) _

theorem iInf_level_lt (t : ℝ) : ⨅ s < t, mulϖ s ⊤ ⊔ Y = mulϖ t ⊤ ⊔ Y := by
  refine le_antisymm (closed_level t (le_zero_iff.1 ?_)) (le_iInf₂ fun s l => by gcongr)
  refine ge_of_tendsto (tendsto_Len_near (E := E) (M := M ⧸ Y) Module.Finite.fg_top (l := 𝓝[<] t) (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with s l
  refine (Len.mono_left (iInf₂_le s l)).trans ?_
  rw [level_eq_comap, level_eq_comap]; exact Len.comap_le ..

theorem tendsto_Len_level (X) : Tendsto (fun s => Len X (mulϖ s ⊤ ⊔ Y)) atTop (𝓝 (Len X Y)) := by
  convert tendsto_atTop_iSup (f := fun s => Len X (mulϖ s ⊤ ⊔ Y)) fun _ _ _ => by dsimp only; gcongr
  refine le_antisymm (Len.le_of_fg fun Z l g => ?_) (iSup_le fun _ => Len.anti_right le_sup_right)
  obtain ⟨n, f, o, ⟨a, ea⟩, b, eb⟩ := exists_presentation (g.map Y.mkQ)
  have h K : Len Z (Submodule.comap Y.mkQ K) = Len (pw n (img a)) (K.comap f) := by rw [← ea, Len.comap_eq o, Len.map_left]
  have k := h ⊥
  rw [Submodule.comap_bot, ker_mkQ, Submodule.comap_bot, eb, gauge_piIdeal] at k
  grw [k, Len_le_iSup, ENNReal.mul_iSup]
  refine iSup_mono fun s => le_trans ?_ (Len.mono_left l)
  rw [level_eq_comap (Y := Y), h, comap_mulϖ_top o, eb, ← piIdeal_top, mulUniformizer_power, piIdeal_sup, gauge_piIdeal]

theorem iInf_level : ⨅ s : ℝ, mulϖ s ⊤ ⊔ Y = Y :=
  le_antisymm (closed_of_quotient (le_zero_iff.1 (le_of_tendsto' (tendsto_Len_level _) fun s => (Len.eq_zero (iInf_le _ s)).le))) (by simp)

theorem tendsto_Len_mulϖ (h : Len X Y ≠ ∞) : Tendsto (fun s => Len (mulϖ s X) Y) atTop (𝓝 0) := by
  have k Z (g : Z.FG) (l : Z ≤ X) : Tendsto (fun s => Len (mulϖ s Z) Y) atTop (𝓝 0) := by
    induction Z, g using fg_induction with
    | singleton x =>
      obtain ⟨a, e⟩ := exists_comap_gen Y x
      have n := Len.ne_top_of_le h l le_rfl
      rw [gauge_span, e, Len_top_img] at n
      have := ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_lenTo (a : E)) (.inl n)
      refine (tsub_self (len (a : E)) ▸ this).congr fun s => ENNReal.sub_eq_of_eq_add_rev (by simp) ?_
      rw [← map_gen_top, ← map_mulϖ, Len.map_left, e, ← Len_top_mulϖ_sup_img, ← Len.sup_self (mulϖ ..), Len.add_of_le le_top le_sup_right, Len_top_img]
    | sup _ _ _ _ a b =>
      simp only [mulϖ_sup, sup_le_iff] at l ⊢; exact tendsto_nhds_bot_mono' (by simpa using (a l.1).add (b l.2)) fun _ => Len.sup_le_add ..
  refine ENNReal.tendsto_nhds_zero.2 fun ε p => ?_
  obtain ⟨Z, l, g, n⟩ := Len.exists_fg_near h (ENNReal.half_pos p.ne').ne'
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (k Z g l) _ (ENNReal.half_pos p.ne')] with s m
  grw [Len.triangle _ (mulϖ s (Z ⊔ Y)), Len_mulϖ_le, mulϖ_sup, mulϖ_le s Y, Len.sup_self, m, n, ENNReal.add_halves]

end QuaternionForms
