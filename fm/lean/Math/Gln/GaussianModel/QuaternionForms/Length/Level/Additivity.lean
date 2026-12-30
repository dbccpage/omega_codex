import Gln.GaussianModel.QuaternionForms.Length.Level.Multiples
import Gln.GaussianModel.QuaternionForms.Rings.IndependentCopies

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function MulOpposite Filter Topology Submodule Levels
open scoped ENNReal Pointwise

variable {E M N ι : Type} [VField E] [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] [AddCommGroup N] [Module (𝒪 E)ᵐᵒᵖ N]
  {X X' Y Y' Z : Submodule (𝒪 E)ᵐᵒᵖ M} {x : M} {a b c e : 𝒪 E} {s t : ℝ} {α : Type*} (f : M →ₗ[(𝒪 E)ᵐᵒᵖ] N)

namespace Levels
variable {I J : RIdeal (𝒪 E)}

theorem exists_row (a b : 𝒪 E) : ∃ γ, IsUnit γ ∧ img a ⊔ img b = img (a + b * γ) := by
  obtain ⟨γ, u, -, r⟩ := exists_isRow_apart (a := (a : E)) (b := b) (z := (1 : E)) one_apart.symm one_apart.symm
  refine ⟨𝒪.ofConst E γ, u.map _, le_antisymm ?_ (img_le.2 (add_mem_sup (by simp) (by simp)))⟩
  exact sup_le (img_le_img.2 (𝒪.coe_divides.1 r.left)) (img_le_img.2 (𝒪.coe_divides.1 r.right))

theorem len_coe_mul (a b : 𝒪 E) : len ((a * b : 𝒪 E) : E) = len (a : E) + len (b : E) := len_mul a.2 b.2

def colength (I : RIdeal (𝒪 E)) : ℝ≥0∞ := ⨅ a ∈ I, len (a : E)

theorem colength_anti (h : I ≤ J) : colength J ≤ colength I := biInf_mono h

theorem colength_img : colength (img a) = len (a : E) :=
  le_antisymm (iInf₂_le a (self_mem_img a)) (le_iInf₂ fun _ m => (𝒪.coe_divides.2 (mem_img.1 m)).len_le)

theorem colength_row (a b : 𝒪 E) : len (a : E) = colength (img b ⊔ img a) + colength (RIdeal.colon (img a) b) := by
  obtain ⟨γ, u, h⟩ := exists_row a b
  generalize e : a + b * γ = d at h
  obtain ⟨a, rfl⟩ := img_le_img.1 (le_sup_left.trans h.le)
  obtain ⟨b, rfl⟩ := img_le_img.1 (le_sup_right.trans h.le)
  rw [sup_comm, h, colength_img, len_coe_mul]
  by_cases n : len (d : E) = ∞
  · simp [n]
  have r {x y} (h : d * x = d * y) : x = y := 𝒪.ext ((isUnit_of_len n).mul_left_cancel (congrArg 𝒪.val h))
  obtain rfl : a = 1 - b * γ := eq_sub_of_add_eq (r (by simpa [mul_add, mul_assoc] using e))
  have : RIdeal.colon (img (d * (1 - b * γ))) (d * b) = img (1 - γ * b) := by
    refine le_antisymm (fun c m => ?_) (img_le.2 (RIdeal.mem_colon.2 (mem_img.2 ⟨b, by noncomm_ring⟩)))
    obtain ⟨x, k⟩ := mem_img.1 (RIdeal.mem_colon.1 m)
    rw [mul_assoc, mul_assoc] at k
    exact mem_img.2 ⟨c + γ * x, by rw [mul_add, sub_mul, mul_assoc, r k]; noncomm_ring⟩
  have k := len_coe_mul γ (1 - b * γ)
  rw [show γ * (1 - b * γ) = (1 - γ * b) * γ by noncomm_ring, len_coe_mul, 𝒪.len_eq_zero.2 u, add_zero, zero_add] at k
  rw [this, colength_img, k]

theorem colength_add (I : RIdeal (𝒪 E)) (b) : colength I = colength (img b ⊔ I) + colength (I.colon b) := by
  refine le_antisymm (ENNReal.le_iInf₂_add_iInf₂ fun d m c n => ?_) (le_iInf₂ fun a m => ?_)
  · obtain ⟨x, m⟩ := mem_img_sup.1 m
    obtain ⟨γ, -, h⟩ := exists_row (d - b * x) (b * c)
    refine iInf₂_le_of_le _ (add_mem m (RIdeal.mul_mem (RIdeal.mem_colon.1 n) γ)) ((colength_row _ b).trans_le ?_)
    rw [← h]
    exact add_le_add (iInf₂_le d (mem_img_sup.2 ⟨x, mem_sup_left (by simp)⟩)) (iInf₂_le c (RIdeal.mem_colon.2 (mem_sup_right (by simp))))
  · rw [colength_row a b]; exact add_le_add (colength_anti (sup_le_sup_left (img_le.2 m) _)) (colength_anti fun _ k => img_le.2 m k)

theorem step_eq : Gauge.Build.step (fun a : (𝒪 E)ᵐᵒᵖ => len (a.unop : E)) x Y = colength (Y.comap (gen x)) := (op_surjective.iInf_comp _).symm

theorem good : Gauge.Build.Good fun a : (𝒪 E)ᵐᵒᵖ => len (a.unop : E) := ⟨by simp, fun I b => by
  have : (𝒪 E)ᵐᵒᵖ ∙ b = (img b.unop).map (gen 1) := by rw [map_gen_img]; simp
  simp only [step_eq, this, comap_map_sup]
  rw [colength_add _ b.unop]; congr 2; ext; simp⟩

theorem gauge_span (G : Gauge (𝒪 E)ᵐᵒᵖ) (x : M) (Y) : G ((𝒪 E)ᵐᵒᵖ ∙ x) Y = G ⊤ (Y.comap (gen x)) := by rw [← G.map_left, map_gen_top]

theorem gauge_eq_zero {G : Gauge (𝒪 E)ᵐᵒᵖ} : G X Y = 0 ↔ ∀ x ∈ X, G ((𝒪 E)ᵐᵒᵖ ∙ x) Y = 0 := by simpa using G.span_eq_zero (s := X) (Y := Y)

end Levels

theorem Len_span (x : M) (Y) : Len ((𝒪 E)ᵐᵒᵖ ∙ x) Y = ⨅ (a : 𝒪 E) (_ : op a • x ∈ Y), len (a : E) := by
  rw [Len, Gauge.ofFun, dite_eq_left good, good.gauge_span]; exact step_eq

theorem Len_top (I : RIdeal (𝒪 E)) : Len ⊤ I = ⨅ a ∈ I, len (a : E) := by rw [← img_one, img, Len_span]; simp
@[simp] theorem Len_top_img (a : 𝒪 E) : Len ⊤ (img a) = len (a : E) := (Len_top _).trans colength_img

theorem Len_top_mulϖ_sup_img (s : ℝ) (a : 𝒪 E) : Len ⊤ (mulϖ s ⊤ ⊔ img a) = .ofReal (lenTo s (a : E)) := by
  obtain p | p := le_total s 0
  · simp [mulϖ_of_nonpos p, lenTo_of_nonpos p]
  rw [Len_top]
  refine le_antisymm ?_ (le_iInf₂ fun b m => ?_)
  · refine ge_of_tendsto (x := 𝓝[>] s) (ENNReal.tendsto_ofReal (lipschitz_lenTo (a : E)).continuous.continuousWithinAt) ?_
    filter_upwards [self_mem_nhdsWithin] with t l
    obtain ⟨c, w⟩ := exists_near E p l
    obtain ⟨γ, r⟩ := (eventually_isRow (a : E) c).exists
    exact iInf₂_le_of_le (a + c * 𝒪.ofConst E γ) (add_mem (mem_sup_right (by simp)) (mem_sup_left (RIdeal.mul_mem (mem_mulϖ_top.2 w.le) _)))
      (r.len_le_lenTo w)
  · obtain ⟨c, h, d, k, rfl⟩ := Submodule.mem_sup.1 m
    refine (ENNReal.ofReal_le_ofReal (lenTo_le_of_rks fun r _ l => ?_)).trans (lenTo_le_len s _)
    rw [add_comm, 𝒪.coe_add, rks_add_of_rks_eq_zero (rks_eq_zero_of_le (mem_mulϖ_top.1 h) l)]
    exact (𝒪.coe_divides.2 (mem_img.1 k)).rks_le r

theorem Levels.Len_top_self (s : ℝ) : Len ⊤ (mulϖ s (⊤ : RIdeal (𝒪 E))) = .ofReal s := by simpa using Len_top_mulϖ_sup_img s (0 : 𝒪 E)

theorem Len_img_mulϖ (s : ℝ) (a : 𝒪 E) : Len (img a) (mulϖ s ⊤) = poleAt s (a : E) := by
  have := Len.add_of_le (le_top (a := mulϖ s ⊤ ⊔ img a)) le_sup_left
  rw [Len_top_mulϖ_sup_img, Len_top_self, Len.self_sup, add_comm] at this
  rw [poleAt_eq_sub_lenTo a.v_nonneg, ENNReal.ofReal_sub _ (lenTo_nonneg ..)]
  exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top this

theorem Levels.mem_span_field {a b : E} : b ∈ (𝒪 E)ᵐᵒᵖ ∙ a ↔ a ∣ᵥ b :=
  mem_span_singleton.trans ⟨fun ⟨c, e⟩ => ⟨_, c.unop.2, e.symm⟩, fun ⟨c, h, e⟩ => ⟨op (.mk c h), e.symm⟩⟩

theorem Len_span_one (a : E) : Len ((𝒪 E)ᵐᵒᵖ ∙ a) ((𝒪 E)ᵐᵒᵖ ∙ 1) = pole a := by
  simp only [Len_span, mem_span_field, divides_iff_inverse isUnit_one, Ring.inverse_one, one_mul, 𝒪.smul_field, unop_op]
  obtain ⟨d, -, p, q, e⟩ := exists_fraction_right a
  refine le_antisymm (iInf₂_le_of_le (.mk d p) q e.le) (le_iInf₂ fun c h => ?_)
  by_cases n : len (c : E) = ∞
  · simp [n]
  obtain ⟨b, i⟩ := (isUnit_of_len n).exists_right_inv
  simpa [mul_assoc, i, pole_eq_zero.2 h, len_eq_pole i] using pole_mul_le (a * c) b

theorem Len_one_span (a : E) : Len ((𝒪 E)ᵐᵒᵖ ∙ 1) ((𝒪 E)ᵐᵒᵖ ∙ a) = len a := by
  simp only [Len_span, mem_span_field, one_mul, 𝒪.smul_field, unop_op]
  refine le_antisymm ?_ (le_iInf₂ fun c h => h.len_le)
  by_cases n : len a = ∞
  · simp [n]
  obtain ⟨b, i⟩ := (isUnit_of_len n).exists_right_inv
  obtain ⟨d, -, p, q, e⟩ := exists_fraction_right b
  exact iInf₂_le_of_le (.mk d p) ⟨_, q, by simp [← mul_assoc, i]⟩ (e.trans (len_eq_pole i).symm).le

theorem Len_eq_top (h : Rk X Y ≠ 0) : Len X Y = ∞ := by
  contrapose! h
  refine gauge_eq_zero.2 fun x m => ?_
  have := Len.ne_top_of_le h ((span_singleton_le_iff_mem ..).2 m) le_rfl
  simp only [Len_span, ne_eq, iInf_eq_top, not_forall] at this
  obtain ⟨a, m, n⟩ := this
  rw [Rk_span, ← le_zero_iff]; exact iInf₂_le_of_le a m (by simp [isUnit_iff_rank.1 (isUnit_of_len n)])

theorem Saturated.closed (h : Saturated Y) : Len.Closed Y := fun _ e => h (by_contra fun n => by simp [Len_eq_top n] at e)

theorem Len_iSup_right (g : X.FG) [Nonempty α] {Y : α → Submodule (𝒪 E)ᵐᵒᵖ M} (d : Directed (· ≤ ·) Y) : Len X (⨆ i, Y i) = ⨅ i, Len X (Y i) := by
  induction X, g using fg_induction generalizing Y with
  | singleton x => simp only [Len_span, mem_iSup_of_directed _ d, iInf_exists]; exact iInf_comm
  | sup X X' _ _ a b =>
    simp only [Len.sup_left, sup_iSup]
    rw [a d, b (Y := fun i => X ⊔ Y i) (d.mono_comp _ fun _ _ h => sup_le_sup_left h X), ENNReal.iInf_add_iInf]
    exact fun i j => (d i j).imp fun _ ⟨_, _⟩ => by gcongr

namespace Levels

theorem Len_mulϖ_le_of_fg {r} (h : ∀ Z ≤ X, Z.FG → Len (mulϖ s Z) Y ≤ r) : Len (mulϖ s X) Y ≤ r :=
  Len.le_of_fg fun _ l g => let ⟨Z, l, g, k⟩ := exists_fg_le_mulϖ g l; (Len.mono_left k).trans (h Z l g)

theorem compare_mulϖ (h : ∀ (x : M) Y, Len (mulϖ s ((𝒪 E)ᵐᵒᵖ ∙ x)) (mulϖ s Y) ≤ Len (mulϖ t ((𝒪 E)ᵐᵒᵖ ∙ x)) (mulϖ t Y)) (X Y : Submodule (𝒪 E)ᵐᵒᵖ M) :
    Len (mulϖ s X) (mulϖ s Y) ≤ Len (mulϖ t X) (mulϖ t Y) := Len_mulϖ_le_of_fg fun Z l g => by
  grw [← l]; clear l
  induction Z, g using fg_induction generalizing Y with
  | singleton x => exact h ..
  | sup _ _ _ _ a b => rw [mulϖ_sup, mulϖ_sup, Len.sup_left, Len.sup_left, ← mulϖ_sup, ← mulϖ_sup]; exact add_le_add (a _) (b _)

theorem Len_mulϖ_span (x : M) (s t : ℝ) : Len (mulϖ s ((𝒪 E)ᵐᵒᵖ ∙ x)) (mulϖ t ((𝒪 E)ᵐᵒᵖ ∙ x)) ≤ .ofReal (t - s) := by
  obtain l | l := le_total t s
  · simp [Len.eq_zero (mulϖ_mono l le_rfl)]
  grw [← map_gen_top, ← map_mulϖ, ← map_mulϖ, Len.map_le, ← ENNReal.add_le_add_iff_left (a := Len ⊤ (mulϖ s (⊤ : RIdeal (𝒪 E)))) (by simp [Len_top_self]),
    Len.add_of_le le_top (mulϖ_mono l le_rfl), Len_top_self, Len_top_self, ← ENNReal.ofReal_add_le, add_sub_cancel]

theorem tendsto_Len_near (g : X.FG) {l : Filter α} {u w : α → ℝ} (h : Tendsto u l (𝓝 s)) (k : Tendsto w l (𝓝 s)) :
    Tendsto (fun i => Len (mulϖ (u i) X) (mulϖ (w i) X)) l (𝓝 0) := by
  induction X, g using fg_induction with
  | singleton x => exact tendsto_nhds_bot_mono' (by simpa using ENNReal.tendsto_ofReal (k.sub h)) fun _ => Len_mulϖ_span ..
  | sup _ _ _ _ a b => simp only [mulϖ_sup]; exact tendsto_nhds_bot_mono' (by simpa using a.add b) fun _ => Len.sup_sup ..

theorem Len_mulϖ_eq_zero (h : ∀ t > s, mulϖ t X ≤ Y) : Len (mulϖ s X) Y = 0 := le_zero_iff.1 <| Len_mulϖ_le_of_fg fun _ l g =>
  ge_of_tendsto (tendsto_Len_near g (l := 𝓝[>] s) tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)) <|
    eventually_nhdsWithin_of_forall fun t k => Len.anti_right ((mulϖ_mono le_rfl l).trans (h t k))

end Levels

theorem Len_mulϖ_le (s : ℝ) : Len (mulϖ s X) (mulϖ s Y) ≤ Len X Y := by
  refine (compare_mulϖ (t := 0) (fun x Y => ?_) X Y).trans (by simp)
  simp only [mulϖ_zero, Len_span, le_iInf_iff]
  intro a m
  have l : ((⊤ : RIdeal (𝒪 E)).map (gen a)).map (gen x) ≤ Y := by rw [map_gen_top]; simpa [map_span]
  grw [← l, ← map_gen_top, ← map_mulϖ, ← map_mulϖ, Len.map_le, ← ENNReal.add_le_add_iff_left (a := Len ⊤ (mulϖ s (⊤ : RIdeal (𝒪 E)))) (by simp [Len_top_self]),
    Len.add_of_le le_top (mulϖ_mono le_rfl le_top), ← map_mulϖ, Len.top_map_le, add_comm, ← Submodule.map_top, map_gen_top, ← Len_top_img, img]

theorem Len_mulϖ_mulϖ (p : 0 ≤ s) (q : 0 ≤ t) : Len (mulϖ (s + t) X) (mulϖ s (mulϖ t X)) = 0 := Len_mulϖ_eq_zero fun _ => le_mulϖ_mulϖ p q

theorem Saturated.Len_mulϖ_eq (h : Saturated (⊥ : Submodule (𝒪 E)ᵐᵒᵖ M)) (s : ℝ) : Len (mulϖ s X) (mulϖ s Y) = Len X Y := by
  obtain p | p := le_total s 0
  · simp [mulϖ_of_nonpos p]
  refine (Len_mulϖ_le s).antisymm (le_trans (by simp) (compare_mulϖ (s := 0) (fun x Y => ?_) X Y))
  refine ENNReal.le_of_forall_pos_le_add fun ε q _ => ?_
  obtain ⟨w, hw⟩ := exists_near E p (lt_add_of_pos_right s (NNReal.coe_pos.2 q))
  grw [mulϖ_zero, ← (span_singleton_le_iff_mem ..).2 (smul_mem_mulϖ hw.le (mem_span_singleton_self x)), Len_span (_ • x)]
  simp only [ENNReal.iInf_add, le_iInf_iff]
  intro a m
  by_cases n : len (a : E) = ∞
  · simp [n]
  obtain ⟨b, c, e, k, u, y, my, r⟩ := exists_common (a := w * a) (hw.le.trans (v_le_mul_right a.2 _)) (hw.unit.mul (isUnit_of_len n)) m
  rw [smul_smul, ← op_mul, e] at r
  obtain rfl : y = op b • x := sub_eq_zero.1 (mem_of_smul h u (by simp [smul_sub, r, mul_smul]))
  refine (Len_span ..).trans_le (iInf₂_le_of_le b (mulϖ_zero.ge my) (ENNReal.le_of_add_le_add_right (a := .ofReal s) (by simp) ?_))
  grw [add_le_add le_rfl (le_len k), ← len_coe_mul, ← e, len_coe_mul, hw.len_le, ENNReal.ofReal_add_le, ENNReal.ofReal_coe_nnreal]
  exact le_of_eq (by ring)

theorem Len_ne_top (g : X.FG) (h : mulϖ s X ≤ Y) : Len X Y ≠ ∞ := by
  induction X, g using fg_induction with
  | singleton x => exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Len.mono mulϖ_zero.ge h).trans (Len_mulϖ_span ..))
  | sup _ _ _ _ a b => rw [mulϖ_sup, sup_le_iff] at h; exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 (h.imp a b)) (Len.sup_le_add ..)

theorem Levels.exists_comap_gen (Y : Submodule (𝒪 E)ᵐᵒᵖ M) [Module.FinitePresentation (𝒪 E)ᵐᵒᵖ (M ⧸ Y)] (x : M) : ∃ a, Y.comap (gen x) = img a :=
  exists_eq_img (by simpa [LinearMap.ker_comp] using fg_comap (Y.mkQ ∘ₗ gen x) fg_bot)

theorem Levels.presentation [Module.FinitePresentation (𝒪 E)ᵐᵒᵖ M] (g : Y.FG) : Module.FinitePresentation (𝒪 E)ᵐᵒᵖ (M ⧸ Y) :=
  Module.finitePresentation_of_surjective _ Y.mkQ_surjective (by simpa)

theorem closed_of_quotient [Module.FinitePresentation (𝒪 E)ᵐᵒᵖ (M ⧸ Y)] : Len.Closed Y := fun X h x m => by
  obtain ⟨a, e⟩ := exists_comap_gen Y x
  have u := gauge_eq_zero.1 h x m
  rw [gauge_span, e, Len_top_img, 𝒪.len_eq_zero] at u
  simpa using RIdeal.eq_top_iff.1 (e.trans (img_unit u))

theorem closed_of_fg [Module.FinitePresentation (𝒪 E)ᵐᵒᵖ M] (g : Y.FG) : Len.Closed Y := have := presentation g; closed_of_quotient

theorem Len_img_idem_mul (i : e * e = e) (h : e ⫫ a) (k : e ⫫ b) : Len (img (e * a)) (img b) = .ofReal ‖(e : E)‖ * Len (img a) (img b) := by
  obtain ⟨c, q, p⟩ := (h.symm.prod k.symm).exists_fresh (P := fun c => ∀ x, a * x ∈ img b ↔ x ∈ img c)
    ((exists_eq_img (fg_comap (gen (E := E) a) (fg_span_singleton b))).imp fun _ => SetLike.ext_iff.1) fun g e c q x => by
      simp only [Prod.smul_mk, Prod.mk.injEq] at e
      rw [← RIdeal.copy_img, RIdeal.mem_copy, ← q, ← RIdeal.smul_mem_copy (g := g) (a := a * _ • x)]; simp [e]
  have e₁ : RIdeal.colon (img b) a = img c := SetLike.ext q
  have e₂ : RIdeal.colon (img b) (e * a) = img (e * c + (1 - e) * 1) := by
    have j x : e * (e * x) = e * x := by rw [← mul_assoc, i]
    ext x; rw [RIdeal.mem_colon, h.comm.eq, mul_assoc, q, mem_img, mem_img]
    refine ⟨fun ⟨y, r⟩ => ⟨e * y + (1 - e) * x, ?_⟩, fun ⟨y, r⟩ => ⟨e * y, ?_⟩⟩
    · simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, p.comm.left_comm, j, ← r]
    · simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, p.comm.left_comm, j, r]
  rw [Gauge.img_left, Gauge.img_left, e₁, e₂, Len_top_img, Len_top_img]
  simpa using len_mix (E := E) (e := (e : E)) (a := c) (b := 1) (congrArg 𝒪.val i) e.2 (by apart) (by apart)

end QuaternionForms
