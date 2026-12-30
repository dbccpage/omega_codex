import Gln.GaussianModel.QuaternionForms.Length.Level.LengthDerivative

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function MulOpposite Filter Topology Submodule Levels
open scoped ENNReal Pointwise

variable {E M N ι : Type} [VField E] [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] [AddCommGroup N] [Module (𝒪 E)ᵐᵒᵖ N]
  {X X' Y Y' Z : Submodule (𝒪 E)ᵐᵒᵖ M} {x : M} {a b c e : 𝒪 E} {s t : ℝ} {α : Type*} (f : M →ₗ[(𝒪 E)ᵐᵒᵖ] N)

namespace Levels
variable {I J : RIdeal (𝒪 E)} {n : ℕ}

theorem le_share_piIdeal : n * share I J ≤ share (pw n I) (pw n J) := by
  simp only [share.eq_1 I, ENNReal.mul_iSup, iSup_le_iff, ← mul_div_assoc]
  exact fun Z l s _ => ENNReal.div_le_of_le_mul' (level_piIdeal.ge.trans (lev_le_share (piIdeal_mono l) s))

theorem saturated_piIdeal (h : Saturated I) : Saturated (pw n I) := by rw [pw, ← iInf_comap_proj]; exact .iInf fun _ => h.comap _

theorem exists_model [IsLat (𝒪 E) M] [IsLat (𝒪 E) N] : ∃ (n : ℕ) (a : 𝒪 E) (i : M →ₗ[(𝒪 E)ᵐᵒᵖ] Fin n → 𝒪 E) (j : N →ₗ[(𝒪 E)ᵐᵒᵖ] Fin n → 𝒪 E)
    (q : (Fin n → 𝒪 E) →ₗ[(𝒪 E)ᵐᵒᵖ] N), LeftInverse q j ∧ f.range.map j = pw n (img a) ∧ ∀ x, f x = q (a • i x) := by
  obtain ⟨n, p, o⟩ := exists_onto (Module.Finite.fg_top (R := (𝒪 E)ᵐᵒᵖ) (M := M × N))
  obtain ⟨i, h⟩ := p.exists_rightInverse_of_surjective (by simpa using o)
  replace h x : p (i x) = x := LinearMap.congr_fun h x
  obtain ⟨S, u, k⟩ := exists_diag fun _ : Unit => i ∘ₗ LinearMap.inr _ M N ∘ₗ f ∘ₗ LinearMap.fst _ M N ∘ₗ p
  obtain ⟨a, e⟩ := k ()
  refine ⟨n, a, S ∘ₗ i ∘ₗ .inl _ M N, S ∘ₗ i ∘ₗ .inr _ M N, .snd _ M N ∘ₗ p ∘ₗ S, fun _ => by simp [u _, h], ?_, fun _ => by simp [← e, u _, h]⟩
  ext y; simp only [mem_piIdeal_img, ← e, ← LinearMap.range_comp, LinearMap.mem_range]
  exact ⟨fun ⟨x, r⟩ => ⟨S (i (x, 0)), by simpa [u _, h] using r⟩, fun ⟨_, r⟩ => ⟨_, r⟩⟩

theorem exists_lower [IsLat (𝒪 E) M] (g : Y.FG) (p : 0 ≤ s) :
    ∃ Z, Saturated Z ∧ mulϖ s Z ≤ Y ∧ Y ≤ Y ⊓ Z ⊔ times (above E s) ⊤ ∧ Rk ⊤ Z = share (mulϖ s ⊤) Y := by
  have := IsLat.of_fg g
  obtain ⟨n, a, -, j, q, u, e, -⟩ := exists_model Y.subtype
  rw [range_subtype] at e
  obtain ⟨b, h⟩ := exists_splits s (a : E)
  let d := 𝒪.mk _ h.left
  have sat : Saturated ((pw n (img d)).comap j) := (saturated_piIdeal (saturated_img (e := d) (𝒪.ext h.idem_left))).comap j
  have l : mulϖ s (pw n (img d)) ≤ Y.map j := by
    rw [e, mulUniformizer_power]
    exact piIdeal_mono (mulϖ_le_iff.2 (img_le.2 fun c k => mem_img.2 ⟨.mk _ (le_v_mul_of_le (r := 0) h.inv k (by simp)), 𝒪.ext (mul_assoc ..)⟩))
  have k : mulϖ s ((pw n (img d)).comap j) ≤ Y := by grw [← map_le_map_iff_of_injective u.injective, map_mulϖ, Submodule.map_comap_le, l]
  refine ⟨_, sat, k, fun y m => ?_, le_antisymm ?_ (by grw [← k, saturated_bot.share_mulϖ_eq, sat.share_eq])⟩
  · obtain ⟨x, r⟩ := mem_piIdeal_img.1 (e.le (mem_map_of_mem m))
    obtain ⟨z, mz, w⟩ := e.ge (mem_piIdeal_img.2 ⟨𝒪.mk _ h.right • x, rfl⟩)
    rw [smul_smul, show a * 𝒪.mk _ h.right = d * a from 𝒪.ext (mul_assoc ..).symm] at w
    refine Submodule.mem_sup.2 ⟨z, ⟨mz, by simp [w, mul_assoc]⟩, q (j (y - z)), ?_, by simp [u _]⟩
    refine times_mono le_rfl le_top ((map_times q).le (mem_map_of_mem (mem_times_pi.2 fun i => ?_)))
    rw [map_sub, ← r, w, ← sub_smul]; exact (above E s).mul_mem_right (a := a - d * a) (x i) h.null
  · have r : Saturated (Submodule.map j ⊤) := by
      convert saturated_bot.comap (j ∘ₗ q - .id); ext x
      exact ⟨fun ⟨y, _, e⟩ => by simp [← e, u _], fun m => ⟨q x, trivial, sub_eq_zero.1 m⟩⟩
    rw [← Rk.map_left, ← ENNReal.add_le_add_iff_left (Rk.ne_top ⊤ (Submodule.map j ⊤)),
      Rk.add_of_le le_top ((mulϖ_le_iff.1 (l.trans (Submodule.map_mono le_top))).trans r.divϖ_eq.le)]
    calc _ = n * share (mulϖ s ⊤) (img a) := by rw [← piIdeal_top, gauge_piIdeal, Rk_top_img, share_mulϖ_img p, ← h.rank_left]; rfl
      _ ≤ _ := by
        grw [le_share_piIdeal, ← mulUniformizer_power, piIdeal_top, ← e, share_triangle _ (mulϖ s (Submodule.map j ⊤)), saturated_bot.share_mulϖ_eq, r.share_eq, ← map_mulϖ, share_map_le]

theorem exists_below (s : ℝ) (a : E) : ∃ c, s ≤ v c ∧ .ofReal ‖a - c‖ ≤ ⨆ r < s, ENNReal.ofReal (rks r a) := by
  obtain ⟨b, h⟩ := exists_splits s a
  obtain ⟨c, k⟩ := exists_splits (-s) b
  refine ⟨a - a * b * a + a * b * c * (b * a), le_v_add h.rest ((le_v_of_le k.inv (by simp)).trans ((v_le_mul_left h.left _).trans (v_le_mul_right h.right _))), ?_⟩
  grw [show a - (a - a * b * a + a * b * c * (b * a)) = a * (b - b * c * b) * a by noncomm_ring, rank_mul_le_left, rank_mul_le_right, k.rank_rest]
  refine le_of_tendsto (ENNReal.tendsto_ofReal (((tendsto_rks_right (-s) b).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)).const_sub _)) ?_
  filter_upwards [self_mem_nhdsWithin] with r l
  refine le_iSup₂_of_le (-r) (neg_lt.1 l) (ENNReal.ofReal_le_ofReal ?_)
  simpa [rks_idem h.idem_left le_rfl, h.rank_left, h.rank] using rks_mul_le (-r) r a b

end Levels

section
variable [IsLat (𝒪 E) M]

structure SplitsMap (s : ℝ) (M' M'' : Submodule (𝒪 E)ᵐᵒᵖ M) (N' N'' : Submodule (𝒪 E)ᵐᵒᵖ N) : Prop where
  source : IsCompl M' M''
  target : IsCompl N' N''
  map_le : M'.map f ≤ N'
  le_map : mulϖ s N' ≤ M'.map f
  injective : Disjoint M' f.ker
  rest : M''.map f ≤ mulϖ s N''
  rk_eq : Rk M' ⊥ = Rk N' ⊥
  rk_rest : Rk N'' ⊥ = share (mulϖ s ⊤) f.range

theorem exists_splitsMap [IsLat (𝒪 E) N] (p : 0 ≤ s) : ∃ M' M'' N' N'', SplitsMap f s M' M'' N' N'' := by
  obtain ⟨Z, sat, l, h, r⟩ := exists_lower (fg_range f) p
  obtain ⟨W, w, -⟩ := sat.exists_isCompl
  obtain ⟨C, c, -⟩ := Saturated.exists_isCompl (Y := f.ker) (saturated_bot.comap f)
  replace l := le_inf l (mulϖ_le s Z)
  replace h : f.range ≤ mulϖ s W ⊔ f.range ⊓ Z := h.trans <| sup_le le_sup_right <| le_trans (b := mulϖ s ⊤)
    (times_le_iff.2 fun _ m _ k => smul_mem_mulϖ (le_v_of_rks k) m) (by grw [← w.sup_eq_top, mulϖ_sup, l])
  have e : f.ker ⊔ C ⊓ Z.comap f = Z.comap f := by rw [← sup_inf_assoc_of_le _ f.ker_le_comap, c.symm.sup_eq_top, top_inf_eq]
  have m : (C ⊓ Z.comap f).map f = f.range ⊓ Z := by rw [← Submodule.map_comap_eq]; simpa [LinearMap.le_ker_iff_map.1 le_rfl] using congrArg (Submodule.map f) e
  have d : Disjoint (C ⊓ Z.comap f) f.ker := c.disjoint.mono_left inf_le_left
  refine ⟨C ⊓ Z.comap f, W.comap f, Z, W, .of_eq ?_ (top_unique ?_), w.symm, m.trans_le inf_le_right, l.trans m.ge, d, ?_, ?_, ?_⟩
  · rw [inf_assoc, ← Submodule.comap_inf, w.symm.inf_eq_bot]; exact c.inf_eq_bot
  · grw [← m, mulϖ_le, sup_comm, ← Submodule.map_top, Submodule.map_le_iff_le_comap, comap_map_sup] at h; exact h
  · grw [Submodule.map_comap_eq, h, inf_le_right (b := Z), sup_inf_assoc_of_le _ (mulϖ_le ..), w.symm.inf_eq_bot, sup_bot_eq]
  · rw [← Rk.add_of_le (inf_le_right (a := f.range) (b := Z)) bot_le, not_not.1 (mt Len_eq_top (Len_ne_top sat.fg l)), ← m, ← Rk.map_add_ker f, d.eq_bot]; simp
  · rw [← r, ← w.sup_eq_top, ← w.inf_eq_bot, Rk.sup_self, Rk.self_inf]

theorem exists_saturated_mulϖ_le (g : Y.FG) (s : ℝ) : ∃ Z, Saturated Z ∧ mulϖ s Z ≤ Y ∧ Rk ⊤ Z = share (mulϖ s ⊤) Y :=
  (exists_lower g (le_max_right s 0)).imp fun _ => by simp +contextual [mulϖ_max]

theorem exists_saturated_map_le [IsLat (𝒪 E) N] (s : ℝ) : ∃ Z, Saturated Z ∧ Z.map f ≤ mulϖ s ⊤ ∧ Rk ⊤ Z = share f.range (mulϖ s ⊤) := by
  obtain ⟨n, a, i, j, q, -, e, h⟩ := exists_model f
  obtain ⟨c, p, r⟩ := exists_below s (a : E)
  have sat : Saturated ((pw n (gen (a - c : E)).ker).comap i) := (saturated_piIdeal (saturated_bot_field.comap _)).comap i
  have l : ((pw n (gen (a - c : E)).ker).comap i).map f ≤ mulϖ s ⊤ := Submodule.map_le_iff_le_comap.2 fun x m => by
    rw [Submodule.mem_comap, h]
    refine mulϖ_mono le_rfl le_top ((map_mulϖ q).le (mem_map_of_mem (mem_mulϖ_top_pi.2 fun k => p.trans ((v_le_mul_right (i x k).v_nonneg c).trans_eq ?_))))
    exact congrArg v (Eq.symm (by simpa [sub_mul, sub_eq_zero] using mem_piIdeal.1 m k))
  refine ⟨_, sat, l, le_antisymm ?_ (by grw [← sat.share_eq, ← l, ← Submodule.map_top, share_map_le])⟩
  have k : Rk ⊤ (gen (E := E) (a - c : E)).ker = .ofReal ‖a - c‖ := by
    rw [← Rk.map_bot, map_gen_top, ← Rk_span_field, span_span_of_tower]; simpa [img] using Rk_img (a - c : E)
  grw [← Submodule.comap_top i, Rk.comap_le, ← piIdeal_top, gauge_piIdeal, k, r, ← share_img_mulϖ, le_share_piIdeal, ← e, ← share_map_le j, map_mulϖ, ← mulUniformizer_power, piIdeal_top]
  gcongr; exact le_top

theorem mul_share_le_Len_mulϖ (X : Submodule (𝒪 E)ᵐᵒᵖ M) (s t : ℝ) : .ofReal (t - s) * share X (mulϖ s ⊤) ≤ Len X (mulϖ t ⊤) := by
  obtain p | p := le_total s 0
  · simp [mulϖ_of_nonpos p, share_eq_zero]
  obtain q | q := le_total (t - s) 0
  · simp [ENNReal.ofReal_of_nonpos q]
  grw [← saturated_bot.share_mulϖ_eq (t - s), mul_share_le_Len]; simpa using (Len_twice (Z := X) (X := ⊤) (Y := ⊥) p q).le

theorem Rk_le_share_add_share (X : Submodule (𝒪 E)ᵐᵒᵖ M) (p : 0 ≤ s) (l : s < t) :
    Rk (⊤ : Submodule (𝒪 E)ᵐᵒᵖ M) ⊥ ≤ share X (mulϖ t ⊤) + share (mulϖ s ⊤) X := by
  rw [← saturated_bot.share_eq, ← share_level Module.Finite.fg_top (sub_pos.2 l), sup_bot_eq, ← saturated_bot.share_mulϖ_eq s, add_comm]
  have := share_eq_zero (Len_mulϖ_mulϖ (X := (⊤ : Submodule (𝒪 E)ᵐᵒᵖ M)) p (sub_pos.2 l).le)
  rw [add_sub_cancel] at this
  exact (share_triangle _ (mulϖ t ⊤) _).trans (by rw [this, add_zero]; exact share_triangle ..)

theorem share_add_share_le (X : Submodule (𝒪 E)ᵐᵒᵖ M) (s : ℝ) : share X (mulϖ s ⊤) + share (mulϖ s ⊤) X ≤ Rk (⊤ : Submodule (𝒪 E)ᵐᵒᵖ M) ⊥ := by
  generalize mulϖ s (⊤ : Submodule (𝒪 E)ᵐᵒᵖ M) = Y
  refine le_trans ?_ ((share_map_left (.coprod .id .id) (X.prod Y) (X ⊓ Y)).ge.trans share_top_le)
  refine (share_prod ..).ge.trans ((share_mono le_rfl fun (x, y) ⟨⟨a, b⟩, c, d⟩ => ?_).trans share_self_inf.le)
  exact ⟨(Y.add_mem_iff_left b).1 d, (X.add_mem_iff_right a).1 c⟩

end

theorem exists_leftInverse_of_rad [IsLat (𝒪 E) M] [IsLat (𝒪 E) N] (h : (rad ⊤).comap f ≤ rad ⊤) : ∃ p : N →ₗ[(𝒪 E)ᵐᵒᵖ] M, ∀ x, p (f x) = x := by
  have k : Saturated f.ker := saturated_bot.comap f
  have i : f.ker ≤ ⊥ := nakayama k.fg (by simpa [k.inf_rad] using le_inf le_rfl (f.ker_le_comap.trans h))
  obtain ⟨Z, sat, l, r : _ ≤ _ ⊔ rad ⊤, -⟩ := exists_lower (fg_range f) le_rfl
  grw [← Submodule.map_comap_eq, ← Submodule.map_top, Submodule.map_le_iff_le_comap, comap_map_sup, h, sup_comm] at r
  obtain rfl : Z = f.range := (mulϖ_zero.ge.trans l).antisymm (f.range_le_iff_comap.2 (top_unique (nakayama Module.Finite.fg_top r)))
  obtain ⟨C, c, -⟩ := sat.exists_isCompl
  exact ⟨f.linearProjOfIsCompl C (f.ker_eq_bot.1 (bot_unique i)) c.symm, by simp⟩

variable [Module.FinitePresentation (𝒪 E)ᵐᵒᵖ (M ⧸ Y)]

theorem Levels.exists_saturated_le [IsLat (𝒪 E) N] (f : N →ₗ[(𝒪 E)ᵐᵒᵖ] M) : ∃ Z, Saturated Z ∧ Z ≤ Y.comap f ∧ Rk ⊤ Z = share (.map f ⊤) Y := by
  rw [share_map_left]; simpa [LinearMap.ker_comp] using exists_saturated_mulϖ_le (fg_comap (Y.mkQ ∘ₗ f) fg_bot) 0

theorem exists_cover (g : X.FG) : ∃ (P : Type) (_ : AddCommGroup P) (_ : Module (𝒪 E)ᵐᵒᵖ P) (_ : IsLat (𝒪 E) P) (f : P →ₗ[(𝒪 E)ᵐᵒᵖ] M),
    f.range ≤ X ∧ X ≤ f.range ⊔ Y ∧ Rk (⊤ : Submodule (𝒪 E)ᵐᵒᵖ P) ⊥ = share X Y := by
  obtain ⟨n, f, rfl⟩ := exists_onto g
  obtain ⟨Z, sat, l, r⟩ := exists_saturated_le (Y := Y) f
  obtain ⟨C, c, i⟩ := sat.exists_isCompl
  refine ⟨C, _, _, i, f ∘ₗ C.subtype, ?_, ?_, ?_⟩
  · simpa using LinearMap.range_comp_le_range ..
  · grw [LinearMap.range_comp, range_subtype, Submodule.map_le_iff_le_comap, comap_map_sup, ← l, c.sup_eq_top]
  · rw [Rk.top_bot_subtype, ← r, ← c.sup_eq_top, ← c.inf_eq_bot, Rk.sup_self, Rk.self_inf]

theorem saturated_of_share_le (h : share ⊤ Y ≤ Rk ⊤ Y) : Saturated Y := by
  obtain ⟨n, f, o, -⟩ := exists_presentation (E := E) (M := M ⧸ Y) fg_bot
  obtain ⟨Z, sat, l, r⟩ := exists_saturated_mulϖ_le (fg_comap f fg_bot) 0
  rw [mulϖ_zero] at l r
  have k := share_map_left Y.mkQ ⊤ ⊥
  simp only [Submodule.map_top, range_mkQ, Submodule.comap_bot, ker_mkQ] at k
  obtain rfl := sat.eq_of_le' l le_top (by rwa [r, ← share_map_left, ← Rk.map_left, Submodule.map_top, f.range_eq_top.2 o, k, Rk.top_bot_quotient]) (by simp)
  simpa using Gauge.Closed.comap (fun X h => (comap_le_comap_iff_of_surjective o).1 (sat ((Rk.comap_eq o ..).trans h))) Y.mkQ

end QuaternionForms
