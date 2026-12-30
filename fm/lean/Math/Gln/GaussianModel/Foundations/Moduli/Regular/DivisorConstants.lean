import Gln.GaussianModel.Foundations.Moduli.Regular.ThinDivisor
import Gln.GaussianModel.Foundations.Flag.CompleteLattice

noncomputable section
namespace GaussianFoundations.Moduli.Regular
open Lin.Sub Sheaf Places Topology Set MeasureTheory
open Filter hiding comap_mono mem_comap

variable {L : Lin} [World L] [Sheaves L] [Places L] {α : Type} {C : Constants L} {A : α → L.Sub Unit} {ι κ : Type} [Finite ι] [Finite κ]
  (σ : Sections C A) (k : ℕ) (J : L.Place → ℝ)

def reduce (n : ℕ) (U : L.Sub (Fin (k + n) × ι)) : L.Sub (ι × Fin k) :=
  ((U ⊔ (σ.van (k + n) J).left ι).comap ((Mat.widen (k.le_add_right n)).left ι)).reindex (.prodComm _ _)

def along (F : L.Sheaf ι) : L.Sub (ι × Fin k) := Flag.lub fun n => reduce σ k J n (σ.Γ _ F)

variable {k J} {F G : L.Sheaf ι}

theorem reduce_le (F : L.Sheaf ι) (n) : reduce σ k J n (σ.Γ _ F) ≤ along σ k J F := Flag.le_lub (fun n => reduce σ k J n (σ.Γ _ F)) n

theorem tendsto_along (F : L.Sheaf ι) : Tendsto (fun n => reduce σ k J n (σ.Γ _ F)) atTop (𝓝 (along σ k J F)) := by
  refine ((Flag.tendsto_lub _).comp tendsto_finset_Iic_atTop_atTop).congr fun n =>
    le_antisymm (Finset.sup_le fun m h => reindex_mono ?_) (Finset.le_sup (f := fun n => reduce σ k J n (σ.Γ _ F)) (by simp))
  have l := Nat.add_le_add_left (Finset.mem_Iic.1 h) k
  rw [← σ.comap_widen l, ← σ.vanLaws.comap_widen l, left_comap]
  refine (comap_mono _ (sup_le (comap_mono _ le_sup_left) (comap_mono _ le_sup_right))).trans_eq ?_
  rw [← Mat.widen_comp (k.le_add_right m) l]; ext; simp [-Mat.widen_app]

theorem const_along (F : L.Sheaf ι) : C (along σ k J F) := (C.closed _).mem_of_tendsto (tendsto_along σ F)
  (.of_forall fun _ => Class.reindex _ (Class.comap _ (Class.sup _ (σ.const_Γ _ _) (Class.left _ (σ.vanLaws.const _ _)))))

theorem reduce_bot (n) : reduce σ k J n ⊥ = (σ.van k J).right ι := by
  rw [reduce, bot_sup_eq, ← left_comap, σ.vanLaws.comap_widen]; ext; simp

theorem van_le_along (F : L.Sheaf ι) : (σ.van k J).right ι ≤ along σ k J F :=
  (reduce_bot σ 0).ge.trans (le_trans (reindex_mono (comap_mono _ (sup_le_sup_right bot_le _))) (reduce_le σ _ 0))

theorem along_bot : along σ k J (⊥ : L.Sheaf ι) = (σ.van k J).right ι := tendsto_nhds_unique (tendsto_along σ _) (by simp [reduce_bot])

theorem le_along {X : L.Sub ι} (h : C X) (o : On σ.sitesᶜ X) : X.left _ ≤ along σ k J (sheaf X) := by
  refine le_trans (le_trans ?_ (reindex_mono (comap_mono _ le_sup_left))) (reduce_le σ _ 0)
  rw [σ.Γ_const _ h o, left_eq_right]; exact reindex_mono (right_le_comap ..)

theorem along_move {g : Equiv.Perm Site} (h : ∀ s ∈ σ.sites, g s = s) (F : L.Sheaf ι) : along σ k J (move g F) = perm g (along σ k J F) :=
  tendsto_nhds_unique (tendsto_along σ _) ((((perm g).continuous.tendsto _).comp (tendsto_along σ F)).congr fun n => by
    simp [reduce, σ.Γ_move _ _ h, On.fixed (σ.vanLaws.on _ _) h])

theorem along_le_comap {G : L.Sheaf κ} {f : Mat ι κ} (d : σ.Dom F) (d' : σ.Dom G) (l : F ≤ G.comap f) :
    along σ k J F ≤ (along σ k J G).comap (f.left _) := Flag.lub_le fun n x m => reduce_le σ G n (by
  have h : σ.Γ (k + n) F ⊔ (σ.van _ J).left ι ≤ (σ.Γ (k + n) G ⊔ (σ.van _ J).left κ).comap (f.right _) :=
    sup_le ((σ.Γ_mono d (Class.comap _ d') l).trans ((σ.Γ_comap _ f d').trans_le (comap_mono _ le_sup_left)))
      ((left_le_comap _ f).trans (comap_mono _ le_sup_right))
  rw [reduce, mem_reindex, mem_comap] at m ⊢
  convert mem_comap.1 (h m) using 1
  ext p; by_cases h : p.1.1 < k <;> simp [h, ← Pi.zero_def])

variable (r : C.Regular A J)
include r

theorem excess_reduce₂ (l : ∫ v, J v ≤ k) (n) (U V : L.Sub (Fin (k + n) × ι)) :
    exc (reduce σ k J n U) (reduce σ k J n V) = exc (U ⊔ V) ((σ.van _ J).left ι) - exc V ((σ.van _ J).left ι) := by
  have le : (k : ℝ) ≤ (k + n : ℕ) := by simp
  have top : σ.van (k + n) J ⊔ σ.T _ k = ⊤ := rk_eq_card.1 (by
    have := rk_sup_add_inf (σ.van (k + n) J) (σ.T _ k)
    rw [σ.vanLaws.rk_inf_T r le, σ.vanLaws.rk_eq r, σ.rk_T k.cast_nonneg le, max_eq_left (by linarith), max_eq_left (by linarith)] at this
    rw [Nat.card_fin]; linarith)
  replace top := congrArg (Lin.Sub.left ι) top
  rw [left_sup, left_top, σ.T_nat (k.le_add_right n), left_map, left_top, sup_comm] at top
  have e {X} (l : (σ.van _ J).left ι ≤ X) := top_le_iff.1 (top.ge.trans (sup_le_sup_left l _))
  rw [reduce, reduce, excess_reindex, excess_eq_rank_sub_rank_inf₂, ← Lin.Sub.comap_inf, rk_comap, rk_comap]
  simp only [exc, e le_sup_right, e (le_inf le_sup_right le_sup_right), sup_sup_distrib_right U V]
  linarith [rk_sup_add_inf (U ⊔ (σ.van _ J).left ι) (V ⊔ (σ.van _ J).left ι)]

theorem tendsto_excess_vanishing (d : σ.Dom F) : Tendsto (fun k => exc (σ.Γ k F) ((σ.van k J).left ι)) atTop (𝓝 (lenMod J F)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa [← sub_eq_add_neg] using ((tendsto_H1 (bot_le (a := F))).comp
    (tendsto_atTop_add_const_right _ (-∫ v, J v) tendsto_natCast_atTop_atTop)).const_sub (lenMod J F)) tendsto_const_nhds
    (fun k => sub_le_iff_le_add.2 (σ.vanLaws.lenMod_le d r k)) (σ.vanLaws.excess_le_lenMod d r)

theorem excess_along₂ (l : ∫ v, J v ≤ k) (d : σ.Dom F) (d' : σ.Dom G) : exc (along σ k J F) (along σ k J G) = lenMod J (F ⊔ G) - lenMod J G := by
  have s := tendsto_excess_vanishing σ r (Class.sup _ d d')
  have t : Tendsto (fun k => exc (σ.Γ k F ⊔ σ.Γ k G) ((σ.van k J).left ι)) atTop (𝓝 (lenMod J (F ⊔ G))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using s.sub ((tendsto_H1 (bot_le (a := F ⊓ G))).comp tendsto_natCast_atTop_atTop)) s
      (fun k => sub_le_iff_le_add'.2 ((excess_triangle₄ ..).trans (add_le_add (σ.excess_sections_sup_le (k := k) d d') le_rfl))) fun _ => excess_mono₃ (σ.sup_Γ_le d d') le_rfl
  exact tendsto_nhds_unique ((((continuous_excess₃ continuous_fst continuous_snd).tendsto _).comp ((tendsto_along σ F).prodMk_nhds (tendsto_along σ G))).congr
    fun n => excess_reduce₂ σ r l n _ _) ((t.sub (tendsto_excess_vanishing σ r d')).comp (tendsto_atTop_mono (Nat.le_add_left · k) tendsto_id))

theorem excess_along_eq_integral (l : ∫ v, J v ≤ k) {B X : L.Sub ι} (b : Bdl B) (x : Bdl X) (d : σ.Dom (sheaf B)) (d' : σ.Dom (sheaf X)) :
    exc (along σ k J (sheaf B)) (along σ k J (sheaf X)) =
      ∫ t in Ioo 0 (exc B X), ∫ v, max (J v - quantile (sheaf B ⊔ sheaf X) (Nat.card ι - rk X - t) v) 0 := by
  rw [excess_along₂ σ r l d d', lenMod_sheaf r.nonneg x, ← Graphs.excMod_eq r.integrable r.nonneg b x, Graphs.excMod]
  obtain ⟨s, m, z, _⟩ := r.integrable.aefinStronglyMeasurable.exists_set_sigmaFinite
  have cut {f : L.Place → ℝ} (h : ∀ v, J v = 0 → f v = 0) : ∫ v, f v = ∫ v in s, f v :=
    (setIntegral_eq_integral_of_ae_compl_eq_zero (((ae_restrict_iff' m.compl).1 z).mono fun v e n => h v (e n))).symm
  rw [cut (by simp +contextual), integral_congr_ae (μ := volume.restrict (Ioo _ _)) (.of_forall fun t => cut (by simp +contextual)),
    ← integral_integral_swap]
  · refine integral_congr_ae (ae_restrict_of_ae ((ae_lt_quantile_iff (sheaf B ⊔ sheaf X)).mono fun v h => ?_))
    refine ((Graphs.integrableOn_excessAtDepth ..).integral_eq_integral_Ioc_meas_le (.of_forall (Graphs.excAt_nonneg _ _ _))
      (.of_forall (Graphs.excessAt_le_excess _ _ _))).trans (integral_Ioc_eq_integral_Ioo.trans (setIntegral_congr_fun measurableSet_Ioo fun t m => ?_))
    specialize h (Nat.card ι - rk X - t) (by simp only [sheafCorank, Hom.map_sup, sat_sheaf b, sat_sheaf x, exc, mem_Ioo] at m ⊢; linarith)
    have p := quantile_nonneg (sheaf B ⊔ sheaf X) (Nat.card ι - rk X - t) v
    refine (measureReal_congr (eventuallyEqSet_iff.2 ((volume.ae_ne (0 : ℝ)).mono fun a n => ?_))).trans Real.volume_real_Icc |>
      (measureReal_restrict_apply' measurableSet_Ioc).trans
    specialize h a
    simp only [mem_inter_iff, mem_ofPred_eq, Graphs.excAt_eq b x, mem_Ioc, mem_Icc]; grind
  · have i := r.integrable.integrableOn (s := s).comp_fst (volume.restrict (Ioo 0 (exc B X)))
    exact i.mono ((i.1.sub (Measurable.aestronglyMeasurable (by fun_prop))).sup aestronglyMeasurable_const) (.of_forall fun p =>
      (Real.norm_of_nonneg (le_max_right ..)).trans_le (max_le ((sub_le_self _ (quantile_nonneg ..)).trans (le_abs_self _)) (norm_nonneg _)))

end GaussianFoundations.Moduli.Regular
