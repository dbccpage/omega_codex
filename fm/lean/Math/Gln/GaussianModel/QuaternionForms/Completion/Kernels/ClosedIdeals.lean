import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Theorems
import Gln.GaussianModel.QuaternionForms.GlobalCurve.SmallRank

noncomputable section
namespace QuaternionForms.Kernels
open GaussianFoundations.Laurent Set Function Filter Topology MvPowerSeries Global MulOpposite
open scoped ENNReal WithPiTopology

variable {F R k ι κ B : Type} [VField F] [NRing R] [OpField k] [Ring B] [Fintype κ] {β γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {l : Filter β}

def comb (b : κ → MvPowerSeries ι B) : (κ → B) →ₛₗ[(C : B →+* MvPowerSeries ι B).op] MvPowerSeries ι B where
  toFun r := ∑ i, b i * C (r i)
  map_add' := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by simp [Finset.sum_mul, mul_assoc]

theorem comb_apply (b : κ → MvPowerSeries ι B) (r) : comb b r = ∑ i, b i * C (r i) := rfl

section
variable (G : Gauge Bᵐᵒᵖ) (b : κ → MvPowerSeries ι B) {I J : RIdeal (MvPowerSeries ι B)} {X Y : Submodule Bᵐᵒᵖ (κ → B)}

theorem along_le (h : ∀ f ∈ I, ∃ r ∈ X, f - comb b r ∈ J) (k : ∀ r ∈ Y, comb b r ∈ J) : G.along C I J ≤ G X Y := by
  refine (G.comap_apply (comb b) (X := X ⊓ (I ⊔ J).comap (comb b)) (fun _ m => m.2) fun f m => ?_).trans_le (G.mono inf_le_left k)
  obtain ⟨r, x, j⟩ := h f m
  exact ⟨r, ⟨x, by simpa using sub_mem (Submodule.mem_sup_left m) (Submodule.mem_sup_right j)⟩, j⟩

theorem le_along (h : ∀ r ∈ X, comb b r ∈ I) : G X (J.comap (comb b)) ≤ G.along C I J := by
  let f : (κ → B) →ₗ[Bᵐᵒᵖ] Gauge.Build.Down (C : B →+* MvPowerSeries ι B).op (MvPowerSeries ι B) := ⟨(comb b).toAddHom, (comb b).map_smul'⟩
  exact (G.map_left f X (J.comap (Gauge.Build.up _))).ge.trans (G.mono_left (Submodule.map_le_iff_le_comap.2 h))

end

theorem seriesRank_eq_sum_of_isBasisMod {B : Type} [NRing B] [HasRank B] [Bezout B] {J : RIdeal (PowerSeries B)} {p : κ → B} {b} (h : IsBasisMod PowerSeries.C J p b) :
    SRk ⊤ J = ∑ i, .ofReal (rkOf (p i)) := by
  refine (Rk.comap_apply (comb b) (X := .pi univ fun i => img (p i)) (by simp) fun f _ =>
    ⟨h.rem f, fun i _ => mem_img.2 ⟨_, (h.idem_rem f i).symm⟩, h.sub_rem f⟩).trans ?_
  rw [← Gauge.self_inf, show _ ⊓ _ = Submodule.pi univ fun _ : κ => (⊥ : RIdeal B) from le_antisymm (fun r m i _ => ?_) (by simp), Gauge.pi]
  · simp
  · exact ((mem_img_idem (h.idem i)).1 (m.1 i trivial)).symm.trans (h.free r m.2 i)

theorem tendsto_zero_iff {a : β → 𝒪 F} : Tendsto a l (𝓝 0) ↔ ∀ s, Tendsto (fun i => rks s (a i : F)) l (𝓝 0) := by
  simp [𝒪.tendsto_iff, TendstoM]

theorem tendsto_mid {h : β → MvPowerSeries ι (𝒪 F)} (t : Tendsto h l (𝓝 0)) (u w : β → MvPowerSeries ι (𝒪 F)) :
    Tendsto (fun i => u i * h i * w i) l (𝓝 0) := by
  classical
  simp only [WithPiTopology.tendsto_iff_coeff_tendsto, map_zero, coeff_mul, Finset.sum_mul] at t ⊢
  have (m n p : ι →₀ ℕ) : Tendsto (fun i => coeff m (u i) * coeff n (h i) * coeff p (w i)) l (𝓝 0) := tendsto_zero_iff.2 fun s =>
    squeeze_zero (by simp) (fun i => (rks_mul_int_le (𝒪.v_nonneg _) ..).trans (rks_int_mul_le (𝒪.v_nonneg _) ..)) (tendsto_zero_iff.1 (t n) s)
  intro n
  simpa using tendsto_finsetSum (Finset.HasAntidiagonal.antidiagonal n) fun a _ => tendsto_finsetSum (Finset.HasAntidiagonal.antidiagonal a.1) fun b _ => this b.1 b.2 a.2

theorem continuous_series {φ : 𝒪 F →ᵣ 𝒪 F} (c : Continuous φ) : Continuous (φ.series (σ := ι)) :=
  continuous_pi fun n => c.comp (continuous_apply n)

def cl (J : RIdeal (MvPowerSeries ι (𝒪 F))) : RIdeal (MvPowerSeries ι (𝒪 F)) := J.topologicalClosure

variable {I J : RIdeal (MvPowerSeries ι (𝒪 F))}

theorem le_cl : J ≤ cl J := J.le_topologicalClosure
theorem isClosed_cl : IsClosed (cl J : Set (MvPowerSeries ι (𝒪 F))) := J.isClosed_topologicalClosure
theorem cl_le (h : I ≤ J) (c : IsClosed (J : Set (MvPowerSeries ι (𝒪 F)))) : cl I ≤ J := I.topologicalClosure_minimal h c

theorem hull_pull {c : k →ᵣ R} {Ψ : Act R (MvPowerSeries ι (𝒪 F))} (e : k →ᵣ 𝒪 F) (z : γ) (h : ∀ q, q ⫫ z → Ψ (c q) = C (e q))
    (o : IsClosed (J : Set (MvPowerSeries ι (𝒪 F)))) : hull c (J.pull Ψ) ≤ J.pull Ψ := fun b m => by
  have (n : ℕ) : ∃ q u w, ‖q‖ ≤ 1 / (n + 1 : ℝ) ∧ Ψ b - u * C (e q) * w ∈ J := by
    obtain ⟨a, m, q, u, w, l, d⟩ := m (1 / (n + 1)) (by positivity)
    obtain ⟨g, p⟩ := exists_apart_copy q z
    obtain ⟨u, w, d⟩ := Small.through (c := c) (p := g • q) ⟨q, u, w, le_rfl, d⟩ (by simp)
    exact ⟨g • q, Ψ u, Ψ w, by rwa [rank_smul], by rwa [← h _ p, ← map_mul, ← map_mul, ← d, ← map_sub, sub_sub_cancel]⟩
  choose q u w l m using this
  have t := ((WithPiTopology.continuous_C (σ := ι)).comp e.lipschitz_field.continuous).tendsto' 0 0 (by simp)
  simpa using o.mem_of_tendsto ((tendsto_mid (t.comp (squeeze_zero_norm l tendsto_one_div_add_atTop_nhds_zero_nat)) u w).const_sub (Ψ b)) (.of_forall m)

theorem mem_powers [Fintype ι] {f : MvPowerSeries ι B} {N : ℕ} (h : ∀ m : ι →₀ ℕ, (∀ i, m i < N) → coeff m f = 0) : f ∈ ⨆ i, img (X i ^ N) := by
  classical
  suffices ∀ (s : Finset ι) (f : MvPowerSeries ι B), (∀ m : ι →₀ ℕ, (∀ i ∈ s, m i < N) → coeff m f = 0) → f ∈ ⨆ i, img (X i ^ N) from
    this .univ f (by simpa)
  intro s
  induction s using Finset.induction with
  | empty => exact fun f h => (show f = 0 from ext (by simpa using h)) ▸ zero_mem _
  | insert i s _ H =>
    intro f h
    obtain ⟨g, e⟩ : ∃ g : MvPowerSeries ι B, ∀ m, coeff m g = if m i < N then coeff m f else 0 := ⟨fun _ => _, fun _ => rfl⟩
    rw [← sub_add_cancel f g]
    exact add_mem (Submodule.mem_iSup_of_mem i (mem_img.2 (X_pow_dvd_iff.2 (by simp +contextual [e])))) (H _ (by grind))

theorem levelLE_cl [Fintype ι] (J : RIdeal (MvPowerSeries ι (𝒪 F))) : LevelLE (cl J) J := fun N s => by
  classical
  let K := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : ι => N)
  have (f : MvPowerSeries ι (𝒪 F)) : SLen (img f) (deep s ⊔ ⨆ i, img (X i ^ N)) ≤ ∑ _ : K, ∑ m : K, .ofReal (s - lenTo s (coeff m.1 f : 𝒪 F).val) := by
    have e (r : K → 𝒪 F) (m) : coeff m (comb (fun m : K => monomial m.1 1) r) = if h : m ∈ K then r ⟨m, h⟩ else 0 := by
      simp only [comb_apply, map_sum, coeff_mul_C, coeff_monomial]
      split_ifs with h
      · rw [Fintype.sum_eq_single ⟨m, h⟩] <;> grind
      · exact Finset.sum_eq_zero (by grind)
    refine (along_le Len (fun m : K => monomial m.1 1) (X := .pi univ fun _ => ⨆ m : K, img (coeff m.1 f)) (Y := .pi univ fun _ => mulϖ s ⊤)
      (fun g m => ⟨fun m => coeff m.1 g, fun n _ => ?_, Submodule.mem_sup_right (mem_powers fun m l => ?_)⟩) fun r m => ?_).trans ?_
    · obtain ⟨g, rfl⟩ := mem_img.1 m
      simp only [coeff_mul]
      exact Submodule.sum_mem _ fun a h => Submodule.mem_iSup_of_mem
        ⟨a.1, Finset.mem_Iic.2 ((Finset.HasAntidiagonal.antidiagonal.fst_le h).trans (Finset.mem_Iic.1 n.2))⟩ (by simp)
    · simp [e, show m ∈ K from Finset.mem_Iic.2 fun i => (l i).le]
    · refine Submodule.mem_sup_left (mem_deep.2 fun n => ?_)
      rw [e]; split_ifs
      exacts [mem_mulϖ_top.1 (m _ trivial), by simp]
    · rw [Gauge.pi]; gcongr
      simpa only [Len_img_mulϖ, poleAt_eq_sub_lenTo (𝒪.v_nonneg _)] using Len.iSup_le_sum (fun m : K => img (coeff m.1 f)) (mulϖ s ⊤)
  rw [← (cl J).span_eq, Gauge.span_eq_zero]
  intro f m
  have c : Continuous fun g : MvPowerSeries ι (𝒪 F) => ∑ _ : K, ∑ m : K, ENNReal.ofReal (s - lenTo s (coeff m.1 (f - g) : 𝒪 F).val) :=
    continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun m _ => ENNReal.continuous_ofReal.comp <| continuous_const.sub <|
      (𝒪.continuous_lenTo s).comp ((WithPiTopology.continuous_coeff _ m.1).comp (by fun_prop))
  refine le_zero_iff.1 ((le_on_closure (fun g j => ?_) continuousOn_const c.continuousOn m).trans (by simp))
  refine le_trans ?_ (this _)
  calc _ ≤ SLen (J ⊔ img (f - g)) (J ⊔ (deep s ⊔ ⨆ i, img (X i ^ N))) :=
        Gauge.mono _ (img_le.2 (by simpa using Submodule.add_mem_sup j (self_mem_img (f - g)))) (sup_assoc ..).ge
    _ ≤ _ := by simpa using SLen.sup_sup J (img (f - g)) J _

theorem isClosed_of_level [Fintype ι] (h : LevelClosed J) : IsClosed (J : Set (MvPowerSeries ι (𝒪 F))) :=
  isClosed_of_closure_subset (h _ (levelLE_cl J))

variable (T : SeriesSpace F)

theorem continuous_copy (g : 𝔖) : Continuous fun f : MvPowerSeries ι (𝒪 F) => g • f :=
  continuous_pi fun n => (continuous_const_smul g).comp (continuous_apply n)

theorem continuous_actOver : Continuous (T.actOver (𝒪.ofConst F)) := by
  refine continuous_of_tendsto_nhds_zero _ ?_
  have (a : 𝒪 F) : ∃ (g : 𝔖) (u w : 𝒪 F), g • a ⫫ T.frame ∧ u * g • a * w = a := by
    obtain ⟨g, p⟩ := exists_apart_copy a T.frame
    obtain ⟨_, ⟨θ, rfl⟩, -, e⟩ := CField.serves F g ∅ (fun _ => a) countable_empty (by simp)
    refine ⟨g, 𝒪.ofConst F θ⁻¹.1, 𝒪.ofConst F θ, p, ?_⟩
    rw [mul_assoc, show g • a * 𝒪.ofConst F θ = 𝒪.ofConst F θ * a from 𝒪.ext (e 0).symm, ← mul_assoc, ← map_mul]; simp
  choose g u w p e using this
  refine (tendsto_mid (h := fun a => T.actOver (𝒪.ofConst F) (g a • a)) ?_ _ _).congr fun a => by rw [← map_mul, ← map_mul, e]
  have t : Tendsto (fun a => g a • a) (𝓝 0) (𝓝[{a | a ⫫ T.frame}] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_zero_iff.2 (by simpa using tendsto_zero_iff.1 tendsto_id), .of_forall p⟩
  refine (WithPiTopology.tendsto_iff_coeff_tendsto ..).2 fun n => ?_
  simpa [T.actOver_apply, comp_def, ← PowerSeries.coeff_def rfl] using
    ((𝒪.ofConst F).lipschitz_field.continuous.tendsto _).comp ((T.continuousOn_act (n ()) 0 zero_apart).tendsto.comp t)

theorem continuous_subst {τ : Type} {φ : 𝒪 F →ₙ+* MvPowerSeries τ (𝒪 F)} (c : Continuous φ) (e : ι ↪ τ) : Continuous (Series.subst φ e) :=
  continuous_pi fun n => (continuous_finsetSum _ fun _ _ => (WithPiTopology.continuous_coeff ..).comp (c.comp (WithPiTopology.continuous_coeff ..))).congr
    fun f => (Series.coeff_subst φ e f n).symm

theorem continuous_arg {n} : ∀ y : Arg n (𝒪.ofConst F), (∀ x, y = .pt x → x.depth ≠ 0) → Continuous (T.arg y)
  | .var j, _ => (continuous_subst WithPiTopology.continuous_C (.punit j)).comp <|
    (continuous_copy (T.perm j)).comp ((continuous_actOver T).comp (continuous_const_smul _))
  | .pt x, h => WithPiTopology.continuous_C.comp (x.hom.continuous_depth (h x rfl))

theorem continuous_substIn {n} {i : Fin n} {y : Arg n (𝒪.ofConst F)} (h : y.IsSubstitutable₂ i) : Continuous (T.subst i y) :=
  (continuous_subst (continuous_arg T y (by rintro _ rfl; exact h)) _).comp (continuous_copy (T.perm i))

end QuaternionForms.Kernels
