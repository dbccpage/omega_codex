import Gln.GaussianModel.SteinbergRankThree.Labels.NormalBasis.Trivialisation

noncomputable section

namespace SteinbergRankThree.NormalBasis
open GaussianFoundations GaussianFoundations.Galois Maass MeasureTheory ProbabilityTheory Filter Lin.Map
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] {ι κ ι' κ' : Type} [Finite ι] [Finite κ] [Finite ι'] [Finite κ'] {ε ε' : ℝ}

def Close (ε : ℝ) (f g : Ω.Map ι κ) : Prop := rk (f - g).range ≤ ε

namespace Close
variable {f g j : Ω.Map ι κ} (h : Close ε f g)
include h

theorem symm : Close ε g f := by unfold Close at *; linarith [dist_graph f g, dist_graph g f, dist_comm f.graph g.graph]

theorem trans {δ} (h' : Close ε' g j) (l : ε + ε' ≤ δ) : Close δ f j := by
  unfold Close at *; linarith [dist_graph f g, dist_graph g j, dist_graph f j, dist_triangle f.graph g.graph j.graph]

theorem comp {f' g' : Ω.Map ι' κ'} (a : Ω.Map κ κ') (b : Ω.Map ι' ι) (e : ∀ x, f' x - g' x = a (f (b x)) - a (g (b x))) : Close ε f' g' := by
  rw [Close, show f' - g' = a.comp ((f - g).comp b) from Lin.Map.ext (by simpa), Lin.Map.range, image_comp, image_comp]
  exact (a.rk_image_le _).trans ((rk_mono (image_mono _ le_top)).trans h)

theorem map (φ : SitedFieldEmbedding Ω Ω) : Close ε (φ.onMap f) (φ.onMap g) := by rw [Close, ← φ.rk_eq, Hom.map_image] at h; simpa [Close] using h

end Close

variable {Γ H : Type} [Group Γ] [MulAction Γ H] [TopologicalSpace H] [MeasureSpace H] {k : SubField Ω} {ρ : Γ → SitedFieldEmbedding Ω Ω} {Z₀ Z : Set H}
  {e : Set H → Ω.Map Unit Unit}

namespace Frame
variable (F : Frame volume[|Z₀] ρ ε)

variable (e) in
def Fits (Z : Set H) : Prop := F.N Z ≤ ((e Z).comp F.t).ker

variable (e) in
def move (γ : Γ) : Ω.Map Unit Unit := (e (γ • Z₀)).comp (((ρ γ).onMap F.t).comp F.u)

variable {F} (c : IsCut (fun a : Ω.Map Unit Unit => rk a.range) volume[|Z₀] e)
include c

omit [TopologicalSpace H] in
theorem Fits.factor (h : F.Fits e Z) (m : MeasurableSet Z) {f : Ω.Map _ Unit} (l : F.N Z ≤ f.ker) :
    Close (2 * ε) f (f.comp (F.u.comp ((e Z).comp F.t))) := by
  have i : Close ε 1 (F.t.comp F.u) := Close.symm F.inverse
  let t := (e Z).comp F.t
  have a : Close ε (t.comp (1 - F.u.comp t)) 0 := i.comp (e Z) t (by simp [t, cut_cut c m m])
  have b : Close ε (e Z) (t.comp F.u) := i.comp (e Z) 1 (by simp [t])
  rw [Close, sub_zero, Lin.Map.range, image_comp, rk_image] at a
  replace b := (excess_image_le_rk_sub ..).trans b
  rw [Close, show f - f.comp (F.u.comp t) = f.comp (1 - F.u.comp t) by simp [comp_sub], Lin.Map.range, image_comp, rk_image]
  grw [excess_triangle₄ _ t.ker, a, ← l, excess_of_ge₂ h]
  have n := F.corank Z
  rw [excess_of_ge₂ le_top, rk_top, ← c.rank_eq m] at n
  rw [image_comp] at b
  linarith [t.rk_ker_add_range, rk_le_rk_add_excess (e Z).range (t.image F.u.range), rk_mono (t.image_mono (le_top (a := F.u.range)))]

variable [MeasurableConstSMul Γ H] [SMulInvariantMeasure Γ H volume] (m₀ : MeasurableSet Z₀) (fix : ∀ γ Z, (ρ γ).onMap (e Z) = e Z)
  {l : Filter (Frame volume[|Z₀] ρ ε)} (fits : ∀ {Z}, MeasurableSet Z → ∀ᶠ F in l, F.Fits e Z)
include m₀ fix fits
omit [TopologicalSpace H]

theorem move_comp (γ : Γ) (m : MeasurableSet Z) :
    ∀ᶠ F in l, Close (2 * ε) ((e (γ • Z) * e (γ • Z₀)).comp ((ρ γ).onMap F.t)) ((e (γ • Z) * F.move e γ * e Z).comp F.t) := by
  filter_upwards [fits m, fits ((m.inter m₀).const_smul γ)] with F a b
  refine a.factor c m ((F.map γ Z (γ • (Z ∩ Z₀)) (Measure.le_iff.2 fun s n => ?_)).trans ?_)
  · rw [Measure.map_apply (measurable_const_smul γ) n, Measure.restrict_apply n, Measure.restrict_apply' m, cond_apply m₀, cond_apply m₀,
      ← measure_preimage_smul volume γ (Z₀ ∩ _)]
    exact mul_le_mul_right (measure_mono fun g => by simp +contextual) _
  · simpa [fix, Set.smul_set_inter, c.inter (m.const_smul γ) (m₀.const_smul γ)] using (ρ γ).mono b

theorem move_cut (γ : Γ) (m : MeasurableSet Z) : ∀ᶠ F in l, Close (6 * ε) (F.move e γ * e Z) (e (γ • Z) * F.move e γ) := by
  have key {Z} (m : MeasurableSet Z) : ∀ᶠ F in l, Close (3 * ε) (e (γ • Z) * F.move e γ) (e (γ • Z) * F.move e γ * e Z) :=
    (move_comp c m₀ fix fits γ m).mono fun F a => .trans (g := e (γ • Z) * F.move e γ * e Z * F.t.comp F.u) (a.comp 1 F.u fun _ => rfl)
      (Close.comp F.inverse (e (γ • Z) * F.move e γ * e Z) 1 fun _ => rfl) (by linarith)
  filter_upwards [key m, key m.compl] with F a b
  refine .trans (b.comp 1 1 fun x => ?_) a.symm (by linarith)
  simp [Set.smul_set_compl, cut_compl c m, cut_compl c (m.const_smul γ)]; abel

theorem move_mul (mul : ∀ γ δ, ρ (γ * δ) = (ρ δ).comp (ρ γ)) (γ δ : Γ) :
    ∀ᶠ F in l, Close (14 * ε) ((ρ δ).onMap (F.move e γ) * F.move e δ) (F.move e (γ * δ) * e (δ⁻¹ • Z₀)) := by
  filter_upwards [move_cut c m₀ fix fits γ (m₀.const_smul δ), move_comp c m₀ fix fits γ .univ,
    move_cut c m₀ fix fits (γ * δ) (m₀.const_smul δ⁻¹)] with F a b d
  have t : (ρ (γ * δ)).onMap F.t = (ρ δ).onMap ((ρ γ).onMap F.t) := graph_injective (by simp only [← Hom.map_graph, mul]; rfl)
  have : Close (8 * ε) ((F.move e γ * e (δ • Z₀)).comp F.t) ((e (γ • δ • Z₀) * e (γ • Z₀)).comp ((ρ γ).onMap F.t)) :=
    .trans (g := (e (γ • δ • Z₀) * F.move e γ).comp F.t) (a.comp 1 F.t fun _ => rfl) (b.symm.comp (e (γ • δ • Z₀)) 1 (by simp [c.univ])) (by linarith)
  refine .trans ((this.map (ρ δ)).comp 1 F.u ?_) d.symm (by linarith)
  simp [move, fix, t, ← mul_smul, cut_cut c (m₀.const_smul _) (m₀.const_smul _), Set.inter_comm]

end Frame

instance : NormalBases where
  out {Γ H} _ _ _ _ T Ω _ _ k ρ Z₀ e s 𝒵 ε h w c const p := by
    obtain ⟨d⟩ := T
    have := cond_isProbabilityMeasure_of_finite w.pos (measure_ne_top_of_subset subset_closure w.bounded.measure_ne_top)
    have m₀ := w.measurable
    have fix (γ Z) : (ρ γ).onMap (e Z) = e Z := graph_injective (by rw [← Hom.map_graph]; exact h.fix γ (const Z))
    choose F f using fun 𝒮 : Finset {Z : Set H // MeasurableSet Z} => exists_frame h d c (fun Z : 𝒮 => Z.1.2) (by positivity : 0 < ε / 14)
    have fits {Z} (m : MeasurableSet Z) : ∀ᶠ F in atTop.map F, F.Fits e Z :=
      eventually_map.2 <| (eventually_ge_atTop {⟨Z, m⟩}).mono fun 𝒮 l => f 𝒮 ⟨⟨Z, m⟩, Finset.singleton_subset_iff.1 l⟩
    obtain ⟨F, a⟩ := (s.eventually_all.2 fun γ _ => (𝒵.eventually_all.2 fun Z _ => eventually_imp_distrib_left.2
      (Frame.move_cut (Z := Z) c m₀ fix fits γ)).and (s.eventually_all.2 fun δ _ => Frame.move_mul c m₀ fix fits h.mul γ δ)).exists
    have one : 1 = e Z₀ := by rw [← sub_eq_zero, ← cut_compl c m₀]; exact cut_null c m₀.compl (by simp [cond_apply m₀])
    have t : (ρ 1).onMap F.t = F.t := graph_injective (by rw [← Hom.map_graph, h.one]; rfl)
    exact ⟨F.move e, by simpa [Frame.move, ← one, t] using F.inverse.trans (by linarith : _ ≤ ε), fun γ m =>
      ⟨fun Z n o => le_trans ((a γ m).1 Z n o) (by linarith), fun δ n => le_trans ((a γ m).2 δ n) (by linarith)⟩⟩

end SteinbergRankThree.NormalBasis
