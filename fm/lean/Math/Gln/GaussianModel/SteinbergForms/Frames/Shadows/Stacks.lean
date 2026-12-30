import Gln.GaussianModel.SteinbergForms.Frames.Shadows.ConstantsCommute
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.DirectIntegrals

noncomputable section

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Jets Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Variety Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α ψ : Cell G} {A B X Y Z : Ω.Sub ι} {N C Q : Ω.Sub Unit} {R : Set Site} {ε σ τ : ℝ}

section
variable (e : S.IsCell E) (a : v.field A) {u : Label Ω ℝ}
include e a

theorem hasIntegral_stack (o : u.Off A) : u.HasIntegral (v.shade E · A) (v.stack E u A) :=
  Label.hasIntegral_of_monotone (v.monotone_shade e a) fun τ V => (o V).imp fun _ h => ⟨v.on_shade e a h.1 τ, h.2⟩

theorem isJets_stack (w : u.IsUniform) (c : u.In v.const.toClass) (o : u.Off A) : v.IsJets E A (v.stack E u A) := ⟨u, w, c, v.hasIntegral_stack e a o⟩

theorem on_stack (o : u.Off A) (c : u.In (On R)) (r : On R A) : On R (v.stack E u A) := (v.hasIntegral_stack e a o).mem (On.closed R) c (v.on_shade e a r)

theorem stack_mem {F : SubField Ω} (w : u.IsUniform) (c : u.In F.toClass) (o : u.Off A) (h : ∀ τ ∈ Set.Ioo 0 1, F (v.shade E τ A)) :
    F (v.stack E u A) := ((v.hasIntegral_stack e a o).mem_iff c).2 (w.ae_mem.mono h)

theorem excess_stack_le (b : v.field B) (w : u.IsUniform) (o : u.Off A) (o' : u.Off B) : exc (v.stack E u A) (v.stack E u B) ≤ exc A B :=
  (w.exc_eq_intervalIntegral (v.hasIntegral_stack e a o) (v.hasIntegral_stack e b o')).trans_le (v.integral_excess_shade_shade_le e a b)

theorem dist_stack_le (b : v.field B) (w : u.IsUniform) (o : u.Off A) (o' : u.Off B) : dist (v.stack E u A) (v.stack E u B) ≤ dist A B :=
  add_le_add (v.excess_stack_le e a b w o o') (v.excess_stack_le e b a w o' o)

theorem excess_stack_le_acts (w : u.IsUniform) (o : u.Off A) (y : u.Off Y) : exc Y (v.stack E u A) ≤ v.acts E Y A :=
  (w.exc_eq_intervalIntegral (Label.hasIntegral_const y) (v.hasIntegral_stack e a o)).trans_le (v.integral_excess_shade_le e a Y)

theorem exists_isJets : ∃ B, v.IsJets E A B :=
  have ⟨_, r, o⟩ := exists_on A
  have ⟨_, _, w, c, _, d, i⟩ := SteinbergRankThree.IsEnergyMinimisingPair.exists_label v.rich r
  ⟨_, v.isJets_stack e a w c (i.off_of_disjoint d o)⟩

end

namespace IsJets
variable {v} (h : v.IsJets E A B) (e : S.IsCell E) (a : v.field A)
include h e a

protected theorem field : v.field B := have ⟨_, _, c, i⟩ := h; i.mem v.field.closed (fun V => v.const_le (c V)) (v.field_shade e a)

theorem rk_eq : rk B = rk A := have ⟨_, w, _, i⟩ := h; (w.rk_eq i).trans (v.integral_rk_shade e a)

protected theorem perm (g) : v.IsJets E (perm g A) (perm g B) :=
  have ⟨u, w, c, i⟩ := h
  ⟨u.image (perm g), w, fun V => v.const.perm_mem g (c V), (i.copy g).congr fun τ => (v.shade_perm e a g τ).symm⟩

omit h e a in
theorem exists_family : ∃ F : ℝ → Ω.Sub ι, (∀ t, ∃ τ ∈ Set.Ioo 0 1, F t = v.shade E τ A) ∧
    ∀ B, v.IsJets E A B → ∃ u : Label Ω ℝ, u.IsUniform ∧ u.In v.const.toClass ∧ u.HasIntegral F B := by
  refine ⟨fun t => v.shade E (if t ∈ Set.Ioo 0 1 then t else 2⁻¹) A, fun t => ⟨_, by split_ifs with h; exacts [h, by norm_num], rfl⟩,
    fun B ⟨u, w, c, i⟩ => ⟨u, w, c, ?_⟩⟩
  have j := Label.hasIntegral_of_off (i.measurable.comp_measurable (g := fun t : ℝ => if t ∈ Set.Ioo 0 1 then t else 2⁻¹)
    (.ite measurableSet_Ioo measurable_id measurable_const)) fun _ => i.off _
  rwa [w.eq j i fun t h => by simp only [Function.comp, h, ite_true]] at j

theorem le_const (c : v.const X) (l : A ≤ X) : B ≤ X := by
  obtain ⟨F, f, k⟩ := exists_family (v := v) (E := E) (A := A)
  obtain ⟨u, -, -, i⟩ := k B h
  refine (isClosed_Iic (a := X)).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨n, g, m, s, -, d⟩ := i.exists_mix p
  exact ⟨_, (Partition.mix_le_iff' _).2 fun j => inf_le_of_left_le (have ⟨τ, t, x⟩ := f (s j); x ▸ v.shade_le_const e a c l t.2), d⟩

theorem le_of_acts (z : v.acts E Y A = 0) : Y ≤ B :=
  have ⟨_, w, _, i⟩ := h
  (v.le_shade_of_acts e a z le_rfl).trans (w.le (Label.hasIntegral_const (i.off 0)) i fun _ t => v.monotone_shade e a t.1.le)

protected theorem const_le (c : v.const X) (l : X ≤ A) : X ≤ B := h.le_of_acts e a ((v.acts_const_left e a c).trans (excess_eq_zero₂.2 l))

theorem excess_eq_excess_of_const (c : v.const X) (l : A ≤ X) : exc X B = exc X A := by rw [excess_of_ge₂ l, excess_of_ge₂ (h.le_const e a c l), h.rk_eq e a]

theorem exists_auto {B'} (h' : v.IsJets E A B') (c : v.const X) (l : A ≤ X) (p : 0 < ε) :
    ∃ f : Ω.Map ι ι, v.const f.graph ∧ Function.Bijective f ∧ f.image X = X ∧ dist (f.image B) B' ≤ ε := by
  obtain ⟨F, f, k⟩ := exists_family (v := v) (E := E) (A := A)
  obtain ⟨u, w, n, i⟩ := k B h
  obtain ⟨u', w', n', i'⟩ := k B' h'
  exact SteinbergRankThree.IsEnergyMinimisingPair.exists_auto_integral v.rich i i' (Eq.trans w' (Eq.symm w)) n n' c (fun s => have ⟨τ, t, x⟩ := f s; x ▸ v.shade_le_const e a c l t.2) p

end IsJets
end SteinbergForms.Variety.Var
