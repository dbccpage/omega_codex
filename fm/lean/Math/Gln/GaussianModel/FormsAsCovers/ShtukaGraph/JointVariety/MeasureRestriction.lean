import Gln.GaussianModel.AllRanks.ModeratePlaces.Existence

noncomputable section
namespace FormsAsCovers.Graph.JointVariety
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Grand Grand.Place
open QuaternionForms (Pt Entire pole consts CField Special Within)
open GaussianFoundations.Laurent (OpField)
open scoped ENNReal GaussianFoundations.Laurent

section
variable {L₀ L E : Type} [CField L₀] [CField L] [OpField E]

theorem exists_lift {A B C : Type} [OpField A] [OpField B] [OpField C] (f : A →ₒ C) (j : B →ₒ C) (h : ∀ a, ∃ b, j b = f a) :
    ∃ i : A →ₒ B, ∀ a, j (i a) = f a := by
  choose i e using h
  have inj := j.isometry.injective
  exact ⟨⟨.mk' ⟨⟨i, inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩ fun _ _ => inj (by simp [e]), fun g a => show i _ = g • i a from inj (by simp [e]),
    fun a => (j.rank_map (i a)).symm.trans (by rw [e, f.rank_map])⟩, e⟩

def restrict (ι : L₀ →ₒ L) (const : ι '' consts L₀ = consts L) (z : Special L E) : Special L₀ E :=
  have inv {a b} (m : b ∈ z.finite) (e : ι a * b = 1) : ∃ c, ι c ∈ z.finite ∧ a * c = 1 :=
    have u : IsUnit (ι a) := .of_mul_eq_one b e
    ⟨Ring.inverse a, by rwa [QuaternionForms.SubAux.map_inverse, ← mul_one (Ring.inverse _), ← e, Ring.inverse_mul_cancel_left _ _ u],
      Ring.mul_inverse_cancel _ ((QuaternionForms.SubAux.isUnit_map ι).1 u)⟩
  { finite := ⟨z.finite.toSubring.comap ι.toRingHom, fun c m => z.finite.const_mem (const.le ⟨c, m, rfl⟩), by simp⟩
    toFun a := z (ι a)
    junk := z.junk
    map_one := by simp
    map_add a b := by rw [map_add]; exact z.map_add a b
    map_mul a b := by rw [map_mul]; exact z.map_mul a b
    map_smul := by simp
    exists_inverse u := let ⟨_, m, e⟩ := z.exists_inverse u; inv m e
    resolves a := by
      obtain ⟨_, c, ρ, m, e⟩ := z.resolves (ι a)
      obtain ⟨γ, d, rfl⟩ := const.ge c
      exact ⟨γ, d, inv m (by rwa [map_sub])⟩ }

@[simp] theorem restrict_apply (ι : L₀ →ₒ L) (const) (z : Special L E) (a) : restrict ι const z a = z (ι a) := rfl

end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {β I L : Type} [Countable I] [CField L] {h : β → Height k F} {𝒰 : Ultrafilter I}

theorem exists_moderate (O : Operators (k.upow 𝒰) (bounded h 𝒰)) (ι : O.L →ₒ L) (const : ι '' consts O.L = consts L) (le : k ≤ F) (r : k.HasPackings)
    (sw : k.Swaps F) (μ : Measure (Pt (Entire L))) [IsProbabilityMeasure μ] (fin : ∀ a : L, ∀ᵐ y ∂μ, a ∈ (special y).finite) {δ M : ℝ → ℝ}
    (pos : ∀ ε > 0, 0 < δ ε ∧ 0 < M ε)
    (near : ∀ ε > 0, ∀ a, ∀ s > 0, USize h 𝒰 (O.map a).graph s (δ ε) → ∃ b, ‖ι a - b‖ ≤ ε ∧ Place.height μ b ≤ .ofReal (M ε * s)) :
    (∀ a s, USize h 𝒰 (O.map a).graph s 0 → Place.height μ (ι a) ≤ .ofReal (2 * M (1 / 4) * s)) ∧
      ∃ (S : ModeratePlaces h 𝒰) (f : _ → S.Index), Tendsto f (ae μ) (ae S.μ) ∧
        ∀ y a s, Within s s ((S.place (f y)).val (O.map a)) → Within s s (special y (ι a)) := by
  obtain ⟨x, val, sup⟩ := O.exists_points fun y => restrict ι const (special y)
  simp only [restrict_apply] at val
  have cases (f) : (∃ a, O.map a = f) ∨ ∀ y, (ValuedPoint.mk _ (x y)).val f = 0 :=
    (em (bounded h 𝒰 f.graph)).imp O.exists_map fun n _ => ValuedPoint.val_of_not fun f => n f.1
  have mod {ε} (p : 0 < ε) {a s} (u : USize h 𝒰 (O.map a).graph s (δ ε)) : ∫⁻ y, trimPole ε (special y (ι a)) ∂μ ≤ .ofReal (M ε * s) := by
    have c : Continuous fun s => ENNReal.ofReal (M ε * s) := ENNReal.continuous_ofReal.comp (by fun_prop)
    refine ge_of_tendsto (x := 𝓝[>] max s 0) ((c.tendsto' _ _ (by simp [ENNReal.ofReal_mul (pos ε p).2.le])).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t (l : max s 0 < t)
    obtain ⟨b, d, l⟩ := near ε p a t (by order) (u.mono (by order) le_rfl)
    exact (lintegral_trimPole_le fin d).trans l
  obtain ⟨d0, M0⟩ := pos (1 / 4) (by simp)
  have mean (a s) (u : USize h 𝒰 (O.map a).graph s 0) : Place.height μ (ι a) ≤ .ofReal (2 * M (1 / 4) * s) := by
    refine (height_le_of_powers fin (l := .ofReal (M (1 / 4) * s)) fun γ n c p => ?_).trans (by rw [mul_assoc, ENNReal.ofReal_mul zero_le_two, mul_comm]; simp)
    obtain ⟨γ, m, e⟩ := const.ge γ.mem
    obtain ⟨c, rfl, w⟩ : ∃ c', ι c' = c ∧ USize h 𝒰 (O.map c').graph (s * n) 0 := by
      induction p with
      | zero => exact ⟨1, by simp, by simpa using USize.const le (O.const.1 (one_mem _))⟩
      | succ g _ _ w =>
        obtain ⟨c, rfl, w⟩ := w
        refine ⟨c * g • (a - γ), by simp [e], ?_⟩
        rw [map_mul, Lin.Map.mul_eq_comp, Lin.Map.graph_comp, O.graph_smul, map_sub]
        exact (w.relComp ((u.sub (.const le (O.const.1 m))).perm g)).mono (by simp [mul_add]) (by simp)
    exact (mod (by simp) (w.mono le_rfl d0.le)).trans (by rw [← mul_assoc, ENNReal.ofReal_mul' (by simp)]; simp)
  refine ⟨mean, ⟨_, μ, fun y => ⟨_, x y⟩, le, r, sw, fun y f m => ?_, fun m n => ?_, fun f s => ?_, fun {ε} p => ⟨_, (pos ε p).1, _, (pos ε p).2, fun f s u => ?_⟩,
    ⟨2 * M (1 / 4), by positivity, fun f s u => ?_⟩⟩, id, tendsto_id, fun y a s w => (val y a).2 ▸ w⟩
  · obtain ⟨a, rfl⟩ := O.exists_map (le_bounded le m)
    rw [(val y a).1, (val y a).2]
    exact ⟨QuaternionForms.CSubring.const_mem _ (O.const.2 m), special_const (.mk (ι a) (const.le ⟨a, O.const.2 m, rfl⟩))⟩
  · obtain ⟨A, e⟩ := sup m n
    exact (ae_all_iff.2 fun i => ae_all_iff.2 fun j => fin (ι (A i j))).mono e
  · obtain ⟨a, rfl⟩ | e := cases f
    · simpa only [(val _ a).2] using lawMeasurable_special (ι a) s
    · simp [e]
  · obtain ⟨a, rfl⟩ | e := cases f
    · simpa only [(val _ a).2] using mod p u
    · simp [e, trimPole, ENNReal.ofReal_of_nonpos, p.le]
  · obtain ⟨a, rfl⟩ := O.exists_map u.bounded
    simpa only [(val _ a).2, height_eq (fin _)] using mean a s u

end FormsAsCovers.Graph.JointVariety
