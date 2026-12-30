import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.BuildingPowers

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function Filter Topology

variable [Datum] {ι κ κ' : Type} {x : κ → Pt ι} {z : Pt ι} {f : Pt ι → ℝ}

def standard (t : ι → Fin 3) : Corner ι := fun i => corner 1 (t i)

namespace Count

def colour (u : Vertex) : Fin 3 := ⟨u.type.val, u.type.val_lt⟩

@[simp] theorem colour_corner (k) : colour (corner 1 k) = k := by simp [colour, type_corner, Fin.ext_iff]

@[simp] theorem colour_smul (γ : Γ) (u : Vertex) : colour (γ • u) = colour u := by simp [colour, smul_vertex, type_smul]

def Inside (z : Pt ι) : Prop := ∀ i, support (z i) ⊆ .range (corner 1)

theorem inside_standard (t : ι → Fin 3) : Inside (standard t).pt := fun i u h => ⟨t i, by simp_all [Corner.pt, hat_pt, standard]⟩

theorem together_standard (v : κ' → ι → Fin 3) (h : ∀ k, Inside (x k)) : Together (fun j => standard (v j)) x :=
  fun i => ⟨1, by rintro u (⟨j, e⟩ | ⟨k, e⟩); exacts [⟨_, e⟩, h k i e]⟩

theorem exists_smul_mem {S} (h : IsSimplex S) : ∃ γ : Γ, ∀ u ∈ S, γ • u ∈ Set.range (corner 1) := by
  obtain ⟨s, h⟩ := h.exists_sl
  obtain ⟨γ, e⟩ := Γ.denseRange_toSL.exists_mem_open ((isOpen_iInter_of_finite fun k => isOpen_stabilizer (corner 1 k)).preimage
    (Matrix.SpecialLinearGroup.continuous_toGL.mul_const s.toGL)) ⟨s⁻¹, by simp⟩
  refine ⟨γ, fun u m => (h m).imp fun k p => ?_⟩
  rw [← p, corner_eq_smul s, smul_vertex, ← mul_smul, show unitMat γ = (Γ.toSL γ).toGL from Units.ext rfl]
  exact .symm (Set.mem_iInter.1 e k)

theorem exists_standard {v : κ' → Corner ι} (h : Together v x) :
    ∃ (γ : ι → Γ) (t : κ' → ι → Fin 3), γ • v = (fun j => standard (t j)) ∧ ∀ k, Inside ((γ • x) k) := by
  choose γ e using fun i => exists_smul_mem (h i)
  choose t p using fun j i => e i _ (.inl ⟨j, rfl⟩)
  exact ⟨γ, t, (funext₂ p).symm, fun k i u m => smul_inv_smul (γ i) u ▸ e i _ (.inr ⟨k, m⟩)⟩

open Classical in
def cornerNextToOrigin (a : ι × Fin 3) : ι → Fin 3 := update 0 a.1 a.2

theorem log_standard (t : ι → Fin 3) (i a) : ((standard t).pt i).log a = Real.logb ℓ ‖(corner 1 (t i)).pt.form a‖ := affine_pt _ _

variable [Fintype ι]

theorem Inside.expand (h : Inside z) (m : f ∈ affines ι) :
    f z - f (standard 0).pt = ∑ i, ∑ k, (f (standard (cornerNextToOrigin (i, k))).pt - f (standard 0).pt) * z i (corner 1 k) := by
  induction m using Submodule.span_induction with
  | zero => simp
  | add f g _ _ a b => simp only [Pi.add_apply, add_sub_add_comm, a, b, add_mul, Finset.sum_add_distrib]
  | smul c f _ a => simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, a, Finset.mul_sum, mul_assoc]
  | mem f m =>
    obtain ⟨i, a, -, rfl⟩ := m
    obtain ⟨y, e⟩ := (z i).out
    have k := affine_eq (smul_mem_chamber_iff.2 (e ▸ h i))
    rw [Fintype.sum_eq_single i fun j n => by simp [log_standard, cornerNextToOrigin, n.symm]]
    simp only [log_standard, cornerNextToOrigin, update_self, sub_mul, Finset.sum_sub_distrib, e]
    rw [Pos.log, e]
    exact congrArg₂ _ (k _) ((affine_const _ y).symm.trans (k _))

variable [Fintype κ] [DecidableEq κ] [Nonempty ι]

theorem Inside.eq_zero (h : Inside z) (m : AffineOn Inside f) (e : ∀ a, f (standard (cornerNextToOrigin a)).pt = 0) : f z = 0 := by
  obtain ⟨g, m, k⟩ := m
  simp only [k _ (inside_standard _)] at e
  have o : g (standard 0).pt = 0 := by convert e (Classical.arbitrary ι, 0); simp [cornerNextToOrigin]
  simpa [k z h, e, o] using h.expand m

variable (ι κ) in
theorem exists_points_determining_alternating_form : ∃ X : Set (ι × Fin 3) → κ → ι → Fin 3, ∀ K : (κ → Pt ι) → ℝ,
    (∀ x, (∀ k, Inside (x k)) → ∀ k, AffineOn Inside fun y => K (update x k y)) → (∀ x (σ : Equiv.Perm κ), K (x ∘ σ) = σ.sign • K x) →
    (∀ B, (K fun k => (standard (X B k)).pt) = 0) → ∀ x, (∀ k, Inside (x k)) → K x = 0 := by
  let Y := invFunOn Set.range {a : κ → ι × Fin 3 | Injective a}
  let p (a : ι × Fin 3) := (standard (cornerNextToOrigin a)).pt
  refine ⟨fun B k => cornerNextToOrigin (Y B k), fun K affine alt zero => ?_⟩
  have corners (a) : K (p ∘ a) = 0 := by
    by_cases h : Injective a
    · obtain ⟨k, e⟩ : Injective (Y (.range a)) ∧ Set.range (Y (.range a)) = .range a := invFunOn_pos (s := {a | Injective a}) ⟨a, h, rfl⟩
      have := alt (p ∘ Y (.range a)) ((Equiv.ofInjective a h).trans ((Equiv.subtypeEquivRight (Set.ext_iff.1 e.symm)).trans (Equiv.ofInjective _ k).symm))
      simpa [comp_def, Equiv.apply_ofInjective_symm, p, zero] using this
    · obtain ⟨i, j, e, n⟩ := not_injective_iff.1 h
      simpa [n, comp_def, Equiv.apply_swap_eq_self e, self_eq_neg] using alt (p ∘ a) (.swap i j)
  suffices ∀ (s : Finset κ) (x), (∀ k, Inside (x k)) → (∀ k ∉ s, x k ∈ Set.range p) → K x = 0 from fun x h => this .univ x h (by simp)
  intro s x h m
  induction s using Finset.induction generalizing x with
  | empty => choose a e using fun k => m k (by simp); exact funext e ▸ corners a
  | insert k s _ ih =>
    simpa using (h k).eq_zero (affine x h k) fun a => ih _ ((forall_update_iff x fun _ => Inside).2 ⟨inside_standard _, fun j _ => h j⟩) fun j n => by
      obtain rfl | e := eq_or_ne j k
      · exact ⟨a, by simp [p]⟩
      · exact update_of_ne e _ x ▸ m j (by simp [e, n])

end SteinbergRankThree.Picard.Minors.Count
