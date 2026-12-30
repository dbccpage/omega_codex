import Gln.GaussianModel.QuaternionForms.Specialisation.Points.Values
import Gln.GaussianModel.Foundations.Ultralimits.Sites

noncomputable section
namespace QuaternionForms.SpecialPoints
open GaussianFoundations GaussianFoundations.Laurent Function Lin.Sub
open GaussianFoundations.Galois (Point SitedFieldEmbedding)

variable {L : Type} [OpField L] {Λ Ω Ω' : Lin} {ι : Type} [Finite ι]

theorem isUnit_of_mul {a b : L} (h : a * b = 1) : IsUnit a :=
  isUnit_iff_rank.2 ((rank_le_one a).antisymm (by simpa [h] using rank_mul_le_left a b))

theorem mul_symm {a b : L} (h : a * b = 1) : b * a = 1 := (isUnit_of_mul h).mul_left_cancel (by simp [← mul_assoc, h])

section
variable [Sited Λ] [Sited Ω] [Sited Ω'] {a : Op Λ} {b : Op Ω}

theorem ext {x y : Point Λ Ω} (h : ∀ (ι : Type) [Finite ι] (X : Λ.Sub ι), x X = y X) : x = y := by
  obtain ⟨⟨⟨x, _⟩⟩⟩ := x; obtain ⟨⟨⟨y, _⟩⟩⟩ := y; congr; funext ι _ X; exact h ι X

def comp (y : Point Ω Ω') (x : Point Λ Ω) : Point Λ Ω' := ⟨⟨y.toLax.comp x.toLax, by simp⟩, by simp⟩

@[simp] theorem comp_apply (y : Point Ω Ω') (x : Point Λ Ω) (X : Λ.Sub ι) : comp y x X = y (x X) := rfl

theorem hasValue_smul {x : Point Λ Ω} (h : HasValue x.toSpec a b) (g : 𝔖) : HasValue x.toSpec (g • a) (g • b) := by simpa [HasValue] using h

theorem injective (φ : OpsIn L Λ) : Injective φ :=
  (injective_iff_map_eq_zero φ).2 fun a e => norm_eq_zero.1 (by rw [← φ.rank_map, e]; simp [← Op.rk_range])

theorem isUnit_map (φ : OpsIn L Λ) {a : L} : IsUnit (φ a) ↔ IsUnit a := by rw [isUnit_iff, φ.rank_map, isUnit_iff_rank]

theorem map_inverse (φ : OpsIn L Λ) {a : L} (u : IsUnit a) : φ (Ring.inverse a) = Ring.inverse (φ a) :=
  (u.map φ).mul_left_cancel (by rw [← map_mul, Ring.mul_inverse_cancel _ u, Ring.mul_inverse_cancel _ (u.map φ), _root_.map_one])

theorem exists_values (φ : OpsIn L Λ) (x : Point Λ Ω) (h : ∀ a, ∃ b, HasValue x.toSpec (φ a) b) :
    ∃ ψ : OpsIn L Ω, ∀ a, HasValue x.toSpec (φ a) (ψ a) := by
  choose f h using h
  refine ⟨⟨.mk' ⟨⟨f, (h 1).unique (by simpa using .one)⟩, fun a b => (h _).unique (by simpa using (h a).mul (h b))⟩
    fun a b => (h _).unique (by simpa using (h a).add (h b)), fun g a => (h _).unique (by rw [φ.map_smul]; exact hasValue_smul (h a) g), fun a => ?_⟩, h⟩
  obtain ⟨b, e⟩ := OpField.regular a
  exact ((h a).rank_eq (h b) (by simpa using congrArg φ e)).trans (φ.rank_map a)

theorem exists_lift (φ : OpsIn L Λ) (σ : SitedFieldEmbedding Λ Ω') (i : SitedFieldEmbedding Ω Ω') (h : ∀ a, ∃ Γ, i Γ = σ (φ a).graph) :
    ∃ ψ : OpsIn L Ω, ∀ a, i (ψ a).graph = σ (φ a).graph := by
  have k a : ∃ b : Op Ω, i b.graph = σ (φ a).graph := by
    obtain ⟨Γ, e⟩ := h a
    obtain ⟨b, rfl⟩ := (Op.exists_graph (Γ := Γ)).2 ⟨i.eq_iff.1 (by simp [e, ← Op.graph_map]), i.eq_iff.1 (by simp [e, ← Op.graph_map])⟩
    exact ⟨b, e⟩
  choose f e using k
  have m a : Op.mapHom i.toHom (f a) = Op.mapHom σ.toHom (φ a) := Op.graph_inj.1 (by simp [e])
  have j : Injective (Op.mapHom i.toHom) := fun _ _ e => by simpa using congrArg Op.graph e
  refine ⟨⟨.mk' ⟨⟨f, j ?_⟩, fun a b => j ?_⟩ fun a b => j ?_, fun g a => show f _ = g • f a from Op.graph_inj.1 (i.eq_iff.1 (by simp [e])),
    fun a => show ‖f a‖ = _ from ?_⟩, e⟩
  iterate 3 simp [-Op.mapHom_apply, m]
  simpa using congrArg (rk ·.range) (m a)

end

theorem value_tens [Tensor Λ] [Tensor Ω] (x : Point Λ Ω) {κ : Type} [Finite κ] {S} {X : Λ.Sub ι} {Y : Λ.Sub κ} (h : On S X) (k : On Sᶜ Y) :
    x (X.tens Y) = (x X).tens (x Y) :=
  eq_of_le_of_rk_le (by simpa [tens] using x.inf_le (X.left κ) (Y.right ι)) (by simp [Tensor.rk_tens h k, Tensor.rk_tens (x.on h) (x.on k)])

variable (Λ) in
theorem exists_complete [Tensor Λ] : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω), Nonempty (SitedFieldEmbedding Λ Ω) :=
  let ⟨K, _, U, _⟩ := Ultra.exists_tensor (Filter.hyperfilter ℕ) fun _ => Λ
  ⟨K, _, Ultra.complete U, ⟨U.diag, U.diag_perm⟩⟩

theorem exists_fEmb [Tensor Λ] (φ : OpsIn L Λ) : ∃ σ : SitedFieldEmbedding (lin L) Λ, ∀ a, σ (toOp L a).graph = (φ a).graph := by
  obtain ⟨Ω, _, _, ⟨i⟩⟩ := exists_complete Λ
  obtain ⟨ψ, e⟩ := exists_values (φ.comp (ofOp L)) i.toPoint fun a => ⟨_, (Op.graph_map i.toHom _).symm⟩
  obtain ⟨σ, h⟩ := exists_partialFieldEmb_graph_eq (.id (Op (lin L))) ψ.toRingHom (.id _) ψ.rank_map (by simp) fun g x => ⟨g • x, by simp⟩
  have m {ι : Type} [Finite ι] := mem_of_graphs (ι := ι) (generated_self (RingHom.id (Op (lin L))))
  let τ : SitedFieldEmbedding (lin L) Ω := ⟨σ.compEmb (.id _) fun _ _ => m, fun g X => σ.map_perm g (m X)⟩
  replace h (a : Op (lin L)) : i (φ (ofOp L a)).graph = τ a.graph := (e a).trans (h a).symm
  clear_value τ
  have l {ι : Type} [Finite ι] (X : (lin L).Sub ι) : ∃ Y, i Y = τ X :=
    (mem_of_graphs (P := (Class.image i.toHom ⊤).preimage τ.toHom) (fun a => ⟨_, trivial, h a⟩) X).imp fun _ => And.right
  choose F f using @l
  exact ⟨⟨⟨.mk' @F (fun _ _ => i.eq_iff.1 (by simp [f])) (fun _ _ => i.eq_iff.1 (by simp [f])) fun _ _ => i.eq_iff.1 (by simp [f]),
    fun X => show rk (F X) = _ by simpa using congrArg rk (f X)⟩, fun g X => show F _ = perm g (F X) from i.eq_iff.1 (by simp [f])⟩,
    fun a => show F _ = _ from i.eq_iff.1 (by simp [f, ← h])⟩

end QuaternionForms.SpecialPoints
