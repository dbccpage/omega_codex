import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.BracketRanks

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {R Λ Ω Ω' : Type} [Sections R] [Ring Λ] {k d : ℕ} {G : Gauge Λ} {w v : ℚ} {𝓓 : Finset ℚ}

section

variable {Y : Space R} (σ : Symmetry Y d)

abbrev Row.flow (x : Row R k Ω) : Row R k Ω := ⟨x.src, x.deg / σ.c, fun ω i => σ.hom (x.q ω i)⟩

abbrev Formal.flow (P : Formal R k) : Formal R k := ⟨P.e / σ.c, Row.flow σ '' P.gen, Row.flow σ '' P.rel⟩

variable (M : Presentation R Λ k) (π : Rep R) {P P' : Formal R k}

theorem coeffs_pull : coeffs (σ.pull M) = coeffs M := funext fun _ =>
  σ.onConsts.surjective.iSup_congr _ fun _ => iSup_congr_Prop (OpHom.lies_iff σ.hom) fun _ => rfl

theorem spans_flow (A : Set (Row R k Ω)) (t) : spans M π (Row.flow σ '' A) (t / σ.c) = spans (σ.pull M) (σ.model π) A t :=
  iSup_image.trans (biSup_congr fun x _ => by simp [Row.span, coeffs_pull, Layer.lin, Grand.Variety.map_oddEmbedding, sub_div])

theorem mdl_pull_eq_turn_flow (P : Formal R k) : P.presentationModule (σ.pull M) (σ.model π) = σ.turn ((P.flow σ).presentationModule M π) := by
  have e (A : Set (Row R k P.Ω)) := funext fun t => (sub_div t P.e σ.c ▸ spans_flow σ M π A (t - P.e)).symm
  exact congr(SubquotientModule₂.mk (P.Ω → M.W) $(by funext a b s; simp [Grand.Variety.map_ev, sub_div]) $(e P.gen) $(e P.rel))

theorem mdl_flow_eq_along (P : Formal R k) : (P.flow σ).presentationModule M π = (P.presentationModule (σ.pull M) (σ.model π)).along (· * σ.c) σ.inv := by
  rw [mdl_pull_eq_turn_flow]; simp only [SubquotientModule₂.along, SubquotientModule₂.pull, mul_div_cancel_right₀ _ σ.pos.ne', σ.right]

theorem rest_flow (P : Formal R k) (A t) : (P.flow σ).rest M G A π (t / σ.c) = P.rest (σ.pull M) G A (σ.model π) t := by
  unfold Formal.rest; dsimp only; rw [← sub_div]
  refine congrArg₂ (G · ·) (spans_flow σ M π P.gen _) (congrArg₂ (· ⊔ ·) (spans_flow σ M π P.rel _) ?_)
  rw [iSup_image]; exact biSup_congr fun x _ => by simp [Layer.lin, Grand.Variety.map_oddEmbedding, sub_div]

theorem image_flow (a θ) : (Formal.image (σ.pull M) (a * σ.c) θ).flow σ = .image M a (σ.hom θ) := by
  simp [Formal.flow, Formal.image, ← range_comp, Function.comp_def, Row.flow, σ.pos.ne', σ.right, neg_div]; rfl

theorem Formal.Fits.flow (p : P.Fits (sections R) (w * σ.c)) : (P.flow σ).Fits (sections R) w :=
  have rows {A : Set (Row R k P.Ω)} (a : Rows A) : Rows (Row.flow σ '' A) := a.image (fun _ p => div_nonneg p σ.pos.le) fun _ h ω i => σ.mem_rat.2 (h ω i)
  fits_iff.2 ⟨rows p.gen, rows p.rel, forall_mem_image.2 fun x m => by dsimp only; rw [← add_div]; exact ⟨div_nonneg (p.low m).1 σ.pos.le, (div_le_iff₀ σ.pos).2 (p.low m).2⟩⟩

theorem flow_mul [Fintype Ω] (a b) (u : Ω' → Ω → R) (A : Set (Row R k Ω)) :
    (·.mul (a / σ.c - b / σ.c) fun i j => σ.hom (u i j)) '' (Row.flow σ '' A) = Row.flow σ '' ((·.mul (a - b) u) '' A) := by
  simp only [image_image, Row.mul, Row.flow, map_sum, map_mul, add_div, sub_div]

theorem Formal.Arrow.flow (f : P.Arrow P' (sections R)) : ∃ g : (P.flow σ).Arrow (P'.flow σ) (sections R), g.coker = f.coker.flow σ :=
  ⟨⟨fun i j => σ.hom (f.u i j), div_le_div_of_nonneg_right f.le σ.pos.le, fun i j => sub_div P.e P'.e σ.c ▸ σ.mem_rat.2 (f.mem i j),
    (flow_mul ..).le.trans (image_mono f.gen), (flow_mul ..).le.trans (image_mono f.rel)⟩, by simp only [coker, Formal.flow, flow_mul, image_union]⟩

theorem flow_prod : (P.prod P').flow σ = (P.flow σ).prod (P'.flow σ) := by
  have e (A : Set (Row R k P.Ω)) (B : Set (Row R k P'.Ω)) : Row.flow σ '' (Row.inl '' A ∪ Row.inr '' B) = Row.inl '' (Row.flow σ '' A) ∪ Row.inr '' (Row.flow σ '' B) := by
    simp only [image_union, image_image]; congr 2 <;> simp [funext_iff]
  exact congrArg₂ (Formal.mk _) (e ..) (e ..)

theorem Formal.Fits.twist (p : P.Fits (sections R) (w - v)) (pos : 0 ≤ v) : (P.twist v).Fits (sections R) w :=
  ⟨p.1, p.2, fun m => by constructor <;> dsimp only <;> linarith [(p.low m).1, (p.low m).2]⟩

end

variable {K : Type} [OpField K] {X : Polarised K Unit d} {M : Presentation X.Lim Λ k} {P : Formal X.Lim k} {ρ : Bool → Formal X.Lim k → ℝ}

theorem len_twist (P : Formal X.Lim k) (t) : (P.twist v).len M G t = P.len M G (t - v) := by simp only [Formal.len, SubquotientModule₂.len, SubquotientModule₂.part, sub_add_eq_sub_sub_swap]

theorem mass_twist (P : Formal X.Lim k) : P.mass M G (𝓓.image (· - v)) = (P.twist v).mass M G 𝓓 :=
  (Finset.sum_image sub_left_injective.injOn).trans (Finset.sum_congr rfl fun t _ => (len_twist P t).symm)

theorem IsBracket.twist (h : IsBracket M G 𝓓 w ρ) (pos : 0 ≤ v) : IsBracket M G (𝓓.image (· - v)) (w - v) fun i P => ρ i (P.twist v) := by
  have arrow {P P' : Formal X.Lim k} (f : P.Arrow P' (sections _)) : ∃ g : (P.twist v).Arrow (P'.twist v) (sections _), g.coker = f.coker.twist v := by
    refine ⟨⟨f.u, add_le_add f.le le_rfl, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [Formal.Arrow.coker, add_sub_add_right_eq_sub]
    exacts [f.mem, f.gen, f.rel]
  refine ⟨fun p => h.ext (p.twist pos), fun p p' e => h.prod (p.twist pos) (p'.twist pos) (congrArg (· + v) e), fun f p p' => ?_, fun f p p' z => ?_⟩ <;>
    obtain ⟨g, e⟩ := arrow f <;> simp only [mass_twist]
  · exact e ▸ h.near g (p.twist pos) (p'.twist pos)
  · exact h.quot g (p.twist pos) (p'.twist pos) fun t => by rw [e, len_twist f.coker, z]

variable [NeZero d]

theorem len_act (φ : X.Lim →ₒ X.Lim) (mem : ∀ {a s}, s ∈ (sections _).sec a → φ s ∈ (sections _).sec a)
    (moves : ∀ μ : ScaledLengthModel X, IsModel X μ.ν μ.τ (μ.𝓡.comap (.id _) φ.toRingHom) fun a b s => μ.π a b (φ s)) (const : ∀ c ∈ consts X.Lim, φ c ∈ consts X.Lim)
    (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (p : P.Fits (sections _) w) (t) : (P.along φ).len M G t = P.len M G t := by
  have q := p.along mem
  obtain ⟨μ, m, l⟩ := ((rows_union.2 ⟨q.gen, q.rel⟩).eventually.and (scaledLengthModels_top (t - P.e))).exists
  rw [Formal.len_eq fin q.finite.countable μ m l, Formal.len_eq fin p.finite.countable ⟨moves μ, fun c m => μ.full _ (const c m)⟩
    (fun x i => m (x.along φ) (i.imp (mem_image_of_mem _) (mem_image_of_mem _))) l]
  simp only [SubquotientModule₂.len, SubquotientModule₂.part, iSup_image, Row.span, map_one, Grand.Variety.map_oddEmbedding]

def Flows (σ : Symmetry X.geometry.toSpace d) : Prop := ∃ γ, ∃ h : IsAuto K γ, X.tower.Above (X.tower.map h (inv_pos.2 σ.pos)) ∧ UltraPower.map Grand.Variety.late γ = σ.inv

namespace Flows

variable {σ : Symmetry X.geometry.toSpace d} (f : Flows σ)

abbrev comapScaledLengthModel (μ : ScaledLengthModel X) : ScaledLengthModel X where
  ν := μ.ν * (σ.c⁻¹ : ℚ) ^ d
  τ := μ.τ / σ.c⁻¹
  𝓡 := μ.𝓡.comap (.mulRight σ.c⁻¹) σ.hom.toRingHom
  π := σ.model μ.π
  is := by
    obtain ⟨γ, _, above, e⟩ := f
    refine μ.is.map (fun _ => above) fun a b s m => ⟨σ.hom s, by rwa [← mul_sub, mul_comm σ.c⁻¹], by rw [termwise_const, e, σ.left], ?_⟩
    rw [termwise_const, e, inv_mul_eq_div, inv_mul_eq_div]; rfl
  full s m := by simpa [Graded.comap] using! μ.full _ (σ.const.2 m)

theorem tendsto : Tendsto f.comapScaledLengthModel (scaledLengthModels X) (scaledLengthModels X) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 fun _ h => ?_, tendsto_comap_iff.2 (tendsto_atTop.2 fun τ => (scaledLengthModels_top _).mono fun _ => (le_div_iff₀ (inv_pos.2 σ.pos)).2)⟩
  obtain ⟨F, sub, count, h⟩ := Graded.eventually_large.1 h
  exact (scaledLengthModels_ring (Graded.eventually_subset (σ.image_subset sub) (count.image _))).mono fun μ m => h _ (image_subset_iff.1 m)

variable (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞)
include f fin

theorem len (p : P.Fits (sections _) (w * σ.c)) (t) : P.len (σ.pull M) G t = σ.c ^ d * (P.flow σ).len M G (t / σ.c) := by
  have q := p.flow σ
  obtain ⟨μ, m, l, l'⟩ := ((rows_union.2 ⟨q.gen, q.rel⟩).eventually.and ((scaledLengthModels_top (t / σ.c - P.e / σ.c)).and (f.tendsto.eventually (scaledLengthModels_top (t - P.e))))).exists
  rw [Formal.len_eq fin q.finite.countable μ m l, Formal.len_eq (M := σ.pull M) fin p.finite.countable (f.comapScaledLengthModel μ)
    (fun x i => m (x.flow σ) (i.imp (mem_image_of_mem _) (mem_image_of_mem _))) l', mdl_pull_eq_turn_flow]
  generalize (P.flow σ).presentationModule M μ.π = N
  simp only [SubquotientModule₂.len, SubquotientModule₂.part, map_one, Rat.cast_inv, inv_pow, ← div_div, div_inv_eq_mul]; exact mul_comm ..

theorem mass (p : P.Fits (sections _) (w * σ.c)) : P.mass (σ.pull M) G (𝓓.image (· * σ.c)) = σ.c ^ d * (P.flow σ).mass M G 𝓓 := by
  simp only [Formal.mass, Finset.sum_image (mul_left_injective₀ σ.pos.ne').injOn, f.len fin p, mul_div_cancel_right₀ _ σ.pos.ne', Finset.mul_sum]

theorem bracket (h : IsBracket M G 𝓓 w ρ) : IsBracket (σ.pull M) G (𝓓.image (· * σ.c)) (w * σ.c) fun i P => σ.c ^ d * ρ i (P.flow σ) := by
  have pos : (0 : ℝ) < σ.c ^ d := pow_pos (Rat.cast_pos.2 σ.pos) d
  refine ⟨fun p i => ?_, fun {P P'} p p' e i => ?_, fun g p p' i => ?_, fun g p p' z i => ?_⟩
  · have := p.flow σ
    simp only [Formal.flow, image_union, ← mul_add] at this ⊢; exact mul_le_mul_of_nonneg_left (h.ext this i) pos.le
  · rw [flow_prod, h.prod (p.flow σ) (p'.flow σ) (congrArg (· / σ.c) e), mul_add]
  all_goals
    obtain ⟨g', e⟩ := g.flow σ
    have q : g.coker.Fits (sections _) (w * σ.c) := p'.change le_rfl (rows_union.2 ⟨p'.rel, p'.gen.mono g.gen⟩)
    rw [f.mass fin p, f.mass fin p']
  · rw [f.mass fin q, ← e]; linear_combination σ.c ^ d * h.near g' (p.flow σ) (p'.flow σ) i
  have := h.quot g' (p.flow σ) (p'.flow σ) (fun t => by
    have := (f.len fin q (t * σ.c)).symm.trans (z _)
    rw [mul_div_cancel_right₀ _ σ.pos.ne', ← e] at this; exact (mul_eq_zero.1 this).resolve_left pos.ne') i
  linear_combination σ.c ^ d * this

end Flows

end FormsAsCovers.Summit.Robustness
