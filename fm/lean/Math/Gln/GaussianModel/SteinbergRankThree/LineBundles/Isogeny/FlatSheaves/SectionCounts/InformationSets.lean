import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.ScalarSections
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.InformationSets.Grid
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Hartogs
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Counts
open Matrix Filter Topology Function
open scoped UpperHalfPlane ComplexOrder
variable {S ι : Type} [Ring S] [Fintype ι] [DecidableEq ι] {τ : Bool → ℍ} {A : ℕ → Twist ι} {T : Twist ι}

theorem det_re_ofReal (P : Matrix ι ι ℝ) : (Complex.ofRealHom.mapMatrix P).det.re = P.det := by rw [← RingHom.map_det]; rfl

theorem posDef_of_ofReal {P : Matrix ι ι ℝ} (h : (Complex.ofRealHom.mapMatrix P).PosDef) : P.PosDef :=
  .of_dotProduct_mulVec_pos (.ext fun i j => by simpa using h.1.apply i j) fun x z => by
    simpa [dotProduct, mulVec] using (Complex.pos_iff.1 (h.dotProduct_mulVec_pos (x := fun i => x i) (by simpa [funext_iff] using z))).1

theorem Tends.exists_matrices (h : Tends false A T) : ∃ (Q : ℕ → Bool → Matrix ι ι ℤ) (R : Bool → Matrix ι ι ℝ),
    (∀ b f, (Q b f).IsSymm ∧ A b f = (Q b f).map (↑)) ∧ (∀ f s, Tendsto (fun b : ℕ => ((s ⬝ᵥ Q b f *ᵥ s : ℤ) / b : ℝ)) atTop (𝓝 (quad (R f) s))) ∧
      T false = Complex.ofRealHom.mapMatrix (R false) ∧ Counts.schur T = Complex.ofRealHom.mapMatrix (R true - (R false)⁻¹) := by
  choose Q e using fun b f i j => Subring.mem_bot.1 (h.mem b f i j)
  have t f i j := ((h.tendsto f).apply_nhds i).apply_nhds j
  have k f : T f = Complex.ofRealHom.mapMatrix ((T f).map Complex.re) := Matrix.ext fun i j => Complex.ext rfl <| by
    simpa [comp_def, ← e, eq_comm (a := (0 : ℝ))] using (Complex.continuous_im.tendsto _).comp (t f i j)
  refine ⟨fun b f => .of (Q b f), fun f => (T f).map Complex.re, fun b f => ⟨.ext fun i j => ?_, Matrix.ext fun i j => (e b f i j).symm⟩, fun f s => ?_, k _, ?_⟩
  · simpa [← e] using (h.hermitian b f).apply i j
  · refine (tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun j _ =>
      ((Complex.continuous_re.tendsto _).comp (t f i j)).mul_const (s j : ℝ)).const_mul (s i : ℝ)).congr fun b => ?_
    simp [← e, dotProduct, mulVec, Finset.sum_div, inv_mul_eq_div, mul_div_assoc, div_mul_eq_mul_div]
  · rw [map_sub, ← k, Counts.schur, inv_eq_right_inv]
    nth_rw 1 [k false]
    rw [← map_mul, mul_nonsing_inv _ (posDef_of_ofReal (k _ ▸ h.posDef)).det_pos.ne'.isUnit, map_one]

section
variable {M : Type} [AddCommGroup M] [Module S M] [Module ℂ M] {F : Sheaf S M ι τ} {c : Bool → ι → ℂ} {Φ : (Bool → ι → ℂ) → M} {f : Bool}
  (m : Φ ∈ F.sections T c) (x : Bool → ι → ℂ) (v : ι → ℂ)
include m

theorem update_axis_mem (f i) :
    (fun y : ℂ => Φ (update x f (v + Pi.single i y))) ∈ F.Γ f (Pi.single i 1) ⌊(T f i i).re⌋ ((T f *ᵥ v) i + c f i) := by
  have e w : update x f v + Pi.single f w = update x f (v + w) := by simpa [Pi.single] using (update_add x 0 f v w).symm
  simpa [e] using m f i (update x f v)

theorem zeros_periodic (z : Φ (update x f v) = 0) (i p) : Φ (update x f (v + Pi.single i (period (τ f) p))) = 0 := by
  simpa [z] using (F.flat f (by simp)).automorphic (update_axis_mem m x v f i) p 0

theorem update_line_mem [Algebra ℂ S] [IsScalarTower ℂ S M] {Q : Matrix ι ι ℤ} (e : Q.IsSymm ∧ T f = Q.map (↑)) {s : ι → ℤ} (z : s ≠ 0) :
    (fun y : ℂ => Φ (update x f (v + fun i => s i * y))) ∈ F.Γ f s (s ⬝ᵥ Q *ᵥ s) (lineTwist Q (c f) v s) :=
  F.hartogs (Φ := fun v => Φ (update x f v)) e.1 (fun v i => by simpa [e.2, mulVec, dotProduct] using update_axis_mem m x v f i) z v

end

variable [Algebra ℂ S] [HasDim S]

variable (S τ) in
theorem Tends.information (h : Tends false A T) {r : ℝ} (l : (Counts.schur T).det.re < r) : ∀ᶠ b : ℕ in atTop, ∃ G : Finset (ι → ℂ),
    G.card ≤ r * b ^ Fintype.card ι ∧ ∀ (W : Sharp S ι τ b) c a, ∀ Φ ∈ W.F.sections (A b) c, (∀ x, x true - a ∈ G → Φ x = 0) → Φ = 0 := by
  obtain ⟨Q, R, e, lim, k, k'⟩ := h.exists_matrices
  rw [k', det_re_ofReal] at l
  refine (exists_information (τ := τ true) (β := fun b => Σ (W : Sharp S ι τ b) (c : _), W.F.sections (A b) c)
    (fun _ Φ => {v | ∀ x, Φ.2.2.1 (update x true v) = 0}) (posDef_of_ofReal (k' ▸ h.schur)) l
    (fun _ Φ v z i p x => zeros_periodic Φ.2.2.2 x v (z x) i p) fun s z u l => ?_).mono fun b ⟨G, l, k⟩ =>
    ⟨G, l, fun W c a Φ m z => funext fun x => by simpa using k ⟨W, c, Φ, m⟩ a (fun v m x => z _ (by simpa)) (x true) x⟩
  obtain ⟨t, n, l⟩ := exists_dual (u := quad (R true) s - u) (posDef_of_ofReal (k ▸ h.posDef)) z (by simp only [quad, sub_mulVec, dotProduct_sub] at *; linarith)
  filter_upwards [(((lim true s).sub_const u).mul (lim false t)).eventually_lt_const l, eventually_gt_atTop 0,
    (lim false t).eventually_const_lt (quad_pos (posDef_of_ofReal (k ▸ h.posDef)) fun z => n (by simp [z]))] with b l p q ⟨W, c, Φ, m⟩ v α _ y ap le zero x
  have := W.sharp.eq_zero (Φ := fun y w => Φ (update (update x false (x false + fun i => t i * w)) true (v + fun i => s i * y))) n
    ⟨fun _ => update_line_mem m _ v (e b true) z, fun _ => by
      simp only [update_comm Bool.false_ne_true]
      exact update_line_mem m _ _ (e b false) fun z => n (by simp [z])⟩ ap (fun j => funext fun _ => zero j _) ?_
  · simpa [← Pi.zero_def] using congrFun₂ this 0 0
  generalize s ⬝ᵥ Q b true *ᵥ s = d, t ⬝ᵥ Q b false *ᵥ t = d', s ⬝ᵥ t = a at *
  rw [div_pos_iff_of_pos_right (by positivity)] at q
  field_simp at l
  rify
  nlinarith

variable (S τ) in
theorem Tends.information_false (h : Tends false A T) {r : ℝ} (l : (T false).det.re < r) : ∀ᶠ b : ℕ in atTop, ∃ G : Finset (ι → ℂ),
    G.card ≤ r * b ^ Fintype.card ι ∧ ∀ (W : Sharp S ι τ b) c x, ∀ Φ ∈ W.F.sections (A b) c, (∀ v ∈ G, Φ (update x false v) = 0) → Φ x = 0 := by
  obtain ⟨Q, R, e, lim, k, -⟩ := h.exists_matrices
  rw [k, det_re_ofReal] at l
  refine (exists_information (τ := τ false) (β := fun b => (Σ (W : Sharp S ι τ b) (c : _), W.F.sections (A b) c) × (Bool → ι → ℂ))
    (fun _ Φ => {v | Φ.1.2.2.1 (update Φ.2 false v) = 0}) (posDef_of_ofReal (k ▸ h.posDef)) l
    (fun _ Φ => zeros_periodic Φ.1.2.2.2 _) fun s z u l => ?_).mono fun b ⟨G, l, k⟩ =>
    ⟨G, l, fun W c x Φ m z => by simpa using k (⟨W, c, Φ, m⟩, x) 0 (by simpa) (x false)⟩
  filter_upwards [(lim false s).eventually_lt_const l, eventually_gt_atTop 0] with b l p ⟨⟨W, c, Φ, m⟩, x⟩ v α _ y ap le zero
  simpa [← Pi.zero_def] using congrFun ((W.F.flat false z).eq_zero (update_line_mem m x v (e b false) z) ap
    (mod_cast ((div_le_iff₀ (by positivity)).1 l.le).trans le) zero) 0

theorem Tends.atMost_real (h : Tends false A T) : AtMost S τ A (volume T) := fun r l => by
  obtain ⟨δ, p, l⟩ := (((by fun_prop : Continuous fun δ => ((Counts.schur T).det.re + δ) * ((T false).det.re + δ)).tendsto 0).eventually_lt_const
    (u := r) (by simpa [← volume_eq h.posDef])).exists_gt
  filter_upwards [h.information S τ (lt_add_of_pos_right _ p), h.information_false S τ (lt_add_of_pos_right _ p), eventually_gt_atTop 0]
    with b ⟨G, a, k⟩ ⟨G', a', k'⟩ _ W c
  have := W.sharp.size_pos
  have := det_re_pos h.schur
  refine lt_of_le_of_lt ((div_le_iff₀ (by positivity)).2 ((realDim_le_of_injOn (C := ⊤)
    (.funLeft S W.M fun (p : G × G') f => bif f then p.1.1 else p.2.1) (by simp) fun Φ m z => ?_).trans ?_)) l
  · refine k W c 0 Φ m fun x g => k' W c x Φ m fun v g' => .trans ?_ (congrFun z (⟨_, g⟩, ⟨v, g'⟩))
    exact congrArg Φ (funext (by simp))
  rw [realDim_top_fun, Nat.card_prod, Nat.card_eq_finsetCard, Nat.card_eq_finsetCard, Nat.cast_mul]
  grw [a, a']
  exact le_of_eq (by ring)
