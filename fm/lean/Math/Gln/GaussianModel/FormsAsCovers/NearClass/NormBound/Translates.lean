import Gln.GaussianModel.FormsAsCovers.NearClass.NormBound.PatchNorm

noncomputable section
namespace FormsAsCovers.Near
open Tests Space Sheaves Filter
open MvPolynomial (X C aeval rename)
variable {P : Type} (T : Sheaves P) (φ : P ≃ P) {c : ℝ} (pos : 0 < c) {Y : Space P} {u v z W : P → ℝ} {R a : ℝ}

def move : (P → ℝ) ≃ₗ[ℝ] P → ℝ := (LinearEquiv.funCongrLeft ℝ ℝ φ).trans (.smulOfNeZero ℝ _ c pos.ne')

theorem move_eq : move φ pos u = c • u ∘ φ := rfl
theorem move_apply (p) : move φ pos u p = c * u (φ p) := rfl
theorem move_mono : Monotone (move φ pos) := fun _ _ l _ => mul_le_mul_of_nonneg_left (l _) pos.le
theorem move_nonneg (l : 0 ≤ u) : 0 ≤ move φ pos u := by simpa using move_mono φ pos l
@[simp] theorem move_inf : move φ pos (u ⊓ v) = move φ pos u ⊓ move φ pos v := funext fun _ => mul_min_of_nonneg _ _ pos.le
@[simp] theorem move_sup : move φ pos (u ⊔ v) = move φ pos u ⊔ move φ pos v := funext fun _ => mul_max_of_nonneg _ _ pos.le

abbrev movedObjects : Objects P :=
  ⟨T.Ob, T.Ext, T.mass, fun D => T.Kills (move φ pos D), fun u => T.twist (move φ pos u), fun D => T.cone (move φ pos D),
    T.Nef.comap (move φ pos).toLinearMap, (move φ pos).symm T.H, T.C⟩

variable {T φ pos}

theorem moved_div : u ∈ (movedObjects T φ pos).Div ↔ move φ pos u ∈ T.Div := by
  simp only [Objects.Div, mem_span_cone, PointedCone.mem_comap, LinearEquiv.coe_coe, map_add]
  exact ((move φ pos).surjective.exists (p := fun v => v ∈ T.Nef ∧ v + move φ pos u ∈ T.Nef)).symm

theorem moved_eff (e : (movedObjects T φ pos).Eff u) : T.Eff (move φ pos u) := ⟨moved_div.1 e.1, move_nonneg _ _ e.2⟩
theorem moved_dom : (movedObjects T φ pos).Dom R u ↔ T.Dom R (move φ pos u) := by simp [Objects.Dom]
theorem moved_liesOn : (movedObjects T φ pos).LiesOn u = T.LiesOn (move φ pos u) := by ext; simp [Objects.LiesOn]

theorem moved_built {Q M} (h : T.Built Q a M) : (movedObjects T φ pos).Built Q a M := by
  induction h with
  | zero z l => exact .zero z l
  | of q l => exact .of q l
  | ext t _ _ l x y => exact .ext t x y l

variable (T φ pos) in
abbrev moved : Sheaves P where
  T := movedObjects T φ pos
  one_le := T.one_le
  nef := by simpa using T.nef
  absorbs h := by simpa using T.absorbs h
  rotate t := (T.rotate t).imp fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2 _⟩
  mass_nonneg := T.mass_nonneg
  mass_ext := T.mass_ext
  ext_zero := T.ext_zero
  kills_zero := by simpa using @T.kills_zero
  kills_mono k l := T.kills_mono k fun _ q => mul_le_mul_of_nonneg_left (l _ (pos_of_mul_pos_right q pos.le)) pos.le
  kills_ext t p q k l := by simpa using T.kills_ext t (move_nonneg φ pos p) (move_nonneg φ pos q) k l
  kills_inf e f d k l := by simpa using T.kills_inf (moved_eff e) (moved_eff f) (by simpa using moved_div.1 d) k l
  twist_zero := by simpa using T.twist_zero
  twist_add d e := by simpa using T.twist_add (moved_div.1 d) (moved_div.1 e)
  ext_twist _ := T.ext_twist _
  kills_twist _ := T.kills_twist _
  koszul h := by simpa using T.koszul h
  mass_twist l h k := T.mass_twist l (by simpa using h) (by simpa using k)
  ext_cone e := by simpa using T.ext_cone (moved_eff e)
  kills_cone e := by simpa using T.kills_cone (moved_eff e)
  cone_add e f := by simpa using T.cone_add (moved_eff e) (moved_eff f)
  cone_twist e d := T.cone_twist (moved_eff e) (moved_div.1 d)
  cone_comm e f := T.cone_comm (moved_eff e) (moved_eff f)
  cone_ext e := T.cone_ext (moved_eff e)
  cut {R M k D} l z m d x := moved_built (by
    simpa [Objects.cost] using T.cut (D := fun i => move φ pos (D i)) l (by simpa) ((move_mono φ pos).comp m) (fun i l => moved_dom.1 (d i l)) x)
  layers h k l := moved_built (T.layers (by simpa using h) (by simpa using k) (moved_liesOn ▸ l))
  glue e f := by simp only [moved_liesOn, map_add]; exact T.glue (moved_eff e) (moved_eff f)

theorem Rules.moved {C K} (r : Rules T C K) : Rules (moved T φ pos) C K := by
  have inh {M N} (i : Inherits T M N) : Inherits (Near.moved T φ pos) M N := fun G p d => i (move_nonneg _ _ p) (moved_dom.1 d)
  refine ⟨r.const, r.one_le, fun h k l => r.segre h k (by simpa using l), fun e => r.summand (moved_eff e), fun {ι _ D M} p d k => moved_built ?_,
    fun p d n a add x y => r.even (move_nonneg _ _ p) (moved_dom.1 d) n a add (fun N i l => x N (inh i) (moved_liesOn ▸ l)) fun N i => by simpa using y N (inh i)⟩
  exact (r.cut (fun i => move_nonneg φ pos (p i)) (fun s => by simpa using moved_dom.1 (d s)) (by simpa using k)).mono fun _ => And.imp_left inh

theorem moved_op (ζ : Poly P) : (moved T φ pos).op ζ = T.op (rename (move φ pos) ζ) := by
  have e u : (moved T φ pos).act ((moved T φ pos).shift u) = T.act (T.shift (move φ pos u)) := by
    by_cases h : u ∈ (moved T φ pos).Div
    · exact LinearMap.ext fun χ => funext fun M => (act_shift h).trans (act_shift (moved_div.1 h)).symm
    · simp only [shift, h, mt moved_div.2 h, ↓reduceDIte, map_one]
  refine congr($(MvPolynomial.algHom_ext (f := (moved T φ pos).op) (g := T.op.comp (rename (move φ pos))) fun u => ?_) ζ)
  simp only [AlgHom.comp_apply, MvPolynomial.rename_X, op_X, log, todd, map_mul, ← Polynomial.aeval_algHom_apply, map_sub, map_one, e, map_neg]

theorem liesOn_move : T.LiesOn (move φ pos u) = T.LiesOn (u ∘ φ) :=
  funext fun _ => propext ⟨fun h => Objects.LiesOn.of_smul (c := c) h, fun h => h.of_le c⁻¹ (by simp [move_apply, pos.ne'])⟩

variable (T φ pos) in
def HasDegree (ζ : Poly P) (d : ℕ) : Prop :=
  Ideal.Quotient.mk T.thick_top.null (rename (move φ pos) ζ) = Ideal.Quotient.mk _ (C c) ^ d * Ideal.Quotient.mk _ (rename (· ∘ φ) ζ)

theorem hasDegree_X (d : u ∘ φ ∈ T.Div) : HasDegree T φ pos (X u) 1 := by
  rw [HasDegree, pow_one, ← map_mul, Ideal.Quotient.eq, IsThick.mem_null]
  intro _ χ t M m
  simp [move_eq, thick_top.op_X_smul t m d]

theorem HasDegree.mul {ζ ξ d e} (h : HasDegree T φ pos ζ d) (k : HasDegree T φ pos ξ e) : HasDegree T φ pos (ζ * ξ) (d + e) := by
  simp only [HasDegree, map_mul] at *; rw [h, k]; ring

theorem hasDegree_theta (k) (d : u ∘ φ ∈ T.Div) (e : v ∘ φ ∈ T.Div) : HasDegree T φ pos (theta k u v) (k - 1) := by
  simp only [HasDegree, theta, geom, map_sum, map_mul, map_pow, map_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i m => ?_
  obtain ⟨j, x⟩ := exists_add_of_le (Nat.le_sub_one_of_lt (Finset.mem_range.1 m))
  rw [hasDegree_X d, hasDegree_X e, x, Nat.add_sub_cancel_left]; ring

theorem HasDegree.deepNorm {ζ d Q} (h : HasDegree T φ pos ζ d) (ez : z ∘ φ = z) (eW : W ∘ φ = W) :
    DeepNorm (moved T φ pos) z W Q ζ (c ^ d * a) ↔ DeepNorm T z W Q (rename (· ∘ φ) ζ) a := by
  rw [HasDegree, ← map_pow, ← map_pow, ← map_mul, Ideal.Quotient.eq, IsThick.mem_null] at h
  have test {n χ} : (moved T φ pos).IsTest (fun _ => True) n χ ↔ T.IsTest (fun _ => True) n χ := ⟨fun t => ⟨t.1, t.2, t.3⟩, fun t => ⟨t.1, t.2, t.3⟩⟩
  have deep (l : ℝ) : (W - l • z) ∘ φ = W - l • z := congr($eW - l • $ez)
  simp only [DeepNorm, NormOn, test, moved_liesOn, liesOn_move, deep]
  refine eventually_congr (.of_forall fun l => forall₅_congr fun n χ t M _ => ?_)
  have := h t (M := M) trivial
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero, op_mul, op_C] at this
  rw [moved_op, this, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity), mul_assoc, mul_assoc, mul_le_mul_iff_right₀ (by positivity), mul_assoc]

theorem NormOn.mono {Q ζ b} (h : NormOn T Q ζ a) (l : a ≤ b) : NormOn T Q ζ b := fun _ _ t M m => by
  have := t.nonneg; have := T.mass_nonneg M; grw [h t m, l]

theorem DeepNorm.mono {Q ζ b} (h : DeepNorm T z W Q ζ a) (l : a ≤ b) : DeepNorm T z W Q ζ b := Eventually.mono h fun _ h => h.mono l

variable (Y z W) in
structure IsSymmetry (φ : P ≃ P) : Prop where
  convex (u : P → ℝ) : u ∘ φ ∈ Y.Convex ↔ u ∈ Y.Convex
  fibre : z ∘ φ = z
  band : W ∘ φ = W

theorem IsSymmetry.div (h : IsSymmetry Y z W φ) (d : u ∈ Y.Div) : u ∘ φ ∈ Y.Div :=
  let ⟨v, a, b⟩ := mem_span_cone.1 d; mem_span_cone.2 ⟨_, (h.convex v).2 a, (h.convex _).2 b⟩

variable {Λ : Type} [PseudoMetricSpace Λ] {k : ℕ} {D e m ξ η : P → ℝ} {α β : Fin k → P → ℝ} {g : P → Λ}

theorem IsThom.hasDegree {Θ} (thom : IsThom Y k z ξ η Θ) (sym : IsSymmetry Y z W φ) (dξ : ξ ∈ Y.Div) (dη : η ∈ Y.Div) :
    ∀ᶠ T in Y.rich, HasDegree T φ pos Θ (k - 1) := by
  obtain ⟨γ, -, deg, rfl⟩ := thom
  filter_upwards [eventually_div (sym.div dξ), eventually_div (sym.div dη),
    γ.support.eventually_all.2 fun s _ => s.support.eventually_all.2 fun u _ => eventually_div (sym.div u.2)] with T dξ dη d
  rw [HasDegree, γ.as_sum]
  simp only [map_add, map_sum, mul_add, Finset.mul_sum]
  refine congr($(hasDegree_theta k dξ dη) + $(Finset.sum_congr rfl fun s m => ?_))
  simp only [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X Subtype.val]
  rw [Finset.prod_congr rfl fun u n => congrArg (· ^ s u) (hasDegree_X (pos := pos) (d s m u n))]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← deg.degree_eq_sum_deg_support m]
  ring

def patchClass (Θ : Poly P) (D e : P → ℝ) (g : P → Λ) (w : Weight Λ) : Poly P := X (weigh g w (D ⊓ e)) * Θ

theorem IsTube.deepNorm_moved (π : IsTube Y z W D e m g ξ η α β) {Θ} (thom : IsThom Y k z ξ η Θ) (h : IsBand Y z W) (C : ℕ) (K : ℝ) :
    ∃ B > 0, ∃ H ∈ Y.Convex, ∀ φ (V : P → ℝ) (w : Weight Λ), IsSymmetry Y z W φ → -V ∈ Y.Convex → (∀ x, |w x| ≤ 1) →
    (∀ p, 0 < e p → w (g p) ≠ 0 → W p ≤ e p + m p) → weigh g w (D ⊓ e) ∈ Y.Div → ∀ R ≥ (1 : ℝ),
    ∀ᶠ T in Y.rich, Rules T C K → R • T.H - H ∘ φ ∈ T.Nef → T.Dom R (weigh g w (D ⊓ e) ∘ φ) → ∀ s > 0, T.Dom s z →
      DeepNorm T z W (T.LiesOn (V ∘ φ)) (X (D ∘ φ)) s →
      DeepNorm T z W (fun M => T.LiesOn z M ∧ KilledByDominatedDivisor T 1 ((e ⊓ m) ∘ φ) M) (rename (· ∘ φ) Θ) s →
      DeepNorm T z W (fun M => T.LiesOn z M ∧ T.LiesOn (V ∘ φ) M) (rename (· ∘ φ) (patchClass Θ D e g w)) s →
      DeepNorm T z W (T.LiesOn (V ∘ φ)) (rename (· ∘ φ) (patchClass Θ D e g w)) (B * R ^ (1 + (k - 1)) * s) := by
  obtain ⟨B, pB, H, cH, main⟩ := π.deepNorm h thom C K
  refine ⟨B, pB, H, cH, fun φ V w sym cV le band du R one => ?_⟩
  have pos : 0 < R⁻¹ := by positivity
  have lim : Tendsto (moved · φ pos) Y.rich Y.rich := le_countableGenerate_iff_of_countableInterFilter.2 <| Set.forall_mem_image.2 fun u c =>
    (eventually_nef ((sym.convex u).2 c)).mono fun T => T.Nef.smul_mem pos.le
  filter_upwards [lim.eventually (main V w cV le band du), eventually_div (sym.div π.div.1), thom.hasDegree (pos := pos) sym π.edge.left.div
    π.edge.right.div] with T main dD degree r n dom s ps dz x₁ x₂ x₃
  replace x₂ : DeepNorm T z W (fun M => T.LiesOn z M ∧ KilledByDominatedDivisor (moved T φ pos) 1 (e ⊓ m) M) (rename (· ∘ φ) Θ) s :=
    Eventually.mono x₂ fun _ x _ _ t M ⟨⟨on, G, p, d, k, l⟩, deep⟩ => x t ⟨⟨on, _, move_nonneg φ pos p, moved_dom.1 d, k, by
      simpa only [moved_liesOn, liesOn_move] using l⟩, deep⟩
  have inv := inv_le_one_of_one_le₀ one
  have up {ζ d Q} (x : HasDegree T φ pos ζ d) (y : DeepNorm T z W Q (rename (· ∘ φ) ζ) s) : DeepNorm (moved T φ pos) z W Q ζ s :=
    ((x.deepNorm sym.fibre sym.band).2 y).mono (mul_le_of_le_one_left ps.le (pow_le_one₀ pos.le inv))
  have deg : HasDegree T φ pos (patchClass Θ D e g w) _ := (hasDegree_X dom.div).mul degree
  simp only [moved_liesOn, liesOn_move, sym.fibre, moved_dom] at main
  refine (deg.deepNorm sym.fibre sym.band).1 ((main r.moved ?_ ?_ s ps ?_ (up (hasDegree_X dD) (by simpa)) (up degree x₂) (up deg x₃)).mono
    (by rw [inv_pow]; apply le_of_eq; field_simp))
  · rw [PointedCone.mem_comap, LinearEquiv.coe_coe, map_sub, LinearEquiv.apply_symm_apply, move_eq]
    simpa [smul_sub, inv_smul_smul₀ (inv_pos.1 pos).ne'] using T.Nef.smul_mem pos.le n
  · exact (dom.smul (abs_of_pos pos).le).mono inv_mul_le_one
  · rw [move_eq, sym.fibre]; simpa using dz.smul ((abs_of_pos pos).trans_le inv)

end FormsAsCovers.Near
