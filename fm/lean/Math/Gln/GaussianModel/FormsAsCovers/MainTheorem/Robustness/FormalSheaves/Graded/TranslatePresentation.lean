import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.FilteredRank

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Grading
open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer hiding lies_inv
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {Λ : Type} [Ring Λ] {k : ℕ} {G : Gauge Λ} {a b t w u : ℚ} {D e : Fin k → ℚ}

section
variable {R : Type} [Sections R] {q : Fin k → Fin k → R} {θ : R}

abbrev relRows (D : Fin k → ℚ) (q : Fin k → Fin k → R) : Set (Row R k Unit) := range fun r => ⟨some r, D r, fun _ => q r⟩

theorem rows_rel (p : ∀ r, 0 ≤ D r) (m : ∀ r i, q r i ∈ (sections R).sec (D r)) : Rows (relRows D q) := ⟨finite_range _, forall_mem_range.2 fun r => ⟨p r, fun _ => m r⟩⟩

theorem fits_plain {C : Set (Row R k Unit)} (p : 0 ≤ a) (m : θ ∈ (sections R).sec a) (l : w + a ∈ Icc 0 u) (c : Rows C) : (Formal.mk w {plain a θ} C).Fits (sections R) u :=
  Formal.fits_iff.2 ⟨rows_plain p m, c, by rintro _ rfl; exact l⟩

omit [Sections R] in
theorem along_plain (φ : R → R) : (Formal.mk w {⟨none, a, fun _ _ => θ⟩} (range fun r => ⟨some r, D r, fun _ : Unit => q r⟩)).along φ =
    ⟨w, {⟨none, a, fun _ _ => φ θ⟩}, range fun r => ⟨some r, D r, fun (_ : Unit) i => φ (q r i)⟩⟩ := by simp only [Formal.along, image_singleton, ← range_comp]; rfl

theorem line_rel {M : Presentation R Λ k} {π} : line M π (relRows D q) = rel M.const π D q (coeffs M) := funext fun _ => iSup_range

theorem isShut_constAction_coeffs (M : Presentation R Λ k) (r) : IsConstantStable (constAction M) (coeffs M r) := fun c l => isShut_const_elim M (some r) <| (QuaternionForms.lies_move _ l).mono <| by
  rintro _ ⟨s, n, rfl⟩
  obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := TestsBoundedBy.even_or_odd s; swap; simp [unshared]
  obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := TestsBoundedBy.even_or_odd s; simp [unshared]
  obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := TestsBoundedBy.even_or_odd s; exacts [(n ⟨s, rfl⟩).elim, by simp [unshared]]

end

variable {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {M : Presentation X.Lim Λ k} {𝓓 : Finset ℚ} {σ : Bool → Formal X.Lim k → ℝ}
  {q : Fin k → Fin k → X.Lim} {θ ϑ : X.Lim}
set_option maxHeartbeats 800000

theorem line_constAction (μ : ScaledLengthModel X) (m : ∀ r i, q r i ∈ μ.𝓡.sec (D r)) :
    line M μ.π (relRows D fun r i => moveHom (odd.trans paritySiteEmbedding) (q r i)) = rel (constAction M) μ.π D q (coeffs M) := line_rel.trans <| funext fun t => iSup_congr fun r => by
  simp only [Layer.lin, fun i => constAction_eq (M := M) (s := od _) μ (μ.full.move odd (Graded.mem_sub (p := (D r, _)) (m r i) t))]
  simp only [od, QuaternionForms.moveHom_apply, Grand.Variety.move_move' odd paritySiteEmbedding]

theorem constAction_scalar (μ : ScaledLengthModel X) (m : θ ∈ μ.𝓡.sec (b - a)) (c : IsScalar θ) : constAction M (evens μ.π a b θ) = M.const (μ.π a b (od θ)) := by
  obtain ⟨g, e⟩ := QuaternionForms.exists_move_eq paritySiteEmbedding θ
  rw [evens, c.ev_eq, constAction_eq μ m, QuaternionForms.moveHom_apply, e, c.fixed]

theorem prods_line [NeZero k] (μ : ScaledLengthModel X) {s} (m : θ ∈ μ.𝓡.sec a) (ms : s ∈ μ.𝓡.sec (b - a)) (e : ϑ = θ * s) (c : IsScalar ϑ) :
    prods (constAction M) (evens μ.π) {(b, ϑ)} ⊤ ≤ line M μ.π {plain a θ} := fun t => by
  replace m := Graded.mem_sub (p := (a, θ)) m t; rw [← sub_sub_sub_cancel_left _ _ t] at ms
  rw [prods_singleton, line_plain, constAction_scalar μ (e ▸ μ.𝓡.mul_mem' m ms) c, e, map_mul od]
  rintro _ ⟨ξ, -, rfl⟩; exact ⟨_, trivial, act_mul μ.is.isRep (s := od θ) (s' := od s) (μ.full.move odd m) (μ.full.move odd ms) ξ⟩

variable (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞)
include fin

theorem len_colon [NeZero k] (μ : ScaledLengthModel X) (pD : ∀ r, 0 ≤ M.deg r) (mq : ∀ r i, M.q r i ∈ μ.𝓡.sec (M.deg r)) (pa : 0 ≤ a) (pb : 0 ≤ b) (m : θ ∈ μ.𝓡.sec a) (m' : ϑ ∈ μ.𝓡.sec b)
    (c : IsScalar θ) (c' : IsScalar ϑ) (l : t + a ≤ μ.τ) : let Z := colon (constAction M) (evens μ.π) (a, θ) (rel (constAction M) μ.π M.deg M.q (coeffs M))
    (tensorSubquotient (constAction M) μ.π ⊤ Z).len G t ≤ .ofReal (μ.ν * (Formal.image M a θ).len M G t) ∧
      (tensorSubquotient (constAction M) μ.π ⊤ (Z ⊔ spread (constAction M) μ.π {(b, ϑ)})).len G t ≤ .ofReal (μ.ν * ((Formal.image M a θ).cut b ϑ).len M G t) := by
  intro Z
  have secs {a s} (m : s ∈ μ.𝓡.sec a) := Graded.mem_of_le μ.is.le m
  have fixed {θ : X.Lim} (c : IsScalar θ) (J) : moveHom J θ = θ := let ⟨_, e⟩ := QuaternionForms.exists_move_eq J θ; e.trans (c.fixed _)
  have ma : θ ∈ μ.𝓡.sec (t + a - t) := by rwa [add_sub_cancel_left]
  have key {C S} (r : Rows C) (mC : ∀ x ∈ C, Row.In x μ.𝓡) (e : (·.along (moveHom (odd.trans paritySiteEmbedding))) '' C = C) (le : line M μ.π C (t + a) ≤ .map (M.const (μ.π t (t + a) (od θ))) S) :
      G (.map (constAction M (μ.π t t 1)) ⊤) (Z t ⊔ S) ≤ .ofReal (μ.ν * (Formal.mk (-a) {plain a θ} (relRows M.deg M.q ∪ C)).len M G t) := by
    rw [← len_move fin (J := odd.trans paritySiteEmbedding) paritySiteEmbedding_shared (fits_plain (u := 0) pa (secs m) (by simp) (rows_union.2 ⟨rows_rel pD M.mem, r⟩)),
      show Formal.along _ _ = ⟨-a, {plain a θ}, (relRows M.deg fun r i => moveHom (odd.trans paritySiteEmbedding) (M.q r i)) ∪ C⟩ by
        simp only [Formal.along, image_union, e, image_singleton, ← range_comp]; simp only [Row.along, fixed c]; rfl,
      ← Formal.gauge_eq fin ((countable_singleton _).union ((countable_range _).union r.1.countable)) μ
        (by rintro _ (rfl | ⟨r, rfl⟩ | k); exacts [fun _ _ => m, fun _ i => μ.full.move _ (mq r i), mC _ k]) (by simpa)]
    dsimp only; rw [sub_neg_eq_add, spans_union, spans_line, spans_line, spans_line, ← Submodule.map_sup, G.map_eq fun _ _ e => congrFun e (), line_plain, line_constAction μ mq,
      add_sub_cancel_right, G.map_left (M.const _)]
    refine G.mono le_top fun ξ x => ?_
    obtain ⟨y, my, _, ⟨z, mz, rfl⟩, e⟩ := Submodule.mem_sup.1 (sup_le_sup_left le _ x)
    refine Submodule.mem_sup.2 ⟨ξ - z, ?_, z, mz, sub_add_cancel ..⟩
    simp only [Z, colon, Submodule.mem_comap, constAction_scalar μ ma c]; rwa [map_sub, ← e, add_sub_cancel_right]
  rw [length_modl_top, length_modl_top]
  refine ⟨by simpa only [sup_bot_eq, union_empty] using! key (S := ⊥) rows_empty nofun (image_empty _) (by simp [line]), ?_⟩
  simp only [Formal.cut, Formal.image, image_singleton]
  refine key (rows_plain (add_nonneg pb pa) (secs (μ.𝓡.mul_mem m' m))) (fun _ e _ _ => e ▸ μ.𝓡.mul_mem m' m) (by simp only [image_singleton, Row.along, fixed (c'.mul c)]) ?_
  have mb := Graded.mem_sub (p := (b, ϑ)) m' t
  have e : μ.π (t - b) t (od (od ϑ)) = evens μ.π (t - b) t ϑ := by rw [evens, c'.odd_eq_self, c'.odd_eq_self, c'.ev_eq]
  rw [line_plain, spread, prods_singleton, e, constAction_scalar μ mb c', add_sub_add_right_eq_sub, c'.commute θ, map_mul od]
  rintro _ ⟨ξ, -, rfl⟩; exact ⟨_, ⟨ξ, trivial, rfl⟩, act_mul μ.is.isRep (s := od θ) (s' := od ϑ) (μ.full.move odd ma) (μ.full.move odd mb) ξ⟩

theorem len_narrow_rows {N : Fin k → X.Lim} {m ζ : ℝ≥0} (pD : ∀ r, 0 ≤ D r ∧ 0 ≤ e r) (mq : ∀ r i, q r i ∈ (sections _).sec (D r)) (mN : ∀ r, N r ∈ (sections _).sec (e r))
    (size : ∀ r, .ofReal X.tower.v⁻¹ * G (coeffs M r) ⊥ ≤ m) (slim : ∀ r, X.geometry.G (X.geometry.Γ (t - w - D r : ℚ)) (X.geometry.im (N r) ((t - w - D r : ℚ) - e r)) ≤ ζ) :
    (Formal.mk w (relRows D q) (relRows (D + e) fun r i => q r i * od (N r))).len M G t ≤ m * (k * ζ) := by
  obtain ⟨μ, eq, mq, mN⟩ := (((rows_rel (pD · |>.1) mq).len fin (rows_rel (D := D + e) (q := fun r i => q r i * od (N r)) (fun r => add_nonneg (pD r).1 (pD r).2)
    fun r i => (sections _).mul_mem (mq r i) (Image.move_mem odd (mN r))) w t).and (scaledLengthModels_ring ((eventually_all.2 fun r => eventually_all.2 fun i => Graded.eventually_mem (mq r i)).and
      (eventually_all.2 fun r => Graded.eventually_mem (mN r))))).exists
  rw [eq, div_le_iff₀' μ.pos, spans_line, spans_line, line_rel, line_rel]
  refine (ENNReal.toReal_le_coe_of_le_coe (b := μ.ν.toNNReal * m * (k * ζ)) ((G.map_le ..).trans ((rel_narrow (m := μ.ν.toNNReal * m) (U := coeffs M) μ.is μ.full
    (isShut_const_elim M <| some ·) mq (fun r => ?_) mN _).trans (mul_le_mul_right ((Finset.sum_le_card_nsmul _ _ _ fun r _ => slim r).trans_eq (show _ • (ζ : ℝ≥0∞) = ((k * ζ : ℝ≥0) : ℝ≥0∞) by simp)) _)))).trans_eq
      (by simp [μ.pos.le, mul_assoc])
  rw [div_eq_mul_inv, ENNReal.ofReal_mul μ.pos.le, mul_assoc]; exact mul_le_mul_right (size r) _

theorem rank_source (h : IsBracket M G 𝓓 u σ) (i) {N : Fin k → X.Lim} (θ : (consts X.Lim)ˣ) (pD : ∀ r, 0 ≤ D r ∧ 0 ≤ e r) (mq : ∀ r i, q r i ∈ (sections _).sec (D r))
    (mN : ∀ r, N r ∈ (sections _).sec (e r)) (pa : 0 ≤ a) (m : ϑ ∈ (sections _).sec a) (c : IsScalar ϑ) (l : w + a ∈ Icc 0 u) :
    let P := Formal.mk w {plain a ϑ} (relRows (D + e) fun r i => moveHom (odd.trans paritySiteEmbedding) (od θ.1.1 * q r i * od (N r)))
    P.Fits (sections _) u ∧ rank M G 𝓓 (σ i) P ≤ rank M G 𝓓 (σ i) ⟨w, {plain a ϑ}, relRows D q⟩ +
      2 * (Formal.mk w (relRows D q) (relRows (D + e) fun r i => q r i * od (N r))).mass M G 𝓓 := by
  have pos (r) : 0 ≤ (D + e) r := add_nonneg (pD r).1 (pD r).2
  have left {a s} (m : s ∈ (sections X.Lim).sec a) : od θ.1.1 * s ∈ (sections _).sec a := const_mul_mem (moveConsts odd θ.1).2 m
  have m₁ (r i) : q r i * od (N r) ∈ (sections _).sec ((D + e) r) := (sections _).mul_mem (mq r i) (Image.move_mem odd (mN r))
  have r₀ := rows_rel (pD · |>.1) mq; have r₁ := rows_rel pos m₁; have r₂ := rows_rel pos (left <| m₁ · ·)
  have fits {C : Set (Row X.Lim k Unit)} (r : Rows C) := fits_plain pa m l r
  have one := congrArg₂ (· + ·) (Finset.sum_congr (s₁ := 𝓓) rfl fun t _ => len_move fin (J := odd.trans paritySiteEmbedding) paritySiteEmbedding_shared (fits r₂) t) (h.move fin (J := odd.trans paritySiteEmbedding) paritySiteEmbedding_shared (fits r₂) i)
  obtain ⟨g, eq⟩ := QuaternionForms.exists_move_eq (odd.trans paritySiteEmbedding) ϑ
  rw [along_plain, QuaternionForms.moveHom_apply, eq, c.fixed] at one
  simp only [mul_assoc]
  refine ⟨fits (rows_rel pos fun r i => Image.move_mem _ (left (m₁ r i))), one.trans_le ?_⟩
  have const (c : consts X.Lim) (a) : od c.1 ∈ (sections X.Lim).sec (a - a) := by simpa [sections] using! const_mem (moveConsts odd c).2
  refine (h.rank_le_of_within fin (fits_plain pa (left m) l r₂) (fits r₂)
    (((rows_plain pa (left m)).within (rows_plain pa m) ?_).mono subset_union_left) (((rows_plain pa m).within (rows_plain pa (left m)) ?_).mono subset_union_left)
    (within_of_subset subset_rfl) i).trans ((h.rank_onto fin (P := ⟨w, {plain a ϑ}, relRows (D + e) fun r i => q r i * od (N r)⟩)
      (P' := ⟨w, {plain a (od θ.1.1 * ϑ)}, relRows (D + e) fun r i => od θ.1.1 * (q r i * od (N r))⟩)
      ⟨fun _ _ => od θ.1.1, le_rfl, fun _ _ => const θ w, by simp [Row.mul], by simp [Row.mul, ← range_comp, Function.comp_def, relRows]⟩
      (fits r₁) (fits_plain pa (left m) l r₂) (by simp [Row.mul]) i).trans ((rank_more h fin i (fits r₁) r₀).trans
        (add_le_add_left (rank_anti h fin i (fits r₀) (rows_union.2 ⟨r₀, r₁⟩) subset_union_left) _))) <;> rintro _ rfl
  · exact ⟨_, rfl, _, const θ a, .inl rfl, fun _ _ => (c.commute _).symm⟩
  · refine ⟨_, rfl, _, const θ⁻¹.1 a, .inl rfl, fun _ _ => ?_⟩
    dsimp only; rw [← c.commute _, mul_assoc, ← map_mul od, ← Subring.coe_mul]; simp

end FormsAsCovers.Summit.Robustness.Grading
