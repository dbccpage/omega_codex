import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Jets.PartialFractions
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Jets.ScalarRowHeight
import Gln.GaussianModel.AllRanks.Units.Main
namespace FormsAsCovers.Blur.Thin
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Function MeasureTheory 𝔸 Matrix HaarGroup Theta Far
open Grand.Test (hat)

variable {n : ℕ}

noncomputable def wiener (σ : Test (Fin n) ℝ) : ℝ := ∫ x, ‖hat σ x‖

theorem wiener_nonneg (σ : Test (Fin n) ℝ) : 0 ≤ wiener σ := integral_nonneg fun _ => norm_nonneg _

theorem wiener_smul (t : ℝ) (σ : Test (Fin n) ℝ) : wiener (t • σ) = |t| * wiener σ := by simp [wiener, integral_const_mul]

theorem wiener_act (g : GL (Fin n) 𝔸) (σ : Test (Fin n) ℝ) : wiener (g • σ) = wiener σ := by
  have e x : ‖hat (g • σ) x‖ = absDet g * ‖hat σ ((dualGL g⁻¹).1 *ᵥ x)‖ :=
    (congrArg norm (Test.transform_act g (Test.toComplex σ) x)).trans (norm_smul_of_nonneg (absDet_pos g).le _)
  simp only [wiener, e, integral_const_mul]
  rw [integral_mulVec _ fun x => ‖hat σ x‖]; simp [(absDet_pos g).ne']

theorem wiener_translate (a) (σ : Test (Fin n) ℝ) : wiener (Test.translate a σ) = wiener σ := integral_congr_ae <| .of_forall fun x =>
  (congrArg (‖· x‖) (Test.transform_translate a (Test.toComplex σ))).trans (by simp [Test.hat_eq])

theorem wiener_sub (σ τ : Test (Fin n) ℝ) : wiener (σ - τ) ≤ wiener σ + wiener τ :=
  (integral_mono (hat _).integrable.norm ((hat σ).integrable.norm.add (hat τ).integrable.norm) fun x => by simpa using norm_sub_le ..).trans_eq
    (integral_add (hat σ).integrable.norm (hat τ).integrable.norm)

variable [HasField n] [NeZero n]

section
variable {Ω M : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [World M] {P : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P]
  {C : Maass.Curve Ω (FarGroup n) P} {v : C.Var} {H : General v M} {A : ℝ}

variable (H A) in
def HasRows : Prop := ∀ σ : Test (Fin n) ℝ, HasCompactSupport σ → ∫ x, σ x = 0 → ∀ (κ : Type) [Fintype κ] (a : κ → Fin n → 𝔸), ∀ ε > 0, ∃ F : κ → Auto Ω,
  (∀ j, v.field (F j).1.graph ∧ HasDiv v v.base (fun g => σ (shift.symm g - a j)) (F j).1.graph ε ε) ∧
    H.Size (row fun j => (F j).1.graph) (A * (Fintype.card κ * (∫ x, |σ x|) + wiener σ) + ε) ε

theorem hasRows_of (ρ : Test (Fin n) ℝ → P → InvertibleMatrixClass M)
    (theta : ∀ σ : Test (Fin n) ℝ, HasCompactSupport σ → ∫ x, σ x = 0 → ∀ ε > 0, ∃ F, H.NearTheta (fun g => σ (shift.symm g)) (ρ σ) ∅ ε F)
    (size : ∀ (σ : Test (Fin n) ℝ) (κ : Type) [Fintype κ] (a : κ → Fin n → 𝔸), ∃ f, H.Le f (A * (Fintype.card κ * (∫ x, |σ x|) + wiener σ)) ∧ ∀ᶠ y in H.filter,
      ∃ b : κ → Auto M, (∀ j, On ∅ (b j).1.graph ∧ ρ (Test.translate (a j) σ) y = matrixClass (b j)) ∧ HasSize (row fun j => (b j).1.graph) (f y) 0) : HasRows H A := by
  intro σ c z κ _ a ε p
  obtain ⟨δ, q, lt⟩ := exists_pos_mul_lt p (2 * Fintype.card κ + 1)
  have : 0 ≤ Fintype.card κ * δ := by positivity
  choose F h using fun j => theta (Test.translate (a j) σ) (c.comp_homeomorph (.subRight (a j))) ((integral_sub_right_eq_self σ _).trans z) δ q
  obtain ⟨f, mean, size⟩ := size σ κ a
  exact ⟨F, fun j => ⟨(h j).field, (h j).divisor.mono (by linarith) (by linarith)⟩, (size_row h mean size).mono (by linarith) (by linarith)⟩

theorem HasRows.relabel {e : FarGroup n ≃ₜ* FarGroup n} {t : ℝ} (h : HasRows H A) (z : 0 ≤ A) (p : 0 < t) (g : GL (Fin n) 𝔸)
    (eq : ∀ u, e.symm (shift u) = shift (g.1 *ᵥ u)) : ∃ A ≥ 0, HasRows (Relabel.general e p H) A := by
  have d := absDet_pos g
  refine ⟨A * t * (absDet g + 1), by positivity, fun σ c mass κ _ a ε q => ?_⟩
  have s := (Level.ofEquiv e.symm t⁻¹ (inv_pos.2 p)).scale_pos
  obtain ⟨δ, pos, lt⟩ := exists_pos_mul_lt q ((Level.ofEquiv e.symm t⁻¹ (inv_pos.2 p)).scale + 1)
  have := mul_pos s pos
  obtain ⟨F, div, size⟩ := h (t • g • σ) ((c.comp_homeomorph (𝔸.mulEquiv g⁻¹).toHomeomorph).comp_left (g := (t * ·)) (mul_zero t))
    ((integral_smul t _).trans (by rw [Test.integral_act, mass]; simp)) κ (fun j => g.1 *ᵥ a j) δ pos
  refine ⟨F, fun j => ⟨(Relabel.field_iff e p v).2 (div j).1, ?_⟩, (Relabel.size_iff e p H).2 (size.mono (add_le_add ?_ (by linarith)) (by linarith))⟩
  · obtain ⟨ψ, ψ', k, -⟩ := (div j).2.exists_profiles
    convert! ((k ▸ (div j).2).hom (ρ := Relabel.forth e p v) ⟨Relabel.rational e p v v.rational_base, fun _ a => Relabel.val_eq e p v a _⟩ (div j).1).mono
      (t := ε) (ε := ε) (by linarith) (by linarith) using 1
    ext u; obtain ⟨u, rfl⟩ := shift.surjective u
    have k := congrFun k (shift (g.1 *ᵥ u))
    simp only [Pi.sub_apply, Homeomorph.symm_apply_apply, ← mulVec_sub] at k
    simp [← mul_sub, eq, k, p.ne']
  have l : ∫ x, |(t • g • σ) x| = t * (absDet g * ∫ x, |σ x|) := by
    simp only [Test.smul_apply, smul_eq_mul, abs_mul, abs_of_pos p, integral_const_mul, Test.act_apply]
    rw [integral_mulVec g⁻¹ fun x => |σ x|]; simp
  have := wiener_nonneg σ
  rw [l, wiener_smul, wiener_act, abs_of_pos p]
  linarith [show 0 ≤ A * t * (Fintype.card κ * (∫ x, |σ x|) + absDet g * wiener σ) by positivity]

omit [HasField n] in
theorem mass_eq {α : Profile (FarGroup n)} {χ : Test (Fin n) ℝ} (e : ∀ u, α (shift u) = χ u) : α.mass = ∫ x, χ x := by
  simp only [← e]; exact α.mass_eq_integral

theorem HasRows.hasPoles (h : HasRows H A) (z : 0 ≤ A) (free : Injective fun g : FarGroup n => g • v.base) {α : Profile (FarGroup n)} {χ : Test (Fin n) ℝ}
    (e : ∀ u, α (shift u) = χ u) {κ : Type} [Fintype κ] (a : κ → Fin n → 𝔸) :
    HasPoles v.base (fun j => α.about (shift (a j))) (2 * A * (Fintype.card κ * α.mass + wiener χ)) H := by
  obtain ⟨y, d⟩ := (Divisor.eventually_disjoint α α).exists
  obtain ⟨y, rfl⟩ := shift.surjective y
  have c : HasCompactSupport χ := funext e ▸ α.hasCompactSupport.comp_homeomorph shift
  refine ⟨fun j => (α.about (shift y)).about (shift (a j)), fun j => Grand.Jets.disjoint_of_free free (Divisor.disjoint_def.2 fun u => ?_), fun ε p => ?_⟩
  · rw [Divisor.about_group_apply _ (shift (a j)), Divisor.about_group_apply _ (shift (a j))]; exact Divisor.disjoint_def.1 d _
  obtain ⟨F, div, size⟩ := h (Test.translate y χ - χ) ((c.comp_homeomorph (.subRight y)).sub c)
    ((integral_sub (Grand.Test.integrable _) χ.integrable).trans (sub_eq_zero.2 (integral_sub_right_eq_self χ _))) κ a ε p
  refine ⟨F, fun j => (div j).imp_right fun k => ?_, size.mono ?_ le_rfl⟩
  · convert k using 1; ext u
    simp only [Pi.sub_apply, Divisor.about_group_apply, ← div_eq_mul_inv, Test.sub_apply, Test.translate_apply, ← e]; rfl
  have pos u : 0 ≤ χ u := e u ▸ α.nonneg _
  have l : ∫ x, |(Test.translate y χ - χ) x| ≤ α.mass + α.mass := by
    refine (integral_mono (Grand.Test.integrable _).abs ((Test.translate y χ).integrable.add χ.integrable) fun x => (abs_sub ..).trans_eq
      (congrArg₂ _ (abs_of_nonneg (pos _)) (abs_of_nonneg (pos _)))).trans_eq ?_
    rw [integral_add' (Grand.Test.integrable _) χ.integrable, mass_eq e]; exact congrArg (· + _) (integral_sub_right_eq_self χ _)
  grw [l, wiener_sub, wiener_translate]; linarith

variable {τ : Scale} {L : Lin} [World L] [Integers.Large L] [IsRich L] {W : AllFields τ L} {H : FarHeight W n} (line : IsLine H)
include line

theorem IsLine.second {e : H.line.Ext C} (h : e.IsGround v) (base : v.base = e.pt 0) : HasRows (FarHeight.general h) (16 * n + 64) := by
  refine hasRows_of (fun σ => extend e.pt (fun y => matrixClass (H.scalarAt σ y)) 1) (fun σ c z ε => FarHeight.exists_nearTheta h base c z isCompact_empty (by simp))
    fun σ κ _ a => ⟨extend e.pt (fun y => (8 * n + 32) * (Fintype.card κ * ∫ x, |σ x|) * burden y) 0, ?_, eventually_map.2 (.of_forall fun y => ?_)⟩
  · exact Mean.Le.trans (M := offsetMean n) (offsetMean_le (by positivity) fun y _ => (e.injective.extend_apply ..).le)
      (by linear_combination (16 * n + 64) * wiener_nonneg σ)
  have o := (H.isOffset_offsetOf (toOffsets.symm y.2)).neg
  refine ⟨fun j => H.scalarAt (Test.translate (a j) σ) y, fun j => ⟨o.on_scalar _, e.injective.extend_apply ..⟩,
    (line.hasSize_row o (χ := fun j => Test.translate (-y.1) (Test.translate (a j) σ)) fun j x =>
      Finset.single_le_sum (f := fun j => |Test.translate (-y.1) (Test.translate (a j) σ) x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).mono ?_ le_rfl⟩
  have l := (le_mul_of_one_le_right (by linarith [o.1]) (one_le_pow₀ (one_le_reach y.1))).trans (le_burden y)
  simp only [e.injective.extend_apply, Test.translate_apply, sub_sub, integral_sub_right_eq_self (fun x => |σ x|), Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  grw [l]; linarith

theorem IsLine.first {D : Maass.Curve H.world (FarGroup n) (Fin n → 𝔸)} {e : D.Ext C} (h : e.IsGround v) (base : v.base = e.pt 0)
    (cross : Twisted.HasCross (FarHeight.dual h) H.line 0) : HasRows (FarHeight.dual h) (16 * n + 64) := by
  refine hasRows_of (FarHeight.dualScalar e) (fun σ c z ε => FarHeight.nearTheta_dual h base cross c z isCompact_empty (by simp))
    fun σ κ _ a => ⟨_, Mean.le_const .., .of_forall fun y => ⟨fun j => H.scalar 0 _, fun j => ⟨H.origin.on_scalar _, rfl⟩,
      (line.hasSize_row H.origin (χ := ![Test.map Complex.reCLM (fieldInvFourier σ), Test.map Complex.imCLM (fieldInvFourier σ)]) fun j x => ?_).mono ?_ le_rfl⟩⟩
  · rw [Fin.sum_univ_two]
    refine (abs_wavy_le_and_norm_hat_wavy_le ..).1.trans (le_trans (le_of_eq ?_) (Complex.norm_le_abs_re_add_abs_im (fieldInvFourier σ x)))
    rw [fieldInvFourier_eq, fieldInvFourier_eq, twist_translate]
    exact (congrArg (‖Test.reflect · x‖) (Test.transform_translate _ (Test.toComplex (twist n • σ)))).trans (by simp [check, Test.hat_eq])
  have e : ∫ x, ‖fieldInvFourier σ x‖ = wiener σ := by
    rw [← wiener_act (twist n), wiener, ← integral_neg_eq_self]; simp [fieldInvFourier_eq, check]
  have re : ∫ x, |Test.map Complex.reCLM (fieldInvFourier σ) x| ≤ wiener σ := e ▸ integral_mono (Grand.Test.integrable _).abs (Grand.Test.integrable _).norm fun _ => Complex.abs_re_le_norm _
  have im : ∫ x, |Test.map Complex.imCLM (fieldInvFourier σ) x| ≤ wiener σ := e ▸ integral_mono (Grand.Test.integrable _).abs (Grand.Test.integrable _).norm fun _ => Complex.abs_im_le_norm _
  simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one]
  have z : 0 ≤ Fintype.card κ * ∫ x, |σ x| := by positivity
  linear_combination (2 * n + 8) * (re + im + 6 * wiener_nonneg σ + 8 * z)

end

variable {L : Lin} [World L] [Arith L]

inductive IsLegLineHeight : Sight n (Sht (matrices L) n) → Prop
  | second {H : FarHeight (matrices L) n} : IsLine H → IsLegLineHeight H.sight
  | first {H : FarHeight (matrices L) n} (m : Mirror (matrices L) n) : IsLine H → IsLegLineHeight (H.sight.mirror m)
  | protected flow {s} : IsLegLineHeight s → ∀ ξ, IsLegLineHeight (s.flow ξ)
  | protected act {s} : IsLegLineHeight s → ∀ g : linearGL n, IsLegLineHeight (s.act g)

variable (S : Stage (matrices L) n) {s : Sight n (Sht (matrices L) n)}

theorem exists_second {H : FarHeight (matrices L) n} (line : IsLine H) : ∃ h, S.sight h = H.sight ∧ ∃ A ≥ 0, HasRows h.height A := by
  obtain ⟨e, emb, pt⟩ := H.exists_lineExt
  obtain ⟨O⟩ := nonempty_above H.line H.isFull_line 0
  let x := e.comp H.isGeneric.lineExt
  have eq {ι : Type} [Finite ι] (X : (Sht (matrices L) n).Sub ι) : x.emb X = H.emb X := congr($emb (H.emb X))
  have zero : x.pt 0 = 0 := pt 0
  let V := S.view x O zero (offsetMean n) offsetMean_le_far fun X => by simpa [eq] using H.neutral_coeff X
  have ready : V.Ready (Base.smooth n) := ⟨V.takes_after S.pointed (S.takes_hom x O zero), fun w p s _ =>
    (s.eventually_all.2 fun ψ _ => H.exists_size_frame O ⟨w, p⟩ ψ).exists.imp fun c h t q δ z => by
      have m := H.lineFrame_mem (⟨t, q⟩ * ⟨w, p⟩)
      refine ⟨_, ⟨O.isOver.frames _ m, by simp [O.ext.width_eq m], ?_⟩, fun ψ i => (h ψ i ⟨t, q⟩).imp (·.mono le_rfl z.le) (·.mono le_rfl z.le)⟩
      exact rk_eq_card.1 (by simp [Frame.rk_K, O.ext.width_eq m, O.ext.unit_eq m, (mul_pos q p).le]; field_simp)⟩
  refine ⟨⟨V, H.scalars, FarHeight.hasThetas O.isGround O.base, O.free (Translates.smul_injective 0), S.takes_hom x O zero, fun X a ε p => ?_⟩,
    congrArg (Sight.mk H.world · H.scalars) (SitedFieldEmbedding.ext fun _ _ X => ((congrArg _ (S.hom_emb x O X)).trans (General.ofExt_emb O.isGround _ offsetMean_le_far _)).trans (eq X)),
    _, by positivity, line.second O.isGround O.base⟩
  obtain ⟨Y, -, d, k⟩ := S.generated.limit (𝓗 := {V}) Base.dense_smooth (forall_eq.2 ready) S.full X a ε p
  exact ⟨Y, (k V rfl).imp fun _ => (⟨d, ·⟩)⟩

theorem exists_first {H : FarHeight (matrices L) n} (line : IsLine H) (m : Mirror (matrices L) n) : ∃ h, S.sight h = H.sight.mirror m ∧ ∃ A ≥ 0, HasRows h.height A := by
  obtain ⟨O⟩ := nonempty_above ((Sht.line (matrices L) n).map (H.emb.comp m.emb)).full (Curve.isFull_full _) 0
  let x := (Curve.Ext.ofFull _).comp (.ofMap (Sht.line (matrices L) n) (H.emb.comp m.emb))
  have emb : x.emb = H.emb.comp m.emb := rfl
  have cross : Twisted.HasCross (FarHeight.dual O.isGround) H.line 0 := FarHeight.hasCross H m O emb rfl
  refine ⟨⟨S.first H m O emb fun _ => rfl, H.scalars.comp .fourierOperator, FarHeight.hasThetas_dual O.isGround O.base cross, O.free (Translates.smul_injective 0),
    S.takes_hom x O rfl, fun X a ε p => ?_⟩,
    congrArg (Sight.mk H.world · (H.scalars.comp .fourierOperator)) (SitedFieldEmbedding.ext fun _ _ X => (congrArg _ (S.hom_emb x O X)).trans (General.ofExt_emb O.isGround _ farMean_le_far _)),
    _, by positivity, line.first O.isGround O.base cross⟩
  obtain ⟨Y, -, d, k⟩ := S.field_le_first H m O emb (fun _ => rfl) a ε p
  exact ⟨Y, (k _ rfl).imp fun _ => (⟨d, ·⟩)⟩

theorem IsLegLineHeight.exists_lens (line : IsLegLineHeight s) : ∃ h, S.sight h = s ∧ ∃ A ≥ 0, HasRows h.height A := by
  induction line with
  | second l => exact exists_second S l
  | first m l => exact exists_first S l m
  | flow _ ξ h =>
    obtain ⟨h, rfl, A, z, rows⟩ := h
    have eq (u : Fin n → 𝔸) : shift u = shift ((1 : GL (Fin n) 𝔸).1 *ᵥ u) := by rw [Units.val_one, one_mulVec]
    exact ⟨h.relabel (S.isSymmetry_flow ξ) (g := 1) eq (.smul ξ.exp) (by simp),
      congrArg (Sight.mk h.L · _) (SitedFieldEmbedding.ext fun _ _ X => congrArg (h.rationalConstantsEmbedding ·) (S.isOver.flow_emb ξ X)), rows.relabel z _ 1 eq⟩
  | act _ g h =>
    obtain ⟨h, rfl, A, z, rows⟩ := h
    exact ⟨h.relabel (S.isSymmetry_act g.2) (g := g) (fun _ => rfl) (.act g) (by simp),
      congrArg (Sight.mk h.L · _) (SitedFieldEmbedding.ext fun _ _ X => congrArg (h.rationalConstantsEmbedding ·) (S.isOver.act_emb g.2 X)), rows.relabel z _ g fun _ => rfl⟩

end FormsAsCovers.Blur.Thin
