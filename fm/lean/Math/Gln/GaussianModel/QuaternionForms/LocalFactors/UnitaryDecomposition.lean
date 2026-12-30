import Gln.GaussianModel.QuaternionForms.Statement.Factors
import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.UnitQuaternionTheorems
import Gln.GaussianModel.Foundations.Hecke.Characters

noncomputable section
namespace QuaternionForms.Factors
open Complex Submodule Spin InnerProductSpace Quaternion
open GaussianFoundations.Lie.S3 (J)
variable {G A V : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {π : Representation ℂ G V} {U W : Submodule ℂ V} {x y : V}
set_option linter.unusedSectionVars false

variable (π) in
def Stable (U : Submodule ℂ V) : Prop := ∀ g, ∀ x ∈ U, π g x ∈ U

variable (π) in
def char (U : Submodule ℂ V) (g : G) : ℂ := (π g ∘ₗ U.starProjection.toLinearMap).trace ℂ V

theorem char_sup (o : U ⟂ W) : char π (U ⊔ W) = char π U + char π W := by
  have : (U ⊔ W).starProjection = U.starProjection + W.starProjection := by
    ext x
    refine eq_starProjection_of_mem_orthogonal (add_mem_sup (coe_mem _) (coe_mem _)) (inf_orthogonal U W ▸ ⟨?_, ?_⟩)
    · exact sub_sub x _ _ ▸ sub_mem (U.sub_starProjection_mem_orthogonal x) (o.symm (coe_mem _))
    · exact (sub_add_eq_sub_sub_swap x _ _).symm ▸ sub_mem (W.sub_starProjection_mem_orthogonal x) (o (coe_mem _))
  ext; simp [char, this, LinearMap.comp_add]

theorem char_line (n : x ≠ 0) (g) : char π (ℂ ∙ x) g = ⟪x, π g x⟫_ℂ / ⟪x, x⟫_ℂ := by
  rw [char, show π g ∘ₗ (ℂ ∙ x).starProjection.toLinearMap = (⟪x, x⟫_ℂ)⁻¹ • (rankOne ℂ (π g x) x).toLinearMap by
    ext; simp [starProjection_singleton, smul_smul, div_eq_inv_mul], map_smul, trace_rankOne, smul_eq_mul, inv_mul_eq_div]

theorem char_eigen {g} {c : ℂ} (n : x ≠ 0) (e : π g x = c • x) : char π (ℂ ∙ x) g = c := by simp [char_line n, e, n]

theorem char_sub (s : Stable π U) (g) : char π U g = (π.subrepresentation U s g).trace ℂ U := by
  refine (LinearMap.trace_comp_comm' U.orthogonalProjectionOnto.toLinearMap (π g ∘ₗ U.subtype)).trans (congrArg _ ?_)
  ext x; exact starProjection_eq_self_iff.2 (s g x x.2)

theorem exists_eigen [CommGroup A] [TopologicalSpace A] (u : IsUnitaryRep π) (i : A →* G) (c : Continuous i) (s : Stable π U) (n : U ≠ ⊥) :
    ∃ (ψ : A →* Circle) (x : V), Continuous ψ ∧ x ∈ U ∧ x ≠ 0 ∧ ∀ a, π (i a) x = (ψ a : ℂ) • x := by
  obtain ⟨W, le, ⟨n, s⟩, min⟩ := exists_minimal_le_of_wellFoundedLT (fun W : Submodule ℂ V => W ≠ ⊥ ∧ ∀ a, ∀ x ∈ W, π (i a) x ∈ W) U ⟨n, fun _ => s _⟩
  obtain ⟨x, m, ne⟩ := W.ne_bot_iff.1 n
  have eig (a) : ∃ z : Circle, π (i a) x = (z : ℂ) • x := by
    have := nontrivial_iff_ne_bot.2 n
    obtain ⟨z, e⟩ := Module.End.exists_eigenvalue ((π (i a)).restrict (s a))
    obtain ⟨y, k⟩ := e.exists_hasEigenvector
    have := Module.End.mem_eigenspace_iff.1 (@min (W ⊓ Module.End.eigenspace (π (i a)) z) ⟨(Submodule.ne_bot_iff _).2
      ⟨y, ⟨y.2, Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val k.apply_eq_smul)⟩, by simpa using k.2⟩,
      fun b y m => ⟨s b y m.1, Module.End.mapsTo_genEigenspace_of_comm (((Commute.all a b).map i).map π) _ _ m.2⟩⟩ inf_le_left _ m).2
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 (by simpa [this, norm_smul, ne] using u.norm (i a) x)⟩, this⟩
  choose ψ e using eig
  refine ⟨.mk' ψ fun a b => Circle.ext (smul_left_injective ℂ ne ((e _).symm.trans ?_)), x,
    continuous_induced_rng.2 ((isClosedEmbedding_smul_left (𝕜 := ℂ) ne).continuous_iff.2 (((u.continuous x).comp c).congr e)), le m, ne, e⟩
  simp [e, smul_smul, mul_comm]

theorem _root_.QuaternionForms.IsUnitaryRep.inner (u : IsUnitaryRep π) (g x y) : ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ := LinearIsometry.inner_map_map ⟨π g, u.norm g⟩ x y

theorem induct {P : (G → ℂ) → Prop} (u : IsUnitaryRep π) (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (h : ∀ U, Stable π U → U ≠ ⊥ → ∃ W ≤ U, W ≠ ⊥ ∧ Stable π W ∧ P (char π W)) : P fun g => (π g).trace ℂ V := by
  suffices ∀ U, Stable π U → P (char π U) by simpa +unfoldPartialApp [char, starProjection_top] using this ⊤ (by simp [Stable])
  intro U s
  induction U using WellFoundedLT.induction with | _ U ih
  obtain rfl | n := eq_or_ne U ⊥
  · simpa +unfoldPartialApp [char] using! zero
  obtain ⟨W, le, n, t, p⟩ := h U s n
  rw [← sup_orthogonal_inf_of_hasOrthogonalProjection le, char_sup ((isOrtho_orthogonal_right W).mono_right inf_le_left)]
  refine add _ _ p (ih _ (inf_lt_right.2 fun l => n (isOrtho_self.1 (le.trans l))) fun g x m => ⟨fun y k => ?_, s g x m.2⟩)
  rw [← u.inner g⁻¹, π.inv_self_apply, m.1 _ (t _ y k)]

theorem real_char (ψ : ℝ → Circle) (c : Continuous ψ) (m : ∀ s t, ψ (s + t) = ψ s * ψ t) : ∃ β, ∀ t, ψ t = .exp (β * t) := by
  obtain ⟨l, e⟩ := GaussianFoundations.HeckeCharacters₂.exists_linear ⟨ψ, by simpa using m 0 0, m⟩ c
  exact ⟨l 1, fun t => (e t).trans (by rw [mul_comm, ← smul_eq_mul, ← l.map_smul]; simp)⟩

theorem circle_char (ψ : Circle →* Circle) (c : Continuous ψ) : ∃ m : ℤ, ∀ z, ψ z = z ^ m := by
  obtain ⟨β, e⟩ := real_char (fun t => ψ (.exp t)) (by fun_prop) (by simp)
  obtain ⟨m, f⟩ := Circle.exp_eq_one.1 ((e (2 * Real.pi)).symm.trans (by simp))
  exact ⟨m, fun z => by rw [← Circle.exp_arg z, e, mul_right_cancel₀ (by simp) f, Circle.exp_intCast_mul]⟩

theorem mem_weil {w : ℍˣ} {r : ℝ} {q : S3} (e : w.1 = r • q.1) : w ∈ WeilReal ↔ q ∈ pin := by
  have : r ≠ 0 := by rintro rfl; simp at e
  simp [WeilReal, mem_pin, e, this]

def polar : Multiplicative ℝ × pin →* WeilReal := .mk' (fun x => ⟨.mk0 (Real.exp (x.1.toAdd / 2) • x.2.1.1) (by simp [ne_zero_of_mem_unit_sphere]),
  (mem_weil rfl).2 x.2.2⟩) fun x y => Subtype.ext (Units.ext (by simp [add_div, Real.exp_add, smul_smul, mul_comm]))

theorem coe_polar (x) : (polar x).1.1 = Real.exp (x.1.toAdd / 2) • x.2.1.1 := rfl

@[fun_prop] theorem continuous_polar : Continuous polar :=
  .subtype_mk (Units.isEmbedding_val₀.continuous_iff.2 (by simp only [Function.comp_def, Units.val_mk0]; have := @continuous_toAdd ℝ _; fun_prop)) _

theorem pos_eq {w : WeilReal} {ξ : ℝ} {q : S3} (e : w.1.1 = Real.exp (ξ / 2) • q.1) : WeilReal.pos w = ξ := by simp [WeilReal.pos, e, norm_smul]; ring

theorem phase_eq {w : WeilReal} {ξ : ℝ} {q : S3} (e : w.1.1 = Real.exp (ξ / 2) • q.1) : WeilReal.phase w = q.1.re + q.1.imI * I := by
  simp [WeilReal.phase, e, norm_smul, -ofReal_exp]; rw [div_eq_iff (by simp)]; ring

theorem polar_surjective : Function.Surjective polar := fun w => by
  obtain ⟨q, e⟩ := exists_polar w.1.1
  exact ⟨(.ofAdd (2 * Real.log ‖w.1.1‖), ⟨q, (mem_weil e).1 w.2⟩), Subtype.ext (Units.ext (by simp [coe_polar, Real.exp_log, ← e]))⟩

theorem exists_real {π : Representation ℂ WeilReal V} (u : IsUnitaryRep π) : ∃ L, FactorOf WeilReal.Basic (fun g => (π g).trace ℂ V) L := by
  refine induct (P := (∃ L, FactorOf WeilReal.Basic · L)) u ⟨_, .zero⟩ (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩) fun U s n => ?_
  let i : Multiplicative ℝ × Circle →* WeilReal := polar.comp (.prodMap (.id _) (ofCircle.codRestrict pin fun z => circle_le_pin ⟨z, rfl⟩))
  let j := polar (1, ⟨J, mem_pin'.2 ⟨1, by simp⟩⟩)
  have vi (a) : (i a).1.1 = Real.exp (a.1.toAdd / 2) • (ofCircle a.2).1 := rfl
  have vj : j.1.1 = J.1 := by simp [j, coe_polar]
  have vji (a) : (j * i a).1.1 = Real.exp (a.1.toAdd / 2) • (J * ofCircle a.2).1 := congr($vj * $(vi a)).trans (mul_smul_comm ..)
  have all {P : WeilReal → Prop} (h : ∀ a, P (i a)) (k : ∀ a, P (j * i a)) : ∀ w, P w := polar_surjective.forall.2 fun ⟨t, q, m⟩ => by
    obtain ⟨z, rfl | rfl⟩ := mem_pin'.1 m
    exacts [h (t, z), (Subtype.ext (Units.ext (vji (t, z))) : _ = polar (t, ⟨_, m⟩)) ▸ k (t, z)]
  have swap (a) : i a * j = j * i (a.1, a.2⁻¹) := Subtype.ext (Units.ext (by rw [vji, ← ofCircle_mul_J]; exact congr($(vi a) * $vj).trans (smul_mul_assoc ..)))
  have sq : j * j = i (1, -1) := Subtype.ext (Units.ext (by simp [vi, vj]; ext <;> simp))
  obtain ⟨ψ, x, c, m, ne, e⟩ := exists_eigen u i (continuous_polar.comp (continuous_id.prodMap
    (continuous_ofCircle.subtype_mk fun z => circle_le_pin ⟨z, rfl⟩))) s n
  obtain ⟨β, b⟩ := real_char (fun t => ψ (.ofAdd t, 1)) (c.comp (continuous_ofAdd.prodMk continuous_const)) (by simp [← map_mul])
  obtain ⟨k, f⟩ := circle_char (ψ.comp (.inr _ _)) (c.comp (.prodMk_right _))
  replace e (a) : π (i a) x = (exp (β * a.1.toAdd * I) * a.2.1 ^ k) • x := by
    rw [e, show ψ a = ψ (.ofAdd a.1.toAdd, 1) * ψ.comp (.inr _ _) a.2 by simp [← map_mul], b, f]; simp
  clear_value i j
  have e' (a) : π (i a) (π j x) = (exp (β * a.1.toAdd * I) * (a.2.1 ^ k)⁻¹) • π j x := by
    rw [← Module.End.mul_apply, ← map_mul, swap, map_mul, Module.End.mul_apply, e]; simp
  have jj : π j (π j x) = (-1 : ℂ) ^ k • x := by rw [← Module.End.mul_apply, ← map_mul, sq, e]; simp
  have ph (a) : WeilReal.phase (i a) = a.2 := by simp [phase_eq (vi a)]
  have ph' (a) : WeilReal.phase (j * i a) = 0 := by simp [phase_eq (vji a)]
  obtain rfl | k₀ := eq_or_ne k 0
  · obtain ⟨y, ε, m, ne, sign, e, f⟩ : ∃ (y : V) (ε : ℂ), y ∈ U ∧ y ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧ π j y = ε • y ∧ ∀ a, π (i a) y = exp (β * a.1.toAdd * I) • y := by
      by_cases z : π j x + x = 0
      · exact ⟨x, -1, m, ne, by simp [eq_neg_of_add_eq_zero_left z, e]⟩
      · exact ⟨_, 1, add_mem (s j x m) m, z, by simp [jj, e, e', add_comm]⟩
    have f' (a) : π (j * i a) y = (exp (β * a.1.toAdd * I) * ε) • y := by simp [f, e, smul_smul]
    refine ⟨ℂ ∙ y, by simpa, by simpa, fun g => show _ ≤ (ℂ ∙ y).comap (π g) from (span_singleton_le_iff_mem ..).2 <| mem_span_singleton.2 <|
      all (P := fun g => ∃ c : ℂ, c • y = π g y) (fun a => ⟨_, (f a).symm⟩) (fun a => ⟨_, (f' a).symm⟩) g, ?_⟩
    have eq {χ L} (b : WeilReal.Basic χ L) (e : ∀ w, χ w = char π (ℂ ∙ y) w) : ∃ L, FactorOf WeilReal.Basic (char π (ℂ ∙ y)) L := ⟨L, funext e ▸ .basic b⟩
    obtain rfl | rfl := sign
    · refine eq (.one β) (all (fun a => ?_) fun a => ?_) <;> simp [char_eigen ne (f a), char_eigen ne (f' a), pos_eq (vi a), pos_eq (vji a)]
    · refine eq (.sign β) (all (fun a => ?_) fun a => ?_) <;> simp [char_eigen ne (f a), char_eigen ne (f' a), pos_eq (vi a), pos_eq (vji a), ph, ph']
  have o : ⟪x, π j x⟫_ℂ = 0 := by
    have := u.inner (i (1, .exp (Real.pi / 2 / k))) x (π j x)
    rw [e, e', Circle.coe_exp, ← exp_int_mul, show (k : ℂ) * (((Real.pi / 2 / k : ℝ)) * I) = Real.pi / 2 * I by push_cast; field_simp] at this
    simpa [inner_smul_left, inner_smul_right, ← mul_assoc, _root_.neg_eq_self] using this
  have ne' : π j x ≠ 0 := by rwa [← norm_ne_zero_iff, u.norm, norm_ne_zero_iff]
  have m₁ : x ∈ (ℂ ∙ x) ⊔ (ℂ ∙ π j x) := mem_sup_left (mem_span_singleton_self _)
  have m₂ : π j x ∈ (ℂ ∙ x) ⊔ (ℂ ∙ π j x) := mem_sup_right (mem_span_singleton_self _)
  refine ⟨(ℂ ∙ x) ⊔ (ℂ ∙ π j x), by simp [m, s j x m], by simp [ne], fun g => ?_, _,
    (congrArg (FactorOf _ · _) (funext (all (fun a => ?_) fun a => ?_))).mp (.basic (WeilReal.Basic.induced β (Int.natAbs_pos.2 k₀)))⟩
  · change _ ≤ ((ℂ ∙ x) ⊔ (ℂ ∙ π j x)).comap (π g)
    simp only [sup_le_iff, span_singleton_le_iff_mem, mem_comap]
    revert g; apply all <;> simp [e, e', jj, smul_mem, m₁, m₂]
  all_goals rw [char_sup (isOrtho_span.2 (by simpa)), Pi.add_apply]
  · rw [char_eigen ne (e a), char_eigen ne' (e' a), pos_eq (vi a), ph, re_eq_add_conj, map_pow, ← Circle.coe_inv_eq_conj]
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg <;> simp <;> ring
  · simp [ph', k₀, char_line ne, char_line ne', e, e', jj, o, inner_eq_zero_symm.1 o]

variable {p : ℕ} [Fact p.Prime]

theorem _root_.QuaternionForms.IsUnitaryRep.continuous_trace (u : IsUnitaryRep π) : Continuous fun g => (π g).trace ℂ V := by
  have := u.continuous
  simp only [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ V)]; fun_prop

theorem class_prime {χ L} (h : FactorOf (WeilGroup.Basic p) χ L) : Continuous χ ∧ ∀ w (a b : S3), a.1.re = b.1.re → χ (w, a) = χ (w, b) := by
  induction h with
  | basic b => obtain ⟨n, u, -⟩ := b; exact ⟨u.continuous_trace.fst'.mul (by fun_prop), by simp +contextual [spinChar]⟩
  | zero => exact ⟨continuous_const, by simp⟩
  | add _ _ a b => exact ⟨a.1.add b.1, fun w x y e => congr($(a.2 w x y e) + $(b.2 w x y e))⟩
  | neg _ a => exact ⟨a.1.neg, fun w x y e => congr(-$(a.2 w x y e))⟩

theorem weyl (n : ℕ) (z : Circle) : (z.1 - z.1⁻¹) * spinChar n (ofCircle z) = z.1 ^ (n + 1) - z.1⁻¹ ^ (n + 1) := by
  rw [spinChar_ofCircle, Finset.mul_sum]
  convert Finset.sum_range_sub' (fun k => z.1 ^ (n - 2 * k + 1 : ℤ)) (n + 1) using 2 with k
  · rw [show (n - 2 * (k + 1 : ℕ) + 1 : ℤ) = n - 2 * k - 1 by omega, zpow_add_one₀ z.coe_ne_zero, zpow_sub_one₀ z.coe_ne_zero]; ring
  · simp [← zpow_natCast]
  · rw [inv_pow, ← zpow_natCast, ← zpow_neg]; congr 1; omega

theorem exists_prime {π : Representation ℂ (WeilGroup p × S3) V} (u : IsUnitaryRep π) {θ : WeilGroup p} (d : WeilGroup.deg θ = 1) :
    ∃ L, FactorOf (WeilGroup.Basic p) (fun g => (π g).trace ℂ V) L := by
  let ρ : Representation ℂ (WeilGroup p × Circle) V := π.comp (.prodMap (.id _) ofCircle)
  have v : IsUnitaryRep ρ := ⟨fun _ => u.norm _, fun x => (u.continuous x).comp (continuous_id.prodMap continuous_ofCircle)⟩
  obtain ⟨χ, L, h, e⟩ := induct (P := fun f => ∃ χ L, FactorOf (WeilGroup.Basic p) χ L ∧
      ∀ w z, f (w, z) * z.1 - f (w, z⁻¹) * z.1⁻¹ = (z.1 - z.1⁻¹) * χ (w, ofCircle z)) v ⟨_, _, .zero, by simp⟩
    (fun _ _ ⟨_, _, a, e⟩ ⟨_, _, b, f⟩ => ⟨_, _, a.add b, fun w z => by simp only [Pi.add_apply]; linear_combination e w z + f w z⟩) fun U s n => by
    clear_value ρ
    obtain ⟨ψ, x, c, m, ne, e⟩ := exists_eigen v (.inr _ _) (.prodMk_right _) s n
    obtain ⟨k, f⟩ := circle_char ψ c
    obtain ⟨W, mem⟩ : ∃ W : Submodule ℂ V, ∀ x, x ∈ W ↔ x ∈ U ∧ ∀ z, ρ (1, z) x = z.1 ^ k • x :=
      ⟨U ⊓ ⨅ z, Module.End.eigenspace (ρ (1, z)) (z.1 ^ k), by simp⟩
    have act {x} (m : x ∈ W) (w z) : ρ (w, z) x = z.1 ^ k • ρ (w, 1) x := by rw [← map_smul, ← ((mem x).1 m).2, ← Module.End.mul_apply, ← map_mul]; simp
    have t : Stable ρ W := fun ⟨w, z⟩ x m => (mem _).2 ⟨s _ x ((mem x).1 m).1, fun y => by
      rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, act m, act m w z]; simp [mul_zpow, mul_smul]⟩
    have b (n) := FactorOf.basic (WeilGroup.Basic.mk (π := (ρ.subrepresentation W t).comp (.inl _ _)) n
      ⟨fun _ _ => v.norm _ _, fun x => ((v.continuous x).comp (.prodMk_left _)).subtype_mk _⟩ d)
    have ch (w z) : char ρ W (w, z) = z.1 ^ k * ((ρ.subrepresentation W t).comp (.inl _ _) w).trace ℂ W := by
      rw [char_sub t, ← smul_eq_mul, ← map_smul]; congr 1; ext x; exact act x.2 w z
    refine ⟨W, fun x m => ((mem x).1 m).1, W.ne_bot_iff.2 ⟨x, (mem x).2 ⟨m, by simpa [f] using e⟩, ne⟩, t, ?_⟩
    simp only [ch, Circle.coe_inv]
    obtain n | _ | n := k
    · exact ⟨_, _, b n, fun w z => by rw [mul_left_comm, weyl]; simp only [Int.ofNat_eq_natCast, zpow_natCast]; ring⟩
    · exact ⟨_, _, .zero, fun w z => by simp [mul_right_comm _ (LinearMap.trace _ _ _)]⟩
    · exact ⟨_, _, (b n).neg, fun w z => by
        have := z.coe_ne_zero
        rw [Pi.neg_apply, mul_neg, mul_left_comm, weyl]; simp only [zpow_negSucc, inv_pow]; field_simp; ring⟩
  refine ⟨L, (congrArg (FactorOf _ · L) (funext fun ⟨w, q⟩ => ?_)).mp h⟩
  have cls (a b : S3) (e : a.1.re = b.1.re) : (π (w, a)).trace ℂ V = (π (w, b)).trace ℂ V := by
    obtain ⟨g, rfl⟩ := GaussianFoundations.Lie.S3.conj_of_re e
    simpa [← map_mul] using LinearMap.trace_mul_comm ℂ (π (1, g⁻¹)) (π (w, g * a))
  have re : q.1.re = (ofCircle (.exp q.1.re.arccos)).1.re := by
    simp [Real.cos_arccos (neg_le.1 (GaussianFoundations.Lie.S3.re_le (-q))) (GaussianFoundations.Lie.S3.re_le q)]
  have c : Continuous fun t => (w, ofCircle (.exp t)) := by fun_prop
  rw [(class_prime h).2 w _ _ re, cls _ _ re]
  refine congrFun (((class_prime h).1.comp c).ext_on ((Set.countable_range fun n : ℤ => n * Real.pi).dense_compl ℝ) (u.continuous_trace.comp c)
    fun t n => mul_left_cancel₀ (fun z => n (Real.sin_eq_zero_iff.1 ?_)) ((e w (.exp t)).symm.trans ?_)) _
  · rw [← Circle.coe_inv, Circle.coe_inv_eq_conj] at z; simpa using congrArg Complex.im z
  · beta_reduce
    rw [show (ρ (w, (Circle.exp t)⁻¹)).trace ℂ V = _ from cls (ofCircle (Circle.exp t)⁻¹) (ofCircle (.exp t)) (by rw [coe_ofCircle, Circle.coe_inv_eq_conj]; rfl)]
    exact (mul_sub ..).symm.trans (mul_comm ..)

end QuaternionForms.Factors
