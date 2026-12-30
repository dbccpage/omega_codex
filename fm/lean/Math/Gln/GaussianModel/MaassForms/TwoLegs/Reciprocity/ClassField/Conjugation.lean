import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.FixedField
import Gln.GaussianModel.Foundations.Theta.Rational
import Gln.GaussianModel.Foundations.Hecke.CompactDual

noncomputable section
namespace Maass.Legs.ReciprocityClassField.ClassField
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology
open GaussianFoundations.Ideles (Place Onto pnorm primeClass)
open scoped IsMulCommutative

variable {F : Type} [Field F] [NumberField F] {Y Y₀ Z : Flow} {q : Onto F Y} {q₀ : Onto ℚ Y₀}

variable (q q₀) in
structure Norms where
  two : Module.finrank ℚ F = 2
  bar : Y →ₜ* Y
  norm : Y →ₜ* Y₀
  incl : Y₀ →ₜ* Y
  bar_bar (c) : bar (bar c) = c
  pos_bar (c) : Y.pos (bar c) = Y.pos c
  pos_norm (c) : Y₀.pos (norm c) = Y.pos c
  incl_norm (c) : incl (norm c) = c * bar c
  incl_real (t) : incl (Y₀.real t) = Y.real (2 * t)
  bar_prime : ∀ V ∈ 𝓝 1, ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 𝔮, 𝔭 ≠ 𝔮 → pnorm 𝔭 = p → pnorm 𝔮 = p → bar (q.map (primeClass 𝔭)) / q.map (primeClass 𝔮) ∈ V
  norm_prime : ∀ V ∈ 𝓝 1, ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 v, pnorm 𝔭 = p → pnorm v = p → norm (q.map (primeClass 𝔭)) / q₀.map (primeClass v) ∈ V

theorem real_of_connected (q₀ : Onto ℚ Y₀) {g : ℝ → Y₀} (c : Continuous g) (one : g 0 = 1) (t) : g t = Y₀.real (Y₀.pos (g t)) := by
  suffices Y₀.phase (g t) = 1 by simpa [this] using (Y₀.real_mul_phase (g t)).symm
  by_contra n
  obtain ⟨Z, f, lie, ker⟩ := exists_lie_hom (isOpen_ne.mem_nhds (Ne.symm n))
  have := GaussianFoundations.Theta.finite_ker (q₀.trans f) lie
  have := PreconnectedSpace.constant inferInstance (f := fun t => (⟨_, Z.pos_phase (f (g t))⟩ : Z.ker)) (by fun_prop) (x := t) (y := 0)
  exact ker _ (by simpa [one, Flow.phase_apply] using congrArg Subtype.val this) rfl

variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} {div : Place F → L.Div} {div₀ : Place ℚ → L.Div}
  {ι : Type} [Finite ι] {X : L.Sub ι} {N : Cover Θ Z} {z g γ : Z} {c : Y}

namespace Setup
variable (S : Setup Θ q div) (m : Norms q q₀)

variable (N) in
def delta (γ z : Z) : Y := S.art N (γ * z * γ⁻¹) / m.bar (S.art N z)

section
variable (le : S.LF ≤ N.field)
include le

theorem index : (S.group N).index ∣ 2 := S.index_dvd S.deg (S.field_le_LF.trans le)

theorem isOpen_group : IsOpen (S.group N : Set Z) := S.isOpen_fixingSubgroupOfFlow S.deg (S.field_le_LF.trans le)

theorem artinMap_one : S.art N 1 = 1 := S.art_eq_of_mem_rel le (one_mem _)

theorem continuousAt_artinMap (h : z ∈ S.group N) : ContinuousAt (S.art N) z :=
  ((continuousOn_iff_continuous_domRestrict (f := S.art N) (s := S.group N)).2 (map_continuous (S.artinHom le))).continuousAt ((S.isOpen_group le).mem_nhds h)

theorem artin_conj_of_mem (k : g ∈ S.group N) (h : z ∈ S.group N) : S.art N (g * z * g⁻¹) = S.art N z := by
  have := q.isMulCommutative
  exact (S.art_eq_of_mem_rel le (mul_mem (mul_mem (S.rel_artinMap le k) (S.rel_artinMap le h)) (inv_mem (S.rel_artinMap le k)))).trans (mul_inv_cancel_comm ..)

theorem artin_conj_eq_of_notMem (out : γ ∉ S.group N) (k : g ∉ S.group N) (h : z ∈ S.group N) : S.art N (g * z * g⁻¹) = S.art N (γ * z * γ⁻¹) := by
  rw [← S.artin_conj_of_mem le ((mul_mem_iff (S.index le)).2 (iff_of_false k (mt inv_mem_iff.1 out))) ((conj_mem_iff (a := γ) (S.index le)).2 h)]; group

variable (out : γ ∉ S.group N) (χ : Y →ₜ* Circle)
include out

theorem delta_frob {V} (o : V ∈ 𝓝 1) : ∀ᶠ x in most Θ.primes, x ∈ S.θ.given → ∀ u, Frob N x u → χ (S.delta N m γ u) ∈ V := by
  have := q.isMulCommutative
  obtain ⟨Z', M, f, lie, r, ker, mem⟩ := exists_lie_sub N (inter_mem ((S.isOpen_group le).mem_nhds (one_mem _))
    (((map_continuous χ).continuousAt.comp (S.continuousAt_artinMap le (one_mem _))).preimage_mem_nhds ((Circle.isOpen_centeredArc (Real.pi / 2)).mem_nhds
      ⟨0, by simp [Real.pi_pos], by simp [S.artinMap_one le]⟩)))
  have triv z (e : f z = 1) : χ (S.art N z) = 1 := Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ => by
    rw [← map_pow, ← S.art_eq_of_mem_rel le (z := z ^ n) (c := _ ^ n) (pow_mem (S.rel_artinMap le (ker z e).1) n)]; exact (ker _ (by simp [e])).2
  have lo : S.field ≤ M.field := fun _ _ X k => mem (le (S.field_le_LF k)) fun g e =>
    phase_eq (z := g) (by rw [← f.pos_map, e, Z'.pos_one]) ▸ (ker g e).1 _ X k (le (S.field_le_LF k))
  obtain ⟨W, w, split⟩ := exists_nhds_one_split4 ((map_continuous χ).tendsto' 1 1 (map_one _) o)
  have near := S.artin_frob_near_cls le (inter_mem (inv_mem_nhds_one Y w) ((map_continuous m.bar).tendsto' 1 1 (map_one _) w))
  filter_upwards [near, S.most_partner lo m.two lie (near.and (most_le_likely (exists_frob N))),
    most_le_likely (likely_large (m.bar_prime _ (inv_mem_nhds_one Y w)))] with x near partner conj given u a
  obtain ⟨𝔭, s⟩ := S.ours.given.1 given
  obtain ⟨v, 𝔮, ne, t, ⟨near', u', b⟩, swap⟩ := partner 𝔭 s
  obtain ⟨g, moves, e⟩ := f.surjective.exists.1 (swap ne s t (u := f u) (u' := f u') (a.map r) (b.map r))
  replace moves : g ∉ S.group N := fun k => moves <| mem_fixers.2 fun _ _ X x y => by
    rw [show Z'.phase (f g) = f (Z.phase g) by simp [Flow.phase_apply]]; exact (r.act_eq _ y).trans (k _ X x (r.le y))
  replace e : f ((g * u * g⁻¹)⁻¹ * u') = 1 := by simp only [map_mul, map_inv, e, inv_mul_cancel]
  obtain ⟨k, -, near⟩ := near given u a
  have same : χ (S.art N u') = χ (S.art N (γ * u * γ⁻¹)) := by
    rw [← mul_inv_cancel_left (g * u * g⁻¹) u', S.artinMap_level_mul le ((conj_mem_iff (S.index le)).2 k) (ker _ e).1, map_mul, triv _ e, mul_one, S.artin_conj_eq_of_notMem le out moves k]
  rw [delta, map_div, ← same, ← map_div, ← Set.mem_preimage]
  convert split (Set.mem_inv.1 (near' (S.ours.given.2 ⟨𝔮, t⟩) u' b).2.1) (Set.mem_inv.1 (conj 𝔭 𝔮 ne s.1 t.1)) near (mem_of_mem_nhds w) using 1
  rw [S.ours.cls s, S.ours.cls t, mul_comm (S.art N u)⁻¹, mul_comm (S.art N u')⁻¹]; simp [div_eq_mul_inv, mul_assoc]

theorem char_delta (h : z ∈ S.group N) : χ (S.delta N m γ z) = 1 := by
  have := q.isMulCommutative
  have index := S.index le
  have mul {y z} (a : y ∈ S.group N) (b : z ∈ S.group N) : S.delta N m γ (y * z) = S.delta N m γ y * S.delta N m γ z := by
    rw [delta, ← conj_mul, S.artinMap_level_mul le ((conj_mem_iff index).2 a) ((conj_mem_iff index).2 b), S.artinMap_level_mul le a b, map_mul, mul_div_mul_comm]; rfl
  have far {z} (h : z ∈ S.group N) : Tendsto (fun t => χ (S.delta N m γ z) * χ (S.delta N m γ (Z.real t))) atTop (𝓝 1) := fun V o => by
    obtain ⟨W, w, split⟩ := exists_nhds_one_split o
    have c : ContinuousAt (S.delta N m γ) z := ((S.continuousAt_artinMap le ((conj_mem_iff index).2 h)).comp (f := (γ * · * γ⁻¹)) (by fun_prop)).div'
      ((map_continuous m.bar).continuousAt.comp (S.continuousAt_artinMap le h))
    replace c := ((map_continuous χ).continuousAt.comp c).tendsto.const_div' (χ (S.delta N m γ z))
    rw [Function.comp_apply, div_self'] at c
    refine (dense_frob N (Q := fun y => y ∈ S.group N → χ (S.delta N m γ y) ∈ W) ?_ (inter_mem ((S.isOpen_group le).mem_nhds h) (c w))).mono fun t ⟨u, a, k, b⟩ => ?_
    · filter_upwards [S.delta_frob m le out χ w, S.delta_frob m le out (χ.comp m.bar) (inv_mem_nhds_one _ w),
        most_le_likely (S.frob_fixes S.deg (S.field_le_LF.trans le))] with x a b given u f g k
      rw [conj_mem_iff index] at k
      replace given := S.ours.given.2 ((given u f).1 k)
      rw [delta, show γ * (g * u * g⁻¹) * γ⁻¹ = γ * g * u * (γ * g)⁻¹ by group]
      by_cases i : g ∈ S.group N
      · rw [S.artin_conj_of_mem le i k, S.artin_conj_eq_of_notMem le out (mt (mul_mem_cancel_right i).1 out) k]; exact a given u f
      · rw [S.artin_conj_eq_of_notMem le out i k, S.artin_conj_of_mem le ((mul_mem_iff index).2 (iff_of_false out i)) k]; simpa [delta, m.bar_bar] using b given u f
    obtain ⟨y, rfl⟩ := mul_right_surjective (Z.real t) u
    simp only [Z.real_neg, mul_inv_cancel_right] at k b
    simpa [mul k (real_mem_fixingSubgroupOfFlow t), ← mul_assoc] using split _ b _ (a (mul_mem k (real_mem_fixingSubgroupOfFlow t)))
  have one := far (one_mem _)
  simp only [show S.delta N m γ 1 = 1 by simp [delta, S.artinMap_one le], map_one, one_mul] at one
  simpa using tendsto_nhds_unique (one.const_mul _) (far h)

omit χ

theorem conj_rel (r : (z, c) ∈ S.rel N) : (γ * z * γ⁻¹, m.bar c) ∈ S.rel N := by
  have := q.isMulCommutative
  have h := S.mem_of_rel (S.field_le_LF.trans le) r
  have s := S.rel_artinMap le ((conj_mem_iff (a := γ) (S.index le)).2 h)
  suffices S.delta N m γ z = 1 by rwa [div_eq_one.1 this, S.art_eq_of_mem_rel le r] at s
  have p : Y.pos (S.delta N m γ z) = 0 := by simp [delta, ← Spread.rel_pos s, m.pos_bar, S.art_eq_of_mem_rel le r, Spread.rel_pos r]
  by_contra n
  obtain ⟨χ, k⟩ := HeckeCharacters₂.exists_char (a := Zeros.toKer Y (S.delta N m γ z)) fun e => n ((phase_eq p).symm.trans (congrArg Subtype.val e))
  exact k (S.char_delta m le out (χ.comp ⟨Zeros.toKer Y, Zeros.continuous_toKer Y⟩) h)

omit out in
theorem continuous_flow : Continuous fun t => S.art N (Z.real t) := (map_continuous (S.artinHom le)).comp (Z.continuous_real.subtype_mk real_mem_fixingSubgroupOfFlow)

omit out in
include m in
theorem flow_rel (t) : (Z.real t, Y.real t) ∈ S.rel N := by
  obtain ⟨γ, out, -⟩ := Subgroup.index_eq_two_iff_exists_notMem_and'.1 ((S.index_fixingSubgroupOfFlow S.deg (S.field_le_LF.trans le)).trans m.two)
  have r := S.rel_artinMap le (real_mem_fixingSubgroupOfFlow (t / 2))
  have s := mul_mem r (S.conj_rel m le out r)
  rwa [Prod.mk_mul_mk, ← Z.real_comm _ γ, mul_inv_cancel_right, ← Z.real_add, add_halves, ← m.incl_norm,
    real_of_connected q₀ (g := fun t => m.norm (S.art N (Z.real t))) ((map_continuous m.norm).comp (S.continuous_flow le)) (by simp [S.artinMap_one le]),
    m.incl_real, m.pos_norm, ← Spread.rel_pos r, Z.pos_real, mul_div_cancel₀ _ two_ne_zero] at s

end

theorem isGalois_of_normal (h : ∀ {Z : Flow} {N : Cover Θ Z}, S.LF ≤ N.field → ∀ γ ∉ S.group N, ∀ z, (z, 1) ∈ S.rel N → (γ * z * γ⁻¹, 1) ∈ S.rel N) :
    IsGaloisExt Θ.field S.LF := by
  obtain ⟨⟨Z, N⟩, (le : S.LF ≤ N.field)⟩ := S.eventually_le.exists
  let ρ := N.act.restrict S.act.constants_le le fun _ _ γ X k => by
    by_cases i : γ ∈ S.group N
    · exact Spread.rel_act (S.rel_artinMap le i) k (le k) ▸ S.act.mem _ k
    refine mem_of_fixingSubgroupOfFlow le_classField le (N.act.mem _ (le k)) fun g f p => ?_
    simpa [le k, k, Acts.one_apply] using congrArg (N.act γ ·) (Spread.rel_act
      (h le γ i g ⟨by simpa, fun _ _ X a b => (phase_eq p ▸ f _ X a b).trans (S.act.one_apply a).symm⟩) k (le k))
  have : ρ.fixed = Θ.field := le_antisymm (fun κ (_ : Finite κ) X k => N.fixed (le (ρ.fixed_le k)) (ρ.fixed_apply.1 k).2) (Above.le_fixed ⟨_, ρ, le_classField, N.act_theta⟩)
  exact this ▸ ρ.isGaloisExt

include m in
theorem isGalois : IsGaloisExt Θ.field S.LF := S.isGalois_of_normal fun le _ out _ r => map_one m.bar ▸ S.conj_rel m le out r

theorem rat (S : Setup Θ q₀ div₀) : IsGaloisExt Θ.field S.LF ∧ (S.LF ≤ N.field → S.group N = ⊤ ∧ ∀ t, (Z.real t, Y₀.real t) ∈ S.rel N) := by
  have top {Z : Flow} {N : Cover Θ Z} (le : S.LF ≤ N.field) : S.group N = ⊤ :=
    Subgroup.index_eq_one.1 ((S.index_fixingSubgroupOfFlow S.deg (S.field_le_LF.trans le)).trans (Module.finrank_self ℚ))
  refine ⟨S.isGalois_of_normal fun le => by simp [top le], fun le => ⟨top le, fun t => ?_⟩⟩
  have r := S.rel_artinMap le (real_mem_fixingSubgroupOfFlow t)
  have p := Spread.rel_pos r
  rwa [real_of_connected q₀ (S.continuous_flow le) (by simp [S.artinMap_one le]), ← p, Z.pos_real] at r

omit [HasCopies L] in
theorem norm_act (S₀ : Setup Θ q₀ div₀) (h : S₀.LF X) : S.LF X ∧ ∀ c, S.act c X = S₀.act (m.norm c) X := by
  have a : S.θ.IsCode fun c => S₀.act (m.norm c) X := isCode_comp (S₀.spread.isCode_act h) m.norm m.pos_norm fun ε e => most_le_likely <| by
    filter_upwards [S₀.factors.likely_selects, likely_large (m.norm_prime _ (Metric.ball_mem_nhds 1 e))] with x ⟨v, sel⟩ near g
    obtain ⟨𝔭, s⟩ := S.ours.given.1 g
    obtain ⟨f, a, b, d⟩ := exists_pnorm_eq_pow (mem_primesAbove.1 sel.mem)
    rw [le_antisymm (b.trans (Module.finrank_self ℚ).le) a, pow_one] at d
    refine ⟨S₀.ours.given.2 ⟨v, d, sel⟩, ?_⟩
    rw [← dist_div_right _ _ (S₀.θ.cls x), div_self', S.ours.cls s, S₀.ours.cls ⟨d, sel⟩]; exact near 𝔭 v s.1 d
  simpa only [one_mul, map_one, S₀.act.one_apply h] using And.intro (code_mem a 1) (S.spread.act_code a · 1)

end Setup
end Maass.Legs.ReciprocityClassField.ClassField
