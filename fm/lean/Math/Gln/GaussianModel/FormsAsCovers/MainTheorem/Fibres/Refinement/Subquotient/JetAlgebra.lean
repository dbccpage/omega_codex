import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.EvenModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.JetAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.TwoVarietyAlgebra

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)
open Transport (Dom IsAmple)

variable {P P' A' F K : Type} [OpField F] [Divisors P] [Divisors P'] [Ring A'] [Ring K] [Algebra ℚ K] [BigLength K] {d d' : ℕ} {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} {J : Site ↪ Site} {a b h o Φ z z' : Deg H} {e ε l l' : ℝ} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {near} {Z ρ}
  {F' : Tests.Filtration (convex P') d' A'} {w w' : P' → ℝ} {O : Finer.Over (Y.all.deg H)} {V : GrMod O.deg (GenericFibreTheory.Rational.Spaces K)} {y y' : Deg H}
  {Q : Subquotient L J near} {α : Acts F' w w' O (Y.all.cox H) y y'} {φ : O.B' →+* ℕ → Y.flat.Fn} {A : Language.Rich (O.axes (Y.all.axes H))}

local notation "𝐭" => twists Φ z z'

variable (𝒥 : Jets A' Y.flat.Fn Y.all) (same : 𝒥.near = near)
include same

theorem crosses (Q : Subquotient L J near) (zero : F'.X = 0) (E : eqns F' w w') {g : Deg H} {c : ℝ} {n χ u} (c0 : 0 < c) (g0 : 0 ≤ g.1) (unit : u ∈ Grand.Limit.units P')
    (eq : (X.val n · χ) ⊔ 0 = (c • g).1) : letI G := plane w w' (degrees E); IsConvex G → zeros E ⊓ G = 0 → u ≤ c • G →
    (∀ t ≥ (0 : ℝ), ∀ k : ℕ, 𝒥.Matches F' (t • g.1 - k • (X.val n · χ)) (t • G - k • u)) → ∃ k, Subquotient.Crosses J near g (𝒥.right E.1.2.2.toMul.1) (c • g) 0 k := by
  intro cv apart le m
  subst same
  have G0 := (le_inf_iff.1 apart.ge).2
  obtain ⟨k, lt⟩ := exists_nat_gt ((1 + ⌈c⌉₊ + d') / c)
  have k0 : 0 < k := Nat.cast_pos.1 (lt.trans' (by positivity))
  rw [div_lt_iff₀ c0] at lt
  have := skoda (s := 1) zero (Q := (k * c - (1 + ⌈c⌉₊ + d')) • plane w w' (degrees E) + -(k • u))
    (IsConvex.plus (Divisors.smul_mem (sub_pos.2 lt).le cv) (Divisors.unit_mem (neg_mem (nsmul_mem unit k))))
    (Divisors.unit_mem (sub_mem_comm_iff.1 E.2.2.1)) (Divisors.unit_mem (Set.mem_of_eq_of_mem (sub_self (plane w w' (degrees E))) (zero_mem _))) 1 ⌈c⌉₊
  rw [show E.1.2.1 = zeros E from rfl, show E.1.1 = degrees E from rfl, ← sub_inf, apart] at this
  obtain ⟨a, x, b, y, e⟩ := this (sec_congr (F'.one (nsmul_nonneg (sub_nonneg.2 le) k)) (by module))
  have d0 := d'.cast_nonneg (α := ℝ); have ceil := Nat.le_ceil c
  have h₁ := m 1 zero_le_one 0 (sec_congr (Acts.mem_sec E) (by simp))
  have h₂ := m (k * c - 1) (by linarith) k (sec_congr (F'.mul E.2.2.2.2 x) (by change zeros E - plane w w' (degrees E) + _ = _; module))
  have h₃ := m (k * c - c) (by linarith) k (sec_mono y (sub_nonneg.1 ((smul_nonneg (sub_nonneg.2 ceil) G0).trans_eq (by module))))
  have val : (X.val n · (k • χ)) = k • (X.val n · χ) := funext fun _ => map_nsmul ..
  refine Q.exists_crosses k0 (φ := k • χ) (by rw [val, Submodule.coe_smul_of_tower, ← eq]; ext; simp [mul_max_of_nonneg]) (smul_nonneg c0.le g0) le_rfl (by simpa using h₁.2)
    (by convert h₂.2 using 2; ext; simp; ring) ?_
  rw [← 𝒥.map_mul h₁.1 h₂.1, ← mul_assoc, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, one_mul, ← 𝒥.map_one, ← map_sub, ← e, add_sub_cancel_left]
  convert h₃.2 using 2; ext; simp; ring

variable {n : ℕ} [Grand.HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n))] [FormsAsCovers.Graph.RankOne n]
  {P₀ : Type} [Divisors P₀] {c₀ : P₀ → Grand.Chain n} {c : P → Grand.Chain n} {c' : P' → Grand.Chain n} {ℓ ℓ'} {𝓤 : Submodule ℚ (P₀ → ℝ)}
  {α : Acts F' (fast c') (slow c') O (Y.all.cox H) y y'}

theorem feeds (t : Q.IsTrue a o T Z ρ) (above : IsAbove c₀ c ℓ) (above' : IsAbove c₀ c' ℓ') (pos : 0 < l ∧ 0 < l') (poles : y.1 = fast c ∧ y'.1 = slow c)
    (m : ∀ D, ∀ g ≥ 0, D - plane (fast c₀) (slow c₀) g ∈ 𝓤 → 𝒥.Matches F' (ℓ D) (ℓ' D)) (nonneg : ∀ g ≥ 0, 0 ≤ plane (fast c) (slow c) g)
    (left : ∀ g : Deg H, ∀ s ∈ Y.all.sec g, φ (O.hom (Y.all.of g s)) = fun _ => left Y J s)
    (right : ∀ g ≥ 0, ∀ s ∈ F'.sec (plane (fast c') (slow c') g), φ (α.of g s) = fun _ => 𝒥.right s)
    (pencils : ∀ g ∈ [l⁻¹ • ((1, 0) : ℝ × ℝ), l'⁻¹ • (0, 1)], ∃ u ∈ 𝓤, u ∈ Grand.Limit.units P₀ ∧ u ≤ plane (fast c₀) (slow c₀) g ∧
      ∃ n χ, (X.val n · χ) = ℓ u ∧ ℓ u ⊔ 0 = plane (fast c) (slow c) g)
    (jets : ∀ E : eqns F' (fast c') (slow c'), letI x := 𝒥.right E.1.2.2.toMul.1; ∃ (j : ℕ) (w : _), w * x ∈ Z ∧ IsUnit (w * x) ∧ w ∈ Y.wideSec ↑(j • T.deg 1 - (α.form E).g))
    {𝓡 u v} (both : Both c c' c₀ 𝓤 ℓ ℓ' α 𝓡) (pencil : ArePencils c₀ u v) : Q.Feeds (l⁻¹ • y) (l'⁻¹ • y') l l' α φ := by
  have up (g) : ℓ (plane (fast c₀) (slow c₀) g) = plane (fast c) (slow c) g := by simp [above.poles]
  have up' (g) : ℓ' (plane (fast c₀) (slow c₀) g) = plane (fast c') (slow c') g := by simp [above'.poles]
  have coe (g) : (plane y y' g).1 = plane (fast c) (slow c) g := by simp [poles]
  have form (E) : φ (α.form E).x = _ := right _ (degrees_nonneg E) _ (Acts.mem_sec E)
  have eff (E) : 0 ≤ (α.form E).g.1 := (nonneg _ (degrees_nonneg E)).trans (coe _).ge
  refine ⟨⟨pos, by simp [pos.1.ne', pos.2.ne']⟩, left, fun E => ?_, fun E h o apart => ?_, eff, ?fibre⟩
  case fibre =>
    obtain ⟨x, a, b⟩ := both.scalar (neg_mem (above'.unit v.2))
    have e : slow c' = (ℓ' v)⁺ := by simpa using (pencil above' 1 one_pos).2.symm
    have sub : (ℓ' v)⁻ - plane (fast c') (slow c') (0, 1) = -ℓ' v := by simp [e]
    exact ⟨⟨((0, 1), (ℓ' v)⁻, .ofMul x), ⟨⟨le_rfl, zero_le_one⟩, negPart_nonneg _⟩, Set.mem_of_eq_of_mem sub (neg_mem (above'.unit v.2)), sec_congr a (by rw [← sub, neg_sub]), sec_congr b sub.symm⟩,
      rfl, (congrArg _ e).trans ((inf_comm ..).trans (posPart_inf_negPart_eq_zero _))⟩
  · obtain ⟨j, w, mem, unit, wide⟩ := jets E
    have k := m _ _ (degrees_nonneg E) (sub_self (plane (fast c₀) (slow c₀) (degrees E)) ▸ zero_mem 𝓤)
    rw [up, up', ← coe] at k
    replace k := same ▸ (k (Acts.mem_sec E)).2
    exact ⟨_, k, form E, isUnit_of_mul_isUnit_right unit, fun b g => t.inj g mem unit (Q.wide k) wide⟩
  obtain ⟨x, x0, rfl, mem⟩ : ∃ x > (0 : ℝ), x • (α.form E).g = h ∧ x • degrees E ∈ [l⁻¹ • ((1, 0) : ℝ × ℝ), l'⁻¹ • (0, 1)] := by
    obtain ⟨e, rfl⟩ | ⟨e, rfl⟩ := (List.mem_pair.1 o).imp Prod.mk.inj Prod.mk.inj
    exacts [⟨_, inv_pos.2 pos.1, by simp [α.form_g, e]⟩, ⟨_, inv_pos.2 pos.2, by simp [α.form_g, e]⟩]
  obtain ⟨u, own, unit, le, i, χ, val, eq⟩ := pencils _ mem
  rw [form]
  refine crosses 𝒥 same Q α.zero E (χ := χ) x0 (eff E) (above'.unit unit) (by rw [val, eq, ← coe, map_smul]; rfl) (α.nef (degrees_nonneg E)).1 apart
    (by simpa only [map_sub, map_smul, up', sub_nonneg] using above'.nonneg (sub_nonneg.2 le)) fun t t0 k => ?_
  simpa only [map_sub, map_smul, map_nsmul, up, up', val, α.form_g, coe] using
    m (plane (fast c₀) (slow c₀) (t • degrees E) - k • u) _ (smul_nonneg t0 (degrees_nonneg E)) (by rw [sub_sub_cancel_left]; exact neg_mem (nsmul_mem own k))

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
