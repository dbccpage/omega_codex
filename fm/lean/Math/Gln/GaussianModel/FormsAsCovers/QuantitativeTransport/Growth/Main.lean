import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Growth.UnitPowers
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Growth.Denominator
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Growth.ConstantExtension
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.Defs

noncomputable section
namespace FormsAsCovers.Rate
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety FormsAsCovers.Sheaf FormsAsCovers.Sheaf.Growth Set Filter Topology
open Submodule (span subset_span span_le)
open UltraPower (diag)
open Grand.Toric (seg)
open scoped Pointwise

section
variable {K F : Type} [OpField K] [OpField F] [Consts K F] {Λ : ℝ} {V : Set F}

theorem exists_terms {y : ℕ → F} {x} (m : x ∈ span (UltraPower K late)ᵐᵒᵖ (diag late '' V) ⊔ ideal _ (UltraPower.mk late y)) :
    ∃ z : ℕ → F, .mk late z = x ∧ ∀ i, z i ∈ span Kᵐᵒᵖ (V ∪ ideal K (y i)) := by
  rw [← (ideal _ _).span_eq, ← Submodule.span_union] at m
  induction m using Submodule.span_induction with
  | mem x m =>
    obtain ⟨s, m, rfl⟩ | ⟨c, rfl⟩ := m
    · exact ⟨fun _ => s, rfl, fun _ => subset_span (.inl m)⟩
    obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late c
    exact ⟨y * c, map_mul .., fun i => subset_span (.inr ⟨c i, rfl⟩)⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b => obtain ⟨z, rfl, a⟩ := a; obtain ⟨w, rfl, b⟩ := b; exact ⟨z + w, map_add .., fun i => add_mem (a i) (b i)⟩
  | smul c _ _ a =>
    obtain ⟨z, rfl, a⟩ := a
    obtain ⟨b, e⟩ := UltraPower.mk_surjective late c.unop
    exact ⟨_, by rw [smul_eq, ← e, emb_mk, ← map_mul]; rfl, fun i => Submodule.smul_mem _ (.op (b i)) (a i)⟩

theorem excess_diag_eq (f : V.Finite) (p : 0 < Λ) : excess (UltraPower K late) Λ (diag late '' V) ∅ = excess K Λ V ∅ := by
  refine (excess_image_le (diag late).toRingHom (diag late).toRingHom (fun a => (emb_mk fun _ => a).symm) V ∅).trans_eq' (by rw [image_empty]; rfl) |>.antisymm
    (le_excess fun y r r0 h => ?_)
  obtain ⟨y, rfl⟩ := UltraPower.mk_surjective late y
  rw [Submodule.span_empty, bot_sup_eq] at h
  have key : ∀ c > 0, Rk (span (UltraPower K late)ᵐᵒᵖ (diag late '' V)) (ideal _ (UltraPower.mk late y)) ≠ ⊤ → ∀ᶠ i in late,
      excess K Λ V (ideal K (y i)) ≤ (Rk (span (UltraPower K late)ᵐᵒᵖ (diag late '' V)) (ideal _ (UltraPower.mk late y))).toReal / Λ + c := by
    clear h
    induction V, f using Finite.induction_on with
    | empty => exact fun c z _ => .of_forall fun _ => (excess_eq_zero (empty_subset _)).trans_le (by positivity)
    | @insert s V _ _ ih =>
      intro c z fin
      rw [image_insert_eq, Submodule.span_insert, sup_comm, Rk.sup_left] at fin ⊢
      obtain ⟨f, g⟩ := ENNReal.add_ne_top.1 fin
      obtain ⟨a, small, m⟩ := exists_of_Rk_lt ((ENNReal.lt_ofReal_iff_toReal_lt g).2 (lt_add_of_pos_right _ (mul_pos p (half_pos z))))
      obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late a
      obtain ⟨t, e, m⟩ := exists_terms m
      have lim := ((UltraPower.tendsto_rank late a).div_const Λ).add ((UltraPower.mk_eq_mk late (x := (fun _ => s) - (fun _ => s) * fun i => emb K F (a i)) (y := t)).1
        (by rw [e, smul_eq, MulOpposite.unop_op, emb_mk, map_sub, map_mul]; rfl))
      filter_upwards [ih _ (half_pos z) f, lim.eventually_le_const ((add_zero _).trans_lt (div_lt_div_of_pos_right small p))] with i old new
      grw [← union_singleton, excess_union_le, old, (excess_le (by positivity) ?_).trans new, ENNReal.toReal_add f g]
      · exact le_of_eq (by field_simp; ring)
      rw [mul_div_cancel₀ _ p.ne']
      exact Rk_span_le_norm (Submodule.mem_sup.2 ⟨_, m i, _, dvd_rfl, by simp⟩)
  refine le_of_forall_pos_le_add fun c z => ge_of_tendsto (((UltraPower.tendsto_rank late y).const_add r).add_const c) ?_
  filter_upwards [key c z (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)] with i le
  grw [excess_triangle V (ideal K (y i)), le, excess_le_norm (y := y i) fun _ => Submodule.mem_sup_right, ENNReal.toReal_le_of_le_ofReal (by positivity) h,
    mul_div_cancel_left₀ _ p.ne', add_right_comm]

end

variable {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ} {X : Variety K E d} {D Q : Val E → ℝ} {δ ε : ℝ} {φ : E} {N : Set X.F}

variable (X) in
@[simps] def sections (D : Val E → ℝ) (z : 0 ≤ D) (φ : E) : Match.Sections (UltraPower K late) X.Lim where
  sec n := X.𝒜 (n • D)
  const n a := X.𝒜_mono (nsmul_nonneg z n) (X.const_mem a)
  mul a b := add_nsmul D .. ▸ X.mul_mem a b
  copy g _ _ := X.copy_mem g
  ξ := X.unit φ

theorem isMove_of_narrow {z} : Narrow X.toPads D δ N → ∃ b, (sections X D z φ).IsMove δ (diag late '' N) b := by
  rintro ⟨σ, y, u, small, h⟩
  have : ∀ f ∈ diag late '' N, ∃ b ∈ X.𝒜 (1 • D), y ∣ od σ * ev f - b := forall_mem_image.2 fun s m => by rw [one_nsmul, ← (commute_evenEmbedding_oddEmbedding ..).eq]; exact h s m
  choose! b h using this
  exact ⟨b, od σ, y, u.map od, small, h⟩

theorem eventually_isMove (z φ) (ab : Ring.Absorbs X (D - Q)) (pos : 0 < δ) : ∀ᶠ N in X.sections Q, ∃ b, (sections X D z φ).IsMove δ (diag late '' N) b :=
  let ⟨_, p, le⟩ := ab
  (X.axioms.eventually_move Q p pos).mono fun _ h => isMove_of_narrow ((Narrow.of_moves h).mono (le_sub_iff_add_le'.1 le) le_rfl)

theorem eventually_copies (k : ℕ) {U} (u : U ∈ X.sections Q) : ∀ᶠ N in X.sections Q, ∀ g : Fin k → 𝔖, (⋃ i, (g i • ·) '' N) ∈ U := by
  induction k generalizing U with
  | zero => exact (X.eventually_span u).mono fun _ h _ => h 1 _ (by simp) (by simp)
  | succ k ih =>
    obtain ⟨V, v, sub⟩ := mem_prod_self_iff.1 (X.tendsto_union u)
    filter_upwards [ih v, X.eventually_span v, X.eventually_finite Q] with N a b f g
    rw [iUnion_fin_add_one_eq_iUnion_succ]
    exact sub (mk_mem_prod (b (g 0)⁻¹ _ (f.image (g 0 • ·)) (by simp only [image_image, inv_smul_smul, image_id', subset_span])) (a (g ·.succ)))

theorem tendsto_insert_one (z : 0 ≤ Q) : Tendsto (insert 1) (X.sections Q) (X.sections Q) :=
  have one : Tendsto (fun _ => 1) (X.sections Q) (X.sections Q) := fun _ u => mem_map.2 (univ_mem' fun _ => X.one_mem_sections (X.sections_mono z u))
  (X.tendsto_union.comp (one.prodMk tendsto_id)).congr fun _ => singleton_union

namespace IsUniform
variable (u : IsUniform X)
include u

theorem separates (pos : 0 < ε) : ∃ δ > 0, ∃ θ > 0, ∀ D z φ, IsNarrowPolytope X θ D φ → (sections X D z φ).HasDenominators ε δ ∧ (sections X D z φ).Separates ε δ := by
  obtain ⟨m, small⟩ := exists_nat_one_div_lt pos
  obtain ⟨θ, θ0, rich⟩ := exists_unit_powers_growth d (half_pos pos)
  obtain ⟨δ, δ0, lt⟩ := exists_between (show 0 < min (3 ^ (d + 1) * (m + 1 : ℕ) ^ 2 : ℝ)⁻¹ (min 1 (ε / 2)) by positivity)
  simp only [lt_min_iff] at lt
  rw [one_div, ← Nat.cast_add_one] at small
  refine ⟨δ, δ0, θ, θ0, fun D z φ slim => ⟨fun N y le h => ?_, fun V f sub μ one big J => ?_⟩⟩
  · obtain ⟨σ, ms, big, b, mb, c, sc, h⟩ := exists_denominator (D := 4 • D) u.even (by have := slim.1; fun_prop) (slim.big.mono (le_self_nsmul z (by simp))) (m + 1) N (le.trans_lt lt.1) h
    exact ⟨σ, ms, by linarith, b, mb, c, by linarith, h⟩
  refine le_trans (by linarith) ((rich slim f (by simpa using sub) μ (by positivity) J).trans (excess_mono (by grw [lt.2.1, one_mul]) ?_ le_rfl))
  rintro _ ⟨_, ⟨j, l, rfl⟩, s, m, rfl⟩
  exact ⟨s, m, _, ⟨j, l, rfl⟩, ((X.commute_unit φ s).pow_left j).symm⟩

theorem hasRay (r : ℕ) (pos : 0 < δ) : ∃ e : ℕ, ∀ D z φ Q, Edges r D → Ring.Absorbs X D → Ring.Absorbs X (D - Q) → ∀ k : ℕ,
    ∀ᶠ N in X.sections Q, ∀ g : Fin k → 𝔖, (sections X D z φ).HasRay δ e (⋃ i, (g i • ·) '' (diag late '' N)) := by
  refine (u.rays r pos).imp fun e h D z φ Q edges ab room k => ?_
  refine (eventually_copies k (((h D edges ab).filter_mono (X.sections_mono (sub_nonneg.1 room.nonneg))).and
    ((eventually_isMove z φ room pos).and (X.eventually_finite Q)))).mono fun N h g => ?_
  obtain ⟨⟨μ, one, R, few, narrow⟩, move, f⟩ := h g
  obtain ⟨W, eq⟩ := Powers.exists_ray_image (K' := UltraPower K late) R (diag late) (by positivity) fun _ f _ => excess_diag_eq f
  rw [show ⋃ i, (g i • ·) '' (diag late '' N) = diag late '' ⋃ i, (g i • ·) '' N by simp only [image_iUnion, image_image, map_smul]]
  refine ⟨move, μ, one, W, ?_, eq ▸ isMove_of_narrow narrow⟩
  rw [eq, ← image_tens, ← image_empty (diag late)]
  exact (excess_image_le (diag late).toRingHom (diag late).toRingHom (fun a => (emb_mk fun _ => a).symm) ..).trans few

end IsUniform

variable (X) in
def scaled (φ : E) (n p : ℕ) : Val E → ℝ := (n : ℝ)⁻¹ • (X.H + seg (p • φ))

theorem scaled_nonneg {n p} : 0 ≤ scaled X φ n p := smul_nonneg (by positivity) (add_nonneg X.H_nonneg (Toric.seg_nonneg _))

theorem edges_smul {r} {q : ℚ} (p : 0 ≤ (q : ℝ)) : Edges r D → Edges r ((q : ℝ) • D) := by
  have e (φ : E) : seg (q • φ) = (q : ℝ) • seg φ := by ext G; simp [seg, map_rat_smul, Rat.smul_def, mul_max_of_nonneg _ _ p]
  exact fun ⟨φ, a, b, c⟩ => ⟨(q • φ ·), fun j => by grw [e, a], smul_nonneg p b, by simp only [e, ← Finset.smul_sum]; gcongr⟩

theorem IsUniform.rates (u : IsUniform X) (fibre : X.vol X.H < X.vol (X.H + seg φ)) (pos : 0 < ε) : ∃ δ > 0, ∃ n₀ > 0, ∀ δ' > 0, ∃ e : ℕ, ∀ n ≥ n₀, ∀ p > 0,
    letI S := sections X (scaled X φ n p) scaled_nonneg (p • φ)
    S.HasDenominators ε δ ∧ S.Separates ε δ ∧ ∀ Q, Ring.Absorbs X (scaled X φ n p - Q) → ∀ k : ℕ,
      ∀ᶠ N in X.sections Q, ∀ g : Fin k → 𝔖, S.HasRay δ' e (⋃ i, (g i • ·) '' (diag late '' N)) := by
  obtain ⟨δ, δ0, θ, θ0, h⟩ := u.separates pos
  obtain ⟨m, slim⟩ := eventually_atTop.1 (eventually_isNarrowPolytope fibre θ0)
  obtain ⟨r, edges⟩ := exists_edges X.polytope X.H_nonneg
  refine ⟨δ, δ0, m + 1, m.succ_pos, fun δ' z => (u.hasRay (r + 1) z).imp fun e ray n l p p0 => ?_⟩
  have slim := slim n (by omega) p p0
  exact and_assoc.1 ⟨h _ _ _ slim, fun Q => ray _ _ _ Q (by simpa [scaled] using edges_smul (q := (n : ℚ)⁻¹) (by positivity) (edges.add (edges_seg (p • φ)))) slim.big⟩

end FormsAsCovers.Rate
