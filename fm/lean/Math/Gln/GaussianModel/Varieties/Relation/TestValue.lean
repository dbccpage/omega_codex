import Gln.GaussianModel.Varieties.Relation.Tuples
import Gln.GaussianModel.Varieties.Relation.OmegaAction

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked MulOpposite
open RamanujanBound (IsHard)
variable {S : Blocks} {F R J : Type} [OpField F] [OpField R]

namespace Omega
variable {V V' : Type} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] (X : Marked R R (J ⊕ Option J) V)

theorem solve_left (s : Finset J) (v : Option J → R) :
    X.solve (s.disjSum {none}) (·.elim (v none) (Sum.elim (fun j => v (some j)) 1)) = (X.reindex .inl).solve s v ⊓ X.mark (.inr none) := by
  ext; simp [mem_solve, Option.forall, and_assoc]

theorem solve_right [FinDim R X.top] {y : Marked R R J V'} {φ : V →ₗ[R] V'} (lin : (X.reindex .inl).Linear y φ) (top : X.top.map φ ≤ y.top)
    (h : ∀ j, ∀ v ∈ X.top, v ∈ X.mark (.inr j) ↔ φ v ∈ y.cond j) (s : Finset J) (v) :
    letI d (v : Option J → R) := rdim R (X.solve (.disjSum ∅ s.insertNone) (·.elim 0 (·.elim 0 v))); d v - d 1 = rdim R ↥(X.top.map φ ⊓ y.solve s v) := by
  have (v : _) : X.solve (.disjSum ∅ s.insertNone) (·.elim 0 (·.elim 0 v)) = X.top ⊓ (y.solve s v).comap φ := Submodule.ext fun r =>
    X.mem_solve.trans (and_congr_right fun m => by simp [mem_solve, Option.forall, h _ _ (X.act_top _ m), top ⟨r, m, rfl⟩, ← lin _ r])
  beta_reduce
  rw [this, this, (Submodule.eq_bot_iff (y.solve s 1)).2 fun v m => by simpa using (y.mem_solve.1 m).2 none, ← realModuleDim_inf_ker_add_map φ (_ ⊓ _), inf_assoc,
    inf_of_le_right φ.ker_le_comap, Submodule.map_inf_eq_map_inf_comap]
  exact add_sub_cancel_left ..

theorem exists_quotient (a : F) (G : Option J → F) (h : ∀ j, proj a (G none) * G j = 0) : ∃ g : Option J → F, (∀ j : J, proj a a * (G none * g j) = proj a a * G j) ∧
    proj a a * (G none * g none) = 0 ∧ ∃ b, g none = 1 - b * proj a a * G none := by
  obtain ⟨b, e⟩ := OpField.regular (proj a a * G none)
  refine ⟨fun j => j.elim (1 - b * proj a a * G none) (b * proj a a * G ·), fun j => ?_, by dsimp; linear_combination (norm := noncomm_ring) -e, b, rfl⟩
  have : (1 - proj a a * G none * b) * proj a a * proj a (G none) = _ :=
    (mul_proj (.id F)).2 ⟨by simp [mul_assoc, proj_left], by dsimp; linear_combination (norm := noncomm_ring) -e⟩
  dsimp; linear_combination (norm := noncomm_ring) this * G j - (1 - proj a a * G none * b) * proj a a * h j

end Omega

namespace Germs
open Omega
variable [Algebra Qbar F] [Algebra Qbar R] (γ : Germs F R) (b₀ : ℕ) (μ : ∀ ⦃α : Type⦄ [Fintype α], Problem S F α → ℝ) (m : J → S.Mark)

def Val (θ : Finset J → (Option J → F) → ℝ) (r : ℝ) : Prop :=
  ∃ c ≥ 0, ∃ f, (∀ s v, θ s v = c * pair s v f) ∧ γ.RegularFrom b₀ (tuple m f) ∧ r = c * μ (tuple m f)

variable {V V' V'' : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, AddCommGroup (V' i)] [∀ i, Module R (V' i)]

def type (w : ℕ → ℝ) (x : ∀ i, Marked R R J (V i)) (s : Finset J) (v : Option J → F) : ℝ := limUnder γ.filter fun i => rdim R ((x i).solve s (γ.stage v i)) / w i

variable {γ b₀ μ m} {w : ℕ → ℝ} {x : ∀ i, Marked R R J (V i)} [∀ i, FinDim R (x i).top] {c : ℝ} {f : Option J → F}

theorem IsModel.type_eq (h : γ.IsModel w x c f) (s v) : γ.type w x s v = c * pair s v f := (h.tendsto s v).limUnder_eq

theorem IsModel.tendsto_solve (h : γ.IsModel w x c f) (s) {v : Option J → F} {l : ℕ → Option J → R} (e : ∀ j, γ.HasGerm (l · j) (v j)) :
    Tendsto (fun i => rdim R ((x i).solve s (l i)) / w i) γ.filter (𝓝 (c * pair s v f)) := by
  have := γ.tendsto_pair s l f
  simp only [show ∀ j, _ = _ from e, ← γ.emb.coe_toOpHom, pair_emb] at this
  exact (this.const_mul c).congr_dist (Metric.tendsto_nhds.2 fun _ pos =>
    (isNear_iff.1 (h.2 s _ (half_pos pos))).mono fun i h => by simpa [Real.dist_eq, abs_sub_comm] using (h (l i)).trans_lt (half_lt_self pos))

theorem IsModel.proj_mul (h : γ.IsModel w x c f) {j k : J} (l : ∀ i, (x i).part j ≤ (x i).mark k) : proj (f none) (f j) * f k = 0 := by
  classical
  have t (s) := h.tendsto_solve s (v := (·.elim 0 1)) (l := fun _ => (·.elim 0 1)) fun | none => .zero | some _ => .one
  have e {R V : Type} [OpField R] [AddCommGroup V] [Module R V] (x : Marked R R J V) : x.solve {j} (·.elim 0 1) = x.part j ∧ x.solve {j, k} (·.elim 0 1) = x.part j ⊓ x.mark k := by
    constructor <;> ext <;> simp [mem_solve, Option.forall, part, and_assoc]
  have := mul_left_cancel₀ h.1.ne' (tendsto_nhds_unique (t {j}) ((t {j, k}).congr fun i => by rw [(e _).1, (e _).2, inf_of_le_left (l i)]))
  rw [pair, pair, (e _).1, (e _).2, ← sub_eq_zero] at this
  rw [← norm_le_zero_iff, ← Neumann.norm_map evens, ← realDim_span_singleton, ← exc_ker_eq_rdim_map.symm.trans this]
  exact realModuleDim_mono (Submodule.span_singleton_le_iff_mem .. |>.2 ⟨evens (proj (f none) (f j)), (mul_proj evens).1 (by rw [← map_mul, proj_idem]), (map_mul ..).symm⟩)

variable [IsHard (lin F)] [Countable J]

theorem IsRational.tendsto (h : γ.IsRational w x) (s v) : Tendsto (fun i => rdim R ((x i).solve s (γ.stage v i)) / w i) γ.filter (𝓝 (γ.type w x s v)) :=
  let ⟨_, _, h⟩ := h.eventually_isModel.exists; tendsto_nhds_limUnder ⟨_, h.tendsto s v⟩

variable [γ.HasSections] [NeZero b₀] (t : γ.Test b₀ μ) {θ θ' : Finset J → (Option J → F) → ℝ} {r r' : ℝ}
include t

namespace Val

theorem one : γ.RegularFrom b₀ (tuple m (1 : Option J → F)) ∧ μ (tuple m 1) = 0 := by
  have (a : _) : γ.dim (tuple m (1 : Option J → F)) a = 0 := γ.dim_nonneg.antisymm' ((γ.dim_anti (Set.union_subset (Set.empty_subset _)
    (by rintro _ ⟨_, rfl⟩; exact ⟨_, ⟨none, rfl⟩, rfl⟩))).trans (γ.dim_union_ker_one (W := ∅) a).le)
  obtain ⟨_, _, -, -, h⟩ := t
  exact ⟨⟨countable_tuple, fun a _ => γ.defect_nonneg.antisymm' (γ.defect_le.trans (by simp [this]))⟩, by simpa [this] using (h (tuple m 1)).1⟩

theorem zero : γ.Val b₀ μ m 0 0 := ⟨0, le_rfl, 1, by simp, (one t).1, by simp⟩

theorem eventually (h : γ.Val b₀ μ m θ r) : ∀ᶠ c in atTop, (∃ f, ∀ s v, θ s v = c * pair s v f) ∧
    ∀ f, (∀ s v, θ s v = c * pair s v f) → γ.RegularFrom b₀ (tuple m f) ∧ r = c * μ (tuple m f) := by
  obtain ⟨d, p, f, e, reg, rfl⟩ := h
  filter_upwards [eventually_gt_atTop d] with c l
  have pos := p.trans_lt l
  obtain ⟨q, i, n⟩ := exists_idempotent F (div_nonneg p pos.le) ((div_le_one pos).2 l.le)
  have key (s v) : θ s v = c * pair s v (mean q f 1) := by rw [e, pair_mean i, pair_one, n]; field_simp; ring
  obtain ⟨a, b⟩ := t.of_mean i reg (one t).1
  exact ⟨⟨_, key⟩, fun g h => (t.of_type a fun s v => mul_left_cancel₀ pos.ne' ((key s v).symm.trans (h s v))).imp_right fun k => by rw [← k, b, (one t).2, n]; field_simp; ring⟩

theorem unique (h : γ.Val b₀ μ m θ r) (k : γ.Val b₀ μ m θ r') : r = r' :=
  let ⟨_, ⟨⟨f, e⟩, a⟩, _, b⟩ := ((h.eventually t).and (k.eventually t)).exists; (a f e).2.trans (b f e).2.symm

omit t [γ.HasSections] [NeZero b₀] [IsHard (lin F)] [Countable J] in
theorem smul (h : γ.Val b₀ μ m θ r) (pos : 0 ≤ c) : γ.Val b₀ μ m (c • θ) (c * r) :=
  let ⟨d, p, f, a, b, e⟩ := h; ⟨c * d, by positivity, f, by simp [a, mul_assoc], b, by rw [e, mul_assoc]⟩

theorem add (h : γ.Val b₀ μ m θ r) (k : γ.Val b₀ μ m θ' r') : γ.Val b₀ μ m (θ + θ') (r + r') := by
  obtain ⟨c, p, ⟨⟨f, e⟩, a⟩, ⟨g, e'⟩, b⟩ := ((eventually_ge_atTop 0).and ((h.eventually t).and (k.eventually t))).exists
  obtain ⟨q, i, n⟩ := exists_idempotent F (by norm_num) two_inv_lt_one.le
  obtain ⟨x, y⟩ := t.of_mean i (a f e).1 (b g e').1
  exact ⟨2 * c, by positivity, _, fun s v => by simp only [Pi.add_apply, e, e', pair_mean i, n]; ring, x, by rw [y, (a f e).2, (b g e').2, n]; ring⟩

theorem sum {K : Type} [Fintype K] {θ : K → _} {r : K → ℝ} (h : ∀ k, γ.Val b₀ μ m (θ k) (r k)) : γ.Val b₀ μ m (∑ k, θ k) (∑ k, r k) :=
  Finset.sum_hom_rel (zero t) fun k _ _ => (h k).add t

theorem quotient {X : ∀ i, Marked R R (J ⊕ Option J) (V i)} [∀ i, FinDim R (X i).top] {y : ∀ i, Marked R R J (V' i)} [∀ i, FinDim R (y i).top] {φ : ∀ i, V i →ₗ[R] V' i}
    (pos : ∀ i, 0 < w i) (rat : γ.IsRational w X) (lin : ∀ i, ((X i).reindex .inl).Linear (y i) (φ i)) (top : ∀ i, (X i).top.map (φ i) ≤ (y i).top)
    (mark : ∀ i j, ∀ v ∈ (X i).top, v ∈ (X i).mark (.inr j) ↔ φ i v ∈ (y i).cond j) (loc : ∀ i j, (X i).part (some (.inl j)) ≤ (X i).mark (.inr j))
    (ker : ∀ i s v, (x i).solve s v = ((X i).reindex .inl).solve s v ⊓ (φ i).ker) (full : ∀ ε > 0, ∀ᶠ i in γ.filter, exc (y i).top ((X i).top.map (φ i)) ≤ ε * w i)
    (onto : ∀ a : S.ι → ℝ, (∀ k, b₀ ≤ a k) → ∃ c G, γ.Models m a c G ∧ ∀ ε > 0, ∀ᶠ s in atTop, ∀ᶠ i in γ.filter,
      exc ((y i).solve s (γ.stage G i)) ((((X i).reindex .inl).solve s (γ.stage G i)).map (φ i)) ≤ ε * w i)
    (a : γ.Val b₀ μ m (γ.type w (X · |>.reindex .inl)) r) (b : γ.Val b₀ μ m (γ.type w x) r') : γ.Val b₀ μ m (γ.type w y) (r - r') := by
  obtain ⟨c, ⟨G, h⟩, ⟨-, a⟩, -, b⟩ := (rat.eventually_isModel.and ((a.eventually t).and (b.eventually t))).exists
  obtain ⟨g, marks, zero, q, eq⟩ := Omega.exists_quotient (G none) (G <| some <| .inr ·) fun j => h.proj_mul fun i v m =>
    (mark i j v m.1).2 (by rw [show φ i v = 0 from (mark i none v m.1).1 m.2]; exact zero_mem _)
  have kl (s v) : Tendsto (fun i => rdim R ((x i).solve s (γ.stage v i)) / w i) γ.filter (𝓝 (c * pair s v (kernel (G <| ·.map .inl) (G (some (.inr none)))))) := by
    have := h.tendsto_solve (s.disjSum {none}) (v := (·.elim (v none) (Sum.elim (fun j => v (some j)) 1))) (l := fun i => (·.elim (γ.stage v i none) (Sum.elim (fun j => γ.stage v i (some j)) 1)))
      fun | none | some (.inl _) => γ.is_lift _ | some (.inr _) => .one
    rw [pair, solve_left] at this
    rw [pair_kernel]
    refine this.congr fun i => ?_
    rw [solve_left, ker]; exact congrArg (fun A : Submodule R _ => rdim R A / _) (Submodule.ext fun v => and_congr_right fun m => mark i none v m.1)
  have yt (s v) : Tendsto (fun i => rdim R ((y i).solve s (γ.stage v i)) / w i) γ.filter (𝓝 (c * pair s v g)) := by
    have lim {v : Option J → F} {l : ℕ → _ → R} (e : ∀ j, γ.HasGerm (l · j) (v j)) := h.tendsto_solve (.disjSum ∅ (Finset.insertNone s)) (v := (·.elim 0 (·.elim 0 v)))
      (l := fun i => (·.elim 0 (·.elim 0 (l i)))) fun | none | some (.inl _) => .zero | some (.inr j) => e j
    have same {a b v} (m : v ∈ (ofTuple G).top) (e : proj (G none) (G none) * a = proj (G none) (G none) * b) : v * evens a = v * evens b := by
      rw [← (mul_proj evens).2 ⟨m, m⟩, mul_assoc, ← map_mul, e, map_mul, mul_assoc]
    have im : (ofTuple G).top.map (.mulRight F (evens (G (some (.inr none))))) = (ofTuple g).top := le_antisymm
      (Submodule.map_le_iff_le_comap.2 fun v m => by simpa [mul_assoc] using same m (zero.trans (mul_zero _).symm))
      fun v m => ⟨v * evens (q * proj (G none) (G none)), by simp [mul_assoc, ← map_mul, proj_left], .symm (by simpa [eq, mul_sub, sub_eq_zero, mul_assoc] using m)⟩
    have := (lim (l := γ.stage v) fun _ => γ.is_lift _).sub (lim (v := 1) (l := fun _ => 1) fun _ => .one)
    rw [← mul_sub, pair, pair, solve_right (ofTuple G) (y := ofTuple g) (linear_evens (G <| ·.map .inl) g _) im.le
      fun | none, _, _ => .rfl | some j, v, m => by simp [← same m (marks j), mul_assoc], im,
      inf_of_le_right (by exact inf_le_left)] at this
    refine this.congr_dist (Metric.tendsto_nhds.2 fun ε p => (full _ (half_pos p)).mono fun i l => (half_lt_self p).trans_le' ?_)
    rw [← sub_div, solve_right _ (lin i) (top i) (mark i), dist_zero_right, dist_eq_norm', norm_norm, ← sub_div, inf_comm, ← exc,
      Real.norm_of_nonneg (div_nonneg excess_nonneg₅ (pos i).le), div_le_iff₀ (pos i)]
    exact (excess_mono₄ inf_le_left le_rfl).trans l
  obtain ⟨rf, rfl⟩ := a _ (h.reindex .inl).type_eq
  obtain ⟨rk, rfl⟩ := b _ fun s v => (kl s v).limUnder_eq
  have := t.of_exact (g := g) (fun s j _ => norm_proj_le.1 <| norm_le_zero_iff.2 <| by
    cases j with
    | none => exact zero
    | some j =>
      have : proj (G none) (G (some (.inl j))) * proj (G none) (G none) = _ := (mul_proj (.id F)).2 ⟨proj_left, proj_left⟩
      dsimp only [Option.map]; rw [← this, mul_assoc, marks, ← mul_assoc, this, h.proj_mul (loc · j)]) (fun a high => ?_) rk
  · exact ⟨c, h.1.le, g, fun s v => (yt s v).limUnder_eq, this.1.1 rf, by rw [this.2 (this.1.1 rf)]; ring⟩
  obtain ⟨d, H, mod, onto⟩ := onto a high
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt p d
  refine le_of_tendsto_of_tendsto ((mod.tendsto_tuple _).add (mod.tendsto_tuple _)) ((mod.tendsto_tuple _).add_const ε) ((onto _ (mul_pos h.1 p)).mono fun s k => ?_)
  have := le_of_tendsto (b := c * η) (((yt s H).add (kl s H)).sub ((h.reindex .inl).tendsto s H)) <| k.mono fun i k => by
    rw [← add_div, ← sub_div, div_le_iff₀ (pos i), ker]
    linarith [realModuleDim_inf_ker_add_map (φ i) (((X i).reindex .inl).solve s (γ.stage H i)), (rdim_le_add_excess₂ _).trans (add_le_add_right k _)]
  rw [← mul_add, ← mul_sub, mul_le_mul_iff_right₀ h.1] at this
  dsimp only; nlinarith [mod.1]

end Val
end Germs
end GaussianVarieties
