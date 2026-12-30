import Gln.GaussianModel.RankTwo.Multipliers.Balls.Centre
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Divisor.HammingSections

namespace RankTwoForms.Origin
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass

variable {K K' L M : Ground} {O : Origin K} {B B' : Ball} {ε : ℝ}

theorem divisor_restrict (z : Centre K' L) (f : K.Hom K') : O.divisor (z.restrict f) B = (O.map f).divisor z B := by simp only [divisor, hamming_restrict]

namespace Proper

private theorem fixed (O : Origin K) (z : Centre K L) (s) : L.S.FixedSub (z.vanishing (O.prod s)) := z.fixed_vanishing (O.fixed_prod s)

private theorem cl_eq (O : Origin K) (z : Centre K L) (s) : z.cl (K.S.cls (O.prod s)) = L.S.cls (z.vanishing (O.prod s)).whole := by
  rw [z.whole_vanishing, Balls.cls_map _ (O.fixed_prod s)]

variable (h : O.Proper B) (z : Centre K L)
include h

private theorem below : B.radius < (z.vanishing (O.prod B.members)).share := by linarith [h.lt z, B.pos]

theorem rest_eq : O.rest z B = Blocks.limit L.S (z.vanishing (O.prod B.members)) B.radius := by
  rw [rest, show O.divisor z B = _ from (Blocks.tendsto_div (fixed O z _) B.pos.le (below h z)).limUnder_eq, cl_eq, sub_sub_cancel]

theorem tendsto_share : Tendsto (fun n => (O.ham z B n).share) atTop (𝓝 1) := Blocks.tendsto_share_term (fixed O z _).1 B.pos.le (below h z)

theorem tendsto_div : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • L.S.div (O.ham z B n)) atTop (𝓝 (O.divisor z B)) :=
  tendsto_nhds_limUnder ⟨_, Blocks.tendsto_div (fixed O z _) B.pos.le (below h z)⟩

theorem tendsto_cls : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • L.S.cls (O.ham z B n).sub) atTop (𝓝 (O.rest z B)) :=
  h.rest_eq z ▸ Blocks.tendsto_cls (fixed O z _) B.pos.le (below h z)

theorem exists_covers (e : 0 < ε) : ∃ (W : _) (r : ℕ), L.S.Fixed W ∧ 0 < r ∧ ‖(r : ℝ)⁻¹ • L.S.cls W - O.rest z B‖ ≤ ε ∧
    ∀ u : ℕ → ℕ, Tendsto u (hyperfilter ℕ) atTop → L.S.V.family.Covers (fun n => (O.ham z B (u n)).sub) fun n => W ^ (u n / r) :=
  let ⟨W, r, w, p, l, c⟩ := Blocks.exists_covers (fixed O z _) B.pos.le (below h z) e
  ⟨W, r, w, p, h.rest_eq z ▸ l, fun _ t δ d => t.eventually (c δ d)⟩

theorem le_div_sup (e : 0 < ε) : ∃ η > 0, ∀ᶠ n : ℕ in atTop, ∀ C N A Z, O.ham z B n = subsystemClassMk C N A → L.S.FixedSub (subsystemClassMk Z N A) → (subsystemClassMk Z N A).share ≤ η →
    L.S.div (O.ham z B n) ≼ L.S.div (subsystemClassMk (C ⊔ Z) N A) + (ε * n) • (1, 0) := Blocks.le_div_sup (fixed O z _) B.pos.le (below h z) e

theorem nef_rest : Nef (O.rest z B) := h.rest_eq z ▸ Blocks.nef_limit (fixed O z _) B.pos.le (below h z)

theorem divisor_nonneg : 0 ≼ O.divisor z B := (Blocks.limit_le (fixed O z _) B.pos.le (below h z)).congr (by rw [← h.rest_eq, rest, cl_eq]; module)

theorem divisor_le : (2 : ℝ) • O.divisor z B ≼ z.cl (K.S.cls (O.prod B.members)) := by
  have p := B.pos; have l := h.lt z
  have := (Blocks.limit_concave (γ := 2 * B.radius) (fixed O z _) p.le (below h z) le_rfl p (by linarith) (by linarith)).left
    ((Blocks.nef_limit (fixed O z _) (by linarith) (by linarith)).smul (by rw [sub_zero]; field_simp; norm_num))
  refine (this.smul zero_le_two).congr ?_
  rw [← h.rest_eq, Blocks.limit_zero (fixed O z _), ← cl_eq, rest, sub_zero]
  match_scalars <;> field_simp <;> ring

theorem divisor_push (f : L.Hom M) : O.divisor (z.push f) B = f.cl (O.divisor z B) :=
  tendsto_nhds_unique (h.tendsto_div _) <| ((f.cl.continuous.tendsto _).comp (h.tendsto_div z)).congr fun n => by
    rw [Function.comp, map_smul, hamming_push, f.change.cl_div (O.fixed_hamming ..)]

theorem weight_eq : O.weight B = ‖(O.divisor z B).2‖ ^ 2 := by
  obtain ⟨M, w, e⟩ := Centre.exists_least K
  have {L} (z : Centre K L) : ‖(O.divisor z B).2‖ = ‖(O.divisor w B).2‖ := by
    obtain ⟨f, -, e⟩ := e _ z
    rw [show O.divisor z B = O.divisor (w.push f) B by simp only [divisor, ham, w.vanishing_push, e _ (O.fixed_prod _).isOver], h.divisor_push]
    simp
  rw [weight, this, this z]

theorem weight_map (f : K.Hom K') : (O.map f).weight B = O.weight B := by rw [h.weight_eq (K'.centre.restrict f), divisor_restrict, weight]

theorem divisor_le_smul (m : B'.members = B.members) (l : B'.radius ≤ B.radius) : O.divisor z B' ≼ (B'.radius / B.radius) • O.divisor z B := by
  have p := B.pos; have h' := h.mono ⟨m.ge, l⟩
  obtain e | l := l.eq_or_lt
  · simp [Ball.ext m e, p.ne']
  refine (Blocks.limit_concave (fixed O z _) B'.pos.le (below h' z) le_rfl B'.pos l (m ▸ below h z)).congr ?_
  rw [← h'.rest_eq, m, ← h.rest_eq, Blocks.limit_zero (fixed O z _), ← cl_eq, rest, rest, sub_zero, m]
  match_scalars <;> field_simp <;> ring

theorem divisor_le_add (m : B'.members = B.members) (l : B'.radius ≤ B.radius) :
    O.divisor z B ≼ O.divisor z B' + (1 - B'.radius / B.radius) • z.cl (K.S.cls (O.prod B.members)) := by
  have p := B.pos; have p' := B'.pos; have i := h.lt z; have h' := h.mono ⟨m.ge, l⟩
  obtain e | l := l.eq_or_lt
  · simp [Ball.ext m e, p.ne']
  have d : 0 < 2 * B.radius - B'.radius := by linarith
  have := (Blocks.limit_concave (γ := 2 * B.radius) (fixed O z _) p.le (below h z) p'.le l (by linarith) (by linarith)).left
    ((Blocks.nef_limit (fixed O z _) (by linarith) (by linarith)).smul (by rw [sub_nonneg, div_le_one d]; linarith))
  rw [← h.rest_eq, ← m, ← h'.rest_eq] at this
  refine (((Blocks.smul_le_smul (δ := B'.radius / B.radius) (h'.nef_rest z).nonneg (by rw [div_le_div_iff₀ p d]; nlinarith)).trans this).add
    ((h'.divisor_nonneg z).smul (sub_nonneg.2 ((div_le_one p).2 l.le)))).congr ?_
  rw [rest, rest, m]; module

end Proper

theorem exists_dot_le (O : Origin K) (s) : ∃ (C : ℕ) (α : K.S.SystemClass₂), ∀ B, O.Proper B → B.members = s →
    dot (K.centre.cl α - O.divisor K.centre B) (K.centre.cl α - O.divisor K.centre B) + B.radius ^ C ≤ dot α α := by
  obtain ⟨C, v, mass⟩ := O.mass
  have big (x : ℝ) := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop x
  obtain ⟨j, j1, card, size⟩ := ((eventually_ge_atTop 1).and ((big s.card).and ((eventually_all_finite s.finite_toSet).2 fun m _ =>
    (big (Lattices.size m.g)).and (eventually_all.2 fun i => (big (m.scale i)⁻¹).and (big (m.scale i)))))).exists
  refine ⟨j * C, K.S.cls (O.prod v) + K.S.cls (O.prod s), ?_⟩
  rintro B h rfl
  have p := B.pos
  have x := Proper.fixed O K.centre B.members
  have two : 2 ≤ B.radius⁻¹ := by field_simp; linarith [h.lt K.centre, x.1.share_le_one]
  have le : 2 ^ j ≤ B.radius⁻¹ ^ j := by gcongr
  have self : B.radius⁻¹ ≤ B.radius⁻¹ ^ j := le_self_pow₀ (by linarith) (by omega)
  obtain ⟨A, a⟩ : ∃ A, sys ⊤ A = O.G.prod B.members := by
    obtain ⟨N, A, e⟩ := (O.G.prod B.members).exists_rep
    exact ⟨A, by rwa [← show N = ⊤ from eq_of_le_of_rk_le le_top (by simpa using congr(($e).size).ge)]⟩
  have base : O.emb.comp O.G.const.incl = K.centre.emb.comp O.base := SitedFieldEmbedding.ext fun _ _ _ => by simp [emb, Ground.centre]
  have mov (Y : O.Ω.Sub Unit) : O.G.moving O.emb Y = Fun.map K.centre.emb (O.emb Y) := by
    obtain ⟨y, -, e⟩ := exists_ultralimit_eq (O.G.toFun Y)
    rw [GenericSurface.moving, base]; simp [emb, ← e]
  have prod (s) : (O.G.moving O.emb).sysMap (O.G.prod s) = (K.centre.vanishing (O.prod s)).whole := by
    obtain ⟨N, A, e⟩ := (O.G.prod s).exists_rep
    simp [prod, ← e, mov]
  have van : K.centre.vanishing (O.prod B.members) = subsystemClassMk (Fun.const _ (O.emb A)) ⊤ (O.G.moving O.emb A) := by
    have := (O.fixed_prod B.members).isOver
    rw [Origin.prod, ← a, SitedFieldEmbedding.sysMap_sys] at this ⊢
    rw [K.centre.vanishing_sys (by simp) (Sys.over_sys.1 this).2.1]; simp [mov, Ground.centre]
  have mass := mass _ (K.upow _).S O.emb (base ▸ O.change.trans K.centre.change) (B.radius⁻¹ ^ j) B.radius _ A (two.trans self) (inv_le_of_inv_le₀ p self)
    (card.trans le) (fun m i => (size m i).imp le.trans' fun h i => ⟨inv_le_of_inv_le₀ (m.pos i) ((h i).1.trans le), (h i).2.trans le⟩) a
    (by simpa [van, show ∀ Y : (Fun (K.upow (hyperfilter ℕ)).k).Sub Unit, exc ⊤ Y = 1 - rk Y by simp [exc]] using (lt_div_iff₀ x.1.whole.pos).1 (Proper.below h K.centre))
  let P := (K.upow _).S.cls (K.centre.vanishing (O.prod v)).whole
  rw [← K.centre.change.dot_cl, map_add, add_sub_assoc, ← rest, Proper.cl_eq, Proper.cl_eq]
  refine (isClosed_le (f := fun ξ => dot (P + ξ) (P + ξ) + B.radius ^ (j * C)) (by fun_prop) continuous_const).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨W, r, w, r0, l, c⟩ := h.exists_covers K.centre (half_pos e)
  refine ⟨_, ?_, by rw [dist_eq_norm']; exact l.trans_lt (half_lt_self e)⟩
  refine Blocks.dot_le_of_hull (Λ := (B.radius⁻¹ ^ j) ^ C) w (by simpa [inv_mul_eq_div, Nat.floor_div_eq_div] using Blocks.tendsto_floor (a := (r : ℝ)⁻¹) (by positivity))
    (Blocks.eventually_fixed x p.le (Proper.below h _)) (c id Nat.hyperfilter_le_atTop) (Proper.fixed O _ v).2 x.2 (by positivity) (by positivity) ?_
  simpa only [van, Blocks.term, sub_hamming, whole_subsystemClassMk, hamming_zero, prod, inv_pow, div_inv_eq_mul, pow_mul] using mass

end RankTwoForms.Origin
