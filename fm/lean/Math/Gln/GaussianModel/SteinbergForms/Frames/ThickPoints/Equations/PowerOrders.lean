import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Equations.BoxEquations
import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Equations.RationalVariation
import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Conjugates
import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Equations.Powers
import Gln.GaussianModel.SteinbergForms.Frames.RationalSystems

noncomputable section

namespace SteinbergForms.Functions

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell Thick Function

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} {s t u : Width} {i : Fin 2} {a b ε : ℝ}

variable (Fn) in
structure _root_.SteinbergForms.Thick.Eqns where
  eqn : ℕ → Eqn Fn
  unit : ℕ → ℝ
  pos (n) : 0 < unit n

variable {q : Eqns Fn}

theorem pos_update (p : 0 < a) (z : 0 < b) (i) : Width.Pos (update (fun _ => b) i a) := fun _ => by rw [update_apply]; split <;> assumption

omit [Complete Fn] in
theorem act_flow_flow (p : s.Pos) (z : t.Pos) (X : Fn.Sub Unit) : 𝓕.act (𝓕.flow t) (𝓕.act (𝓕.flow s) X) = 𝓕.act (𝓕.flow (s * t)) X := by
  rw [← Action.mul_apply, flow, flow, flow, ← 𝓕.Fr_add]; simp only [Pi.mul_apply, Real.log_mul (p _).ne' (z _).ne']; rfl

namespace Realisation

variable (ρ : 𝓕.Realisation) (q)

def orders (i : Fin 2) (a : ℝ) : Set ℝ := {b | ∀ T : Width, T.Pos → T i < b → ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ H in atTop, ∀ᶠ ψ in G.plateau T,
  ρ.v.acts ψ (ρ.emb (𝓕.act (𝓕.flow (update (fun _ => H) i a)) (q.eqn n).Y)) (ρ.emb (𝓕.act (𝓕.flow (update (fun _ => H) i a)) (q.eqn n).A)) ≤ ε * q.unit n}

def order (s : Width) : Width := fun i => sSup (ρ.orders q i (s i))

def HasOrders : Prop := ∃ θ > 0, ∃ C, ∀ i, ∀ a > 0, θ * a ∈ ρ.orders q i a ∧ C * a ∈ upperBounds (ρ.orders q i a)

theorem orders_conj (p : u.Pos) (z : 0 < a) : (ρ.conj (𝓕.flow u)).orders q i a = ρ.orders q i (a * u i) := by
  refine Set.ext fun b => forall₅_congr fun T _ _ ε _ => eventually_congr (.of_forall fun n => ?_)
  conv_rhs => rw [← (OrderIso.mulRight₀ _ (p i.rev)).map_atTop, eventually_map]
  refine eventually_congr ((eventually_gt_atTop 0).mono fun H h => ?_)
  have e : update (fun _ => H) i a * u = update (fun _ => H * u i.rev) i (a * u i) := by clear * -; ext j; fin_cases i <;> fin_cases j <;> rfl
  change (∀ᶠ ψ in _, ρ.v.acts ψ (ρ.emb (𝓕.act _ _)) (ρ.emb (𝓕.act _ _)) ≤ ε * q.unit n) ↔ _
  rw [act_flow_flow (pos_update z h i) p, act_flow_flow (pos_update z h i) p, e]; rfl

theorem order_conj (p : u.Pos) (z : s.Pos) : (ρ.conj (𝓕.flow u)).order q s = ρ.order q (s * u) := funext fun i => congrArg sSup (ρ.orders_conj q p (z i))

theorem exists_failing [IsRich E] (mul : ρ.S.Generating) : ∃ X : FullSys Fn, ∀ {B} Y, sys ⊤ B = (X * Y).1 → ∀ {t T : Width} {j} {k : ℕ}, t.Pos → T.Pos → k ≠ 0 →
    8 * k * t j ≤ T j → ∀ᶠ ψ in G.plateau T, (exc ⊤ B / 2) ^ k / 4 ≤ ρ.v.failure ψ (push ρ.emb (push (𝓕.act (𝓕.flow t)) (sys B B ^ k))) := by
  obtain ⟨K, n, sub, c⟩ := local_compact_nhds (interior_mem_nhds.2 ρ.S.nhd_mem)
  obtain ⟨g, one, small, le⟩ := exists_bump c isOpen_interior sub
  obtain ⟨V, m, sum⟩ := exists_nhds_one_split n
  obtain ⟨α, cell, s, s', low⟩ := (ρ.S.thin_isCell.and <| (Cell.thin_support m).and <| (Cell.tendsto_star_thin.eventually (Cell.thin_support m)).and
    (thin_peak_le (w := fun _ => 8⁻¹) (by simp))).exists
  have i {u x} (p : u ∈ α.supp) (q : x ∈ α.supp) : (u⁻¹ * x, (7 : ℝ) • α.peak) ∈ cube g := mem_cube.2 ⟨(peak_pos.2 cell.2).smul (by simp), fun i => by
    rw [one _ (sum _ (s' (by simpa [supp_star_eq])) _ (s q)), Pi.smul_apply, smul_eq_mul]; linarith [low i]⟩
  obtain ⟨A, h⟩ := ρ.exists_fraction (ε := 50⁻¹) ((peak_pos.2 cell.2).smul ρ.S.bound_pos) cell.2 cell.1 le_rfl (by simp)
  refine ⟨⟨_, A, trivial, by simpa [exc] using (h 1 (by simp)).over.pos, rfl⟩, fun {B} Y eq t T j k p q z l => ?_⟩
  have has := (h t p).mul_right (ρ.over_full (𝓕.conj (𝓕.flow t) Y))
  rw [← show sys ⊤ (ρ.emb (𝓕.act (𝓕.flow t) B)) = sys ⊤ (ρ.emb (𝓕.act (𝓕.flow t) A)) * push ρ.emb (𝓕.conj (𝓕.flow t) Y) by
    simpa using congr(push ρ.emb (push (𝓕.act (𝓕.flow t)) $eq))] at has
  simpa [exc] using has.le_failure_pow p (small.trans interior_subset) le (fun u a x b => by
    rw [supp_scale p] at a b
    rw [peak_scale p, ← mul_smul_comm, mul_mem_scale p]; exact i a b) q z l

theorem exists_hasOrders [IsRich E] (ρ' : 𝓕.Realisation) (mul : ρ.S.Generating) (mul' : ρ'.S.Generating) : ∃ q, ρ.HasOrders q ∧ ρ'.HasOrders q := by
  obtain ⟨X, x⟩ := ρ.exists_failing mul
  obtain ⟨X', x'⟩ := ρ'.exists_failing mul'
  obtain ⟨B, -, pos, eq⟩ := (X * X').2
  choose Y A e using fun n : ℕ => (push (𝓕.act (𝓕.flow fun _ => (n + 1 : ℝ)⁻¹)) (sys B B ^ (2 * (n + 1)))).exists_rep
  have u (n : ℕ) : Width.Pos fun _ => (n + 1 : ℝ)⁻¹ := fun _ => by positivity
  have main (ρ : 𝓕.Realisation) (h : ∀ {t T : Width} {j} {k : ℕ}, t.Pos → T.Pos → k ≠ 0 → 8 * k * t j ≤ T j →
      ∀ᶠ ψ in G.plateau T, (exc ⊤ B / 2) ^ k / 4 ≤ ρ.v.failure ψ (push ρ.emb (push (𝓕.act (𝓕.flow t)) (sys B B ^ k)))) :
      ∃ p : ∀ n, 0 < exc ⊤ (A n), ρ.HasOrders ⟨fun n => ⟨Y n, A n, p n⟩, fun n => (exc ⊤ B / 2) ^ (2 * (n + 1)) / 4, fun _ => by positivity⟩ := by
    have same n {t : Width} (p : t.Pos) {ψ} (c : ρ.S.IsCell ψ) : ρ.v.acts ψ (ρ.emb (𝓕.act (𝓕.flow t) (Y n))) (ρ.emb (𝓕.act (𝓕.flow t) (A n))) =
        ρ.v.failure ψ (push ρ.emb (push (𝓕.act (𝓕.flow ((fun _ => (n + 1 : ℝ)⁻¹) * t))) (sys B B ^ (2 * (n + 1))))) := by
      rw [← ρ.v.failure_sys c (ρ.mem _), ← push_sys, ← push_sys, e]; simp [act_flow_flow (u n) p]
    have far n {t : Width} (p : t.Pos) j : ∀ᶠ ψ in G.plateau fun _ => 16 * t j, ρ.S.IsCell ψ ∧
        (exc ⊤ B / 2) ^ (2 * (n + 1)) / 4 ≤ ρ.v.acts ψ (ρ.emb (𝓕.act (𝓕.flow t) (Y n))) (ρ.emb (𝓕.act (𝓕.flow t) (A n))) := by
      have q : Width.Pos fun _ => 16 * t j := by simpa using p j
      filter_upwards [h (j := j) (k := 2 * (n + 1)) ((u n).mul p) q (by simp) (le_of_eq (by simp; field)), ρ.S.plateau_isCell q] with ψ h c
      exact ⟨c, same n p c ▸ h⟩
    have := G.m_pos
    obtain ⟨θ, z, still⟩ := ρ.still B (exc ⊤ B ^ 2 / 128) (by positivity)
    refine ⟨fun n => ?_, θ / (32 * G.m), by positivity, 16, fun i s s0 => ⟨fun T t l ε e => ?_, fun b m => not_lt.1 fun l => ?_⟩⟩
    · obtain ⟨ψ, c, l⟩ := (far n Width.pos_one 0).exists
      simpa only [excess_top_embedding] using (l.trans (ρ.v.acts_le_excess c (ρ.mem _) (Class.top _) le_top)).trans_lt' (by positivity : 0 < (exc ⊤ B / 2) ^ (2 * (n + 1)) / 4)
    · filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).eventually_le_const (half_pos e)] with n small
      filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun j => (tendsto_id.const_mul_atTop z).eventually_ge_atTop (32 * G.m * T j)] with H H0 large
      have p := pos_update s0 H0 i
      obtain ⟨V, m, still⟩ := still (𝓕.flow ((fun _ => (n + 1 : ℝ)⁻¹) * update (fun _ => H) i s))
      rw [𝓕.scale_flow ((u n).mul p)] at still
      filter_upwards [ρ.v.failure_pow_le (k := n + 1) (ρ.mem _) (((u n).mul p).smul z) m (by positivity)
        (by nlinarith [(excess_le_rk₂ ⊤ B).trans (rk_le_one _)]) still t fun j => le_trans (b := θ * update (fun _ => H) i s j) (by
          rw [update_apply]; split_ifs with e; exacts [by grw [e, l]; exact le_of_eq (by field), large j]) (le_of_eq (by simp; field)),
        ρ.S.plateau_isCell t] with ψ h c
      grw [same n p c, map_pow, map_pow, push_sys, push_sys, h, show 16 * (exc ⊤ B ^ 2 / 128) = (exc ⊤ B / 2) ^ 2 * 2⁻¹ by ring, mul_pow,
        _root_.pow_succ (2⁻¹ : ℝ), small, pow_mul]
      linarith
    · obtain ⟨n, k⟩ := (m (fun _ => 16 * s) (by simpa) l 2⁻¹ (by simp)).exists
      obtain ⟨H, H0, k⟩ := ((eventually_gt_atTop 0).and k).exists
      replace far := far n (pos_update s0 H0 i) i
      rw [update_self] at far
      obtain ⟨ψ, x, -, y⟩ := (k.and far).exists
      linarith [show 0 < (exc ⊤ B / 2) ^ (2 * (n + 1)) by positivity]
  obtain ⟨_, a⟩ := main ρ (x X' eq)
  obtain ⟨_, b⟩ := main ρ' (x' X (mul_comm X X' ▸ eq))
  exact ⟨_, a, b⟩

variable {ρ q} (h : ρ.HasOrders q)
include h

theorem HasOrders.conj (p : u.Pos) : (ρ.conj (𝓕.flow u)).HasOrders q := by
  obtain ⟨θ, z, C, h⟩ := h
  refine ⟨θ * u.least, mul_pos z p.least, |C| * ‖u‖, fun i a a0 => ?_⟩
  have := p i
  obtain ⟨x, y⟩ := h i _ (mul_pos a0 (p i))
  rw [ρ.orders_conj q p a0]
  exact ⟨fun T t l => x T t (l.trans_le (by grw [u.least_le i]; linarith)), fun b m => (y m).trans (by grw [← u.le_norm i, ← le_abs_self C]; linarith)⟩

theorem HasOrders.bounds : ∃ θ > 0, ∃ C, ∀ s : Width, s.Pos → ∀ i, θ * s i ≤ ρ.order q s i ∧ ρ.order q s i ≤ C * s i :=
  have ⟨θ, z, C, h⟩ := h; ⟨θ, z, C, fun _ p i => have ⟨x, y⟩ := h i _ (p i); ⟨le_csSup ⟨_, y⟩ x, csSup_le ⟨_, x⟩ y⟩⟩

theorem HasOrders.pos (p : s.Pos) : (ρ.order q s).Pos := fun i => have ⟨_, z, _, h⟩ := h.bounds; (mul_pos z (p i)).trans_le (h s p i).1

theorem HasOrders.isGreatest (p : s.Pos) (i) : IsGreatest (ρ.orders q i (s i)) (ρ.order q s i) :=
  have ⟨_, _, _, h⟩ := h
  have ⟨x, y⟩ := h i _ (p i)
  ⟨fun T t l => have ⟨_, m, k⟩ := exists_lt_of_lt_csSup ⟨_, x⟩ l; m T t k, fun _ => le_csSup ⟨_, y⟩⟩

end Realisation

theorem Family.jumps (R : 𝓕.Family) (h : ∀ k, (R.ρ k).HasOrders q) (p : s.Pos) (eq : ∀ k, (R.τ k).scale * t = (R.ρ k).order q s) : R.Jumps t := by
  intro k i a l
  rw [eq] at l
  have n : a ∉ (R.ρ k).orders q i (s i) := fun m => l.not_ge (((h k).isGreatest p i).2 m)
  simp only [Realisation.orders, Set.mem_ofPred_eq, not_forall] at n
  obtain ⟨T, pT, lt, ε, e, fails⟩ := n
  refine ⟨T i, ⟨pT i, lt⟩, fun c ⟨c0, c1⟩ δ d => ?_⟩
  have o j := (h j).pos p
  obtain ⟨n, fails, holds⟩ := ((not_eventually.1 fails).and_eventually (eventually_all.2 fun j =>
    ((h j).isGreatest p i).1 _ ((o j).smul c0) (mul_lt_of_lt_one_left (o j i) c1) (δ * ε / 3) (by positivity))).exists
  have := q.pos n; have pos := (q.eqn n).pos
  obtain ⟨θ, z, still⟩ := (R.ρ k).still (q.eqn n).A (ε * q.unit n / 3) (by positivity)
  obtain ⟨H, fails, holds, H0, large⟩ := ((not_eventually.1 fails).and_eventually ((eventually_all.2 holds).and ((eventually_gt_atTop 0).and
    ((tendsto_id.const_mul_atTop z).eventually_ge_atTop (T i.rev))))).exists
  refine ⟨ε * q.unit n / 3 / exc ⊤ (q.eqn n).A, by positivity, (q.eqn n).map (𝓕.act (𝓕.flow (update (fun _ => H) i (s i)))), fun j => ?_,
    fun m => fails (add_thirds (ε * q.unit n) ▸ (R.v k).eventually_acts_le_add_of_factors pT ((R.ρ k).mem _)
      (m.mono fun _ l => (not_le.1 l).le.trans (by simp [pos.ne'])) (eventually_bind.2 ?_) (by positivity))⟩
  · rw [mul_smul_comm, eq, (R.ρ j).plateau_size_le _ ((o j).smul c0)]
    exact (holds j).mono fun _ l => l.trans_eq (by rw [Eqn.map_A, excess_top_embedding]; field)
  obtain ⟨V, m, still⟩ := still (𝓕.flow (update (fun _ => H) i (s i)))
  filter_upwards [Ioc_mem_nhdsGT (mul_pos z (p i))] with b ⟨b0, le⟩
  filter_upwards [plateau_support m, plateau_peak (pos_update (pT i.rev) b0 i.rev)] with ψ x y
  refine still ψ x ?_
  rw [y, 𝓕.scale_flow (pos_update (p i) H0 i)]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  exacts [Fin.forall_fin_two.2 ⟨le, large⟩, Fin.forall_fin_two.2 ⟨large, le⟩]

end SteinbergForms.Functions
