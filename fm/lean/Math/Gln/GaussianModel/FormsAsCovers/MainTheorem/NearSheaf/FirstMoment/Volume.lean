import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Polarisation.Volumes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.ExcessVolume
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Defs

namespace FormsAsCovers.Summit

open Grand.Limit Filter Topology Finset
open FormsAsCovers.Graph (Meets deg IsDivisor)
open Twin (π)

variable {P Q I J β : Type} {d e m : ℕ}

namespace Model

variable [Divisors P] [Divisors Q] [Fintype I] [Fintype J] {X : Model Q d} {X₀ : Model P e} {ρ : Q → P} {υ : I → Q → ℝ}

variable (X X₀ ρ υ) in
structure HasBoxes : Prop where
  pulls : Exact.Pulls ρ
  unit (i : I) : υ i ∈ units Q
  dim : d = e + Fintype.card I
  vol {A : P → ℝ} {t : I → ℝ} : IsConvex A → 0 ≤ t → X.vol (A ∘ ρ + ∑ i, t i • (υ i ⊔ 0)) = X₀.vol A * ∏ i, t i

theorem HasBoxes.convex (h : X.HasBoxes X₀ ρ υ) {A t} (c : IsConvex A) (p : (0 : I → ℝ) ≤ t) (s) : IsConvex (A ∘ ρ + ∑ i ∈ s, t i • (υ i ⊔ 0)) :=
  Divisors.add_mem (h.pulls c) ((Summit.convex Q).Convex.sum_mem fun i _ => Divisors.smul_mem (p i) (Divisors.sup_mem (Divisors.unit_mem (h.unit i)) (Divisors.unit_mem (zero_mem _))))

variable (X) in
theorem HasBoxes.refl : X.HasBoxes X id ![] := ⟨fun _ => id, finZeroElim, rfl, by simp⟩

theorem HasBoxes.line {k} {υ : Fin k → Q → ℝ} (h : X.HasBoxes X₀ ρ υ) : X.line.HasBoxes X₀ (ρ ·.1) (Fin.cons Prod.snd fun i p => υ i p.1) := by
  refine ⟨fun _ c => Line.isConvex_fst (h.pulls c), Fin.cons (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) fun i => Submodule.mem_sup_left ⟨_, h.unit i, rfl⟩,
    by simp [h.dim, add_assoc], fun {A t} c p => ?_⟩
  rw [Fin.prod_univ_succ, mul_left_comm, ← h.vol c (p ·.succ), ← X.vol_line_pt (h.convex c (p ·.succ) _) (p 0)]
  exact congrArg _ (funext fun _ => by simp [Fin.sum_univ_succ, Near.Line.pt]; ring)

theorem HasBoxes.reindex (h : X.HasBoxes X₀ ρ υ) (f : J ≃ I) : X.HasBoxes X₀ ρ (υ <| f ·) := ⟨h.1, (h.2 <| f ·), Fintype.card_congr f ▸ h.dim, fun {A t} c p => by
  simpa only [← f.sum_comp, ← f.prod_comp, f.symm_apply_apply] using h.vol (t := (t <| f.symm ·)) c (p <| f.symm ·)⟩

end Model

namespace Square

variable [Meets e P] {b : P → β} (S : Square b m) {u v x y : P → ℝ} {i k : Fin 2}

theorem pencil_sq (h : u ∈ units P) (i) : S.cl ((u ⊔ 0) ∘ π i) * S.cl ((u ⊔ 0) ∘ π i) = 0 := by
  have w : u ∘ π i ∈ units (Twin b) := Twin.unit h i
  have k {u} (h : u ∈ units (Twin b)) : IsDivisor (u ⊔ 0) := (IsConvex.isDivisor (Divisors.unit_mem h)).max .zero
  have := S.apart (u := ![u ∘ π i ⊔ 0, -u ∘ π i ⊔ 0]) (by simp [k, w]) (by simp) (by simp [le_total])
  simp only [Fin.prod_univ_two, Matrix.cons_val] at this
  rwa [show -u ∘ π i ⊔ 0 = u ∘ π (b := b) i ⊔ 0 - u ∘ π i by ext; dsimp; grind, map_sub, S.cl_unit w, sub_zero] at this

variable (hu : u ∈ units P) (hv : v ∈ units P)
include hu hv

theorem excess (c : IsConvex x) {l : List (Twin b → ℝ)} (all : ∀ T ∈ l, IsDivisor T) (len : l.length + 1 = m) :
    deg (S.cl ((u ⊔ 0) ∘ π i) * S.cl ((v ⊔ 0) ∘ π i) * S.cl (x ∘ π i) ^ (m + 1) * (l.map S.cl).prod) = 0 := by
  obtain rfl := S.dim; subst len
  have k {u} (h : u ∈ units P) : IsConvex (u ⊔ 0) := Divisors.sup_mem (Divisors.unit_mem h) (Divisors.unit_mem (zero_mem _))
  have proj {w} (h : IsConvex w) := (S.projection i (T := Fin.cons (w ∘ π i) l.get) (Fin.cons (IsConvex.isDivisor (Twin.convex h i)) fun j => all _ (l.get_mem j))).imp fun _ p w' (h' : IsConvex w') =>
    p (Fin.cons w' (Fin.cons (v ⊔ 0) fun _ => x)) (Fin.cons (IsConvex.isDivisor h') (Fin.cons (IsConvex.isDivisor (k hv)) fun _ => IsConvex.isDivisor c))
  obtain ⟨⟨a, p⟩, a', q⟩ := And.intro (proj c) (proj (k hu))
  have r := q _ c; replace p := p _ (k hu); replace q := q _ (k hu)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_const, List.get_eq_getElem, Fin.prod_univ_fun_getElem] at p q r
  obtain z | z := mul_eq_zero.1 (q.symm.trans ((congrArg deg (by grind [S.pencil_sq hu i])).trans deg.map_zero))
  · rw [z, zero_mul] at r; exact (congrArg deg (by ring)).trans r
  · rw [z, mul_zero] at p; exact (congrArg deg (by ring)).trans p

variable (same : u ∘ π (b := b) k = u ∘ π i ∧ v ∘ π (b := b) k = v ∘ π i) (cx : IsConvex x) (cy : IsConvex y)
include same cx cy

theorem exists_vol_le : ∃ c ≥ 0, ∀ r ≥ (0 : ℝ), ∀ s ≥ (0 : ℝ), ∃ C₀ C₁ C₂ : ℝ, ∀ α ≥ (0 : ℝ), ∀ γ ≥ (0 : ℝ),
    Tests.volume (S.ext (r • x ∘ π i + s • y ∘ π k + α • (u ⊔ 0) ∘ π i + γ • (v ⊔ 0) ∘ π i)) ≤ c * r ^ m * s ^ m * α * γ + C₀ + C₁ * α + C₂ * γ := by
  have ex {x y : P → ℝ} (cx : IsConvex x) (cy : IsConvex y) (i k) {j n} (l : m < j) (e : j + n = m + m) :
      deg (S.cl ((u ⊔ 0) ∘ π i) * S.cl ((v ⊔ 0) ∘ π i) * (S.cl (x ∘ π i) ^ j * S.cl (y ∘ π k) ^ n)) = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt l
    exact (congrArg deg (by simp; ring)).trans (S.excess (i := i) hu hv cx (l := .replicate j (x ∘ π i) ++ .replicate n (y ∘ π k))
      (by grind [IsConvex.isDivisor (Twin.convex (b := b) cx i), IsConvex.isDivisor (Twin.convex (b := b) cy k)]) (by grind))
  have p := S.pencil_sq hu i; have q := S.pencil_sq hv i; have e₁ := @ex _ _ cx cy i k; have e₂ := @ex _ _ cy cx k i
  rw [show (u ⊔ 0) ∘ π k = (u ⊔ 0) ∘ π i from congrArg (· ⊔ 0) same.1, show (v ⊔ 0) ∘ π k = (v ⊔ 0) ∘ π i from congrArg (· ⊔ 0) same.2] at e₂
  have eq (w) : Tests.volume (S.ext w) = deg (S.cl w ^ (m + m + 2)) / (m + m + 2).factorial := by rw [show m + m + 2 = e + m + 1 by grind [S.dim]]; rfl
  simp only [eq]; simp only [map_add, map_smul]
  generalize S.cl ((u ⊔ 0) ∘ π i) = z, S.cl ((v ⊔ 0) ∘ π i) = z', S.cl (x ∘ π i) = f, S.cl (y ∘ π k) = g at p q e₁ e₂
  have pow (w) (α γ : ℝ) (n : ℕ) : (w + α • z + γ • z') ^ (n + 2) = w ^ (n + 2) + ((n + 2) * α) • (z * w ^ (n + 1)) + ((n + 2) * γ) • (z' * w ^ (n + 1)) +
      ((n + 2) * (n + 1) * α * γ) • (z * z' * w ^ n) := by
    simp only [Algebra.smul_def, map_mul, map_add, map_natCast, map_ofNat, map_one]
    induction n with
    | zero => grind
    | succ n i => rw [pow_succ, i]; push_cast; simp only [pow_succ]
                  generalize algebraMap ℝ (Graph.Cycle S.Q) α = a, algebraMap ℝ (Graph.Cycle S.Q) γ = c, w ^ n = v
                  linear_combination (n + 2) * a ^ 2 * v * (w + (n + 1) * c * z') * p + (n + 2) * c ^ 2 * v * (w + (n + 1) * a * z) * q
  refine ⟨|deg (z * z' * (f ^ m * g ^ m))| * (m + m).choose m * ((m + m + 2) * (m + m + 1)) / (m + m + 2).factorial, by positivity, fun r _ s _ => ?_⟩
  have top : deg (z * z' * (r • f + s • g) ^ (m + m)) = r ^ m * s ^ m * (m + m).choose m * deg (z * z' * (f ^ m * g ^ m)) := by
    simp only [add_pow, mul_sum, map_sum, smul_pow, smul_mul_assoc, ← nsmul_eq_mul', mul_smul_comm, map_nsmul, map_smul]
    rw [sum_eq_single_of_mem m (by grind) fun j l n => ?_]; · simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]; ring
    obtain n | n := n.lt_or_gt
    · rw [mul_comm (f ^ j), e₂ (by omega) (by omega)]; simp
    · rw [e₁ n (Nat.add_sub_cancel' (mem_range_succ_iff.1 l))]; simp
  generalize r • f + s • g = w at top
  refine ⟨deg (w ^ (m + m + 2)) / (m + m + 2).factorial, (m + m + 2) * deg (z * w ^ (m + m + 1)) / (m + m + 2).factorial,
    (m + m + 2) * deg (z' * w ^ (m + m + 1)) / (m + m + 2).factorial, fun α _ γ _ => ?_⟩
  grw [← le_abs_self]; simp only [pow, map_add, map_smul, top, smul_eq_mul]; push_cast; exact le_of_eq (by ring)

theorem eventually_vol_le [Divisors Q] [Fintype I] [DecidableEq I] {d₀} {X : Model Q d} {X₀ : Model (Twin b) d₀} {ρ} {υ : I → Q → ℝ} (h : X.HasBoxes X₀ ρ υ)
    (vol : ∀ u, X₀.vol u = Tests.volume (S.ext u)) (s : Finset I) {ι : Type} {l : Filter ι} {N w : ι → ℝ} {T : ι → I → ℝ} (pT : 0 ≤ T) (fast : Tendsto N l atTop)
    (slow : Tendsto (fun n => w n / N n) l atTop) : ∃ c ≥ (0 : ℝ), ∀ r ≥ (0 : ℝ), ∀ r' ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ σ ≥ (0 : ℝ), ∀ ε > 0, ∀ᶠ n in l,
      X.vol (r • ((x ∘ π i) ∘ ρ + ∑ j ∈ sᶜ, T n j • (υ j ⊔ 0)) + r' • ((y ∘ π k) ∘ ρ + ∑ j ∈ s, T n j • (υ j ⊔ 0)) + (t * N n) • ((v ⊔ 0) ∘ π i) ∘ ρ +
        (σ * w n + t * N n) • ((u ⊔ 0) ∘ π i) ∘ ρ) ≤ (c * r ^ (m + #sᶜ) * r' ^ (m + #s) * t * σ + ε) * (w n * N n * ∏ j, T n j) := by
  refine (S.exists_vol_le hu hv same cx cy).imp fun c => .imp_right fun le r pr r' pr' t pt σ pσ ε pε => ?_
  obtain ⟨C₀, C₁, C₂, le⟩ := le r pr r' pr'
  have lim := (Continuous.tendsto (f := fun p : ℝ × ℝ => (c * r ^ m * r' ^ m * (σ + t * p.2) * t + C₀ * p.1 ^ 2 * p.2 + C₁ * (σ + t * p.2) * p.1 +
    C₂ * t * p.1 * p.2) * (r ^ #sᶜ * r' ^ #s)) (by fun_prop) _).comp (fast.inv_tendsto_atTop.prodMk_nhds slow.inv_tendsto_atTop)
  filter_upwards [lim.eventually_le_const (u := c * r ^ (m + #sᶜ) * r' ^ (m + #s) * t * σ + ε) (by simp [pow_add]; linarith), fast.eventually_gt_atTop 0,
    slow.eventually_gt_atTop 0] with n lt pN pw
  replace pw := (div_pos_iff_of_pos_right pN).1 pw
  have z {u} (h : u ∈ units P) : IsConvex ((u ⊔ 0) ∘ π (b := b) i) := Twin.convex (Divisors.sup_mem (Divisors.unit_mem h) (Divisors.unit_mem (zero_mem _))) i
  have old : IsConvex (r • x ∘ π i + r' • y ∘ π k + (σ * w n + t * N n) • (u ⊔ 0) ∘ π i + (t * N n) • (v ⊔ 0) ∘ π i) := Divisors.add_mem (Divisors.add_mem (Divisors.add_mem
    (Divisors.smul_mem pr (Twin.convex cx i)) (Divisors.smul_mem pr' (Twin.convex cy k))) (Divisors.smul_mem (by positivity) (z hu))) (Divisors.smul_mem (by positivity) (z hv))
  have := prod_nonneg fun j (_ : j ∈ univ) => pT n j
  refine ((congrArg X.vol ?_).trans (h.vol (t := fun j => (if j ∈ s then r' else r) * T n j) old fun j => mul_nonneg (by positivity) (pT n j))).trans_le ?_
  · simp only [mul_smul, ite_smul, sum_ite, filter_univ_mem, ← compl_filter, ← smul_sum, Pi.add_comp, Pi.smul_comp]; module
  grw [vol, le _ (by positivity) _ (by positivity), ← lt]
  all_goals simp only [prod_mul_distrib, prod_ite, filter_univ_mem, ← compl_filter, prod_const]
  any_goals positivity
  exact le_of_eq (by dsimp; field_simp)

end Square

end FormsAsCovers.Summit
