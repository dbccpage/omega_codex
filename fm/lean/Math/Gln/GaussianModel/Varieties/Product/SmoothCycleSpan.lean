import Gln.GaussianModel.Varieties.Product.FlatCycle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties.Product
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound GaussianVarieties.Class Function Marked MulOpposite

variable {F R α β ν : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype ν] {S T : Blocks} {γ : Germs F R} [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] [γ.HasSections] {W W' : Problem S F Unit}

variable (γ T) in
structure SmoothOn (B : Problem S F Unit) : Prop where
  countable : B.Countable
  spots : ∀ w ∈ B, w.1 = .zero ∨ ∃ p : S.Spot, w.1 = p.mark
  self : ∃ z, (Projection.id S).Multiplies γ.all (B.map γ.emb) z
  fst : ∃ z, (Projection.fst S T).Multiplies γ.all (B.map γ.emb) z

theorem implies_spots {a n} {δ : ℚ} (l : δ ≤ 1) (n0 : 0 < n) (h : γ.IsOmega W (a, δ) n W') : Implies {w ∈ W' | w.1 = .zero ∨ ∃ p : S.Spot, w.1 = p.mark} W' := by
  obtain ⟨G, e, model, -, -, rfl⟩ := h
  refine ⟨Set.sep_subset .., ?_⟩
  rintro _ ⟨k | ⟨p, k⟩ | k, rfl⟩ h
  on_goal 1 => exact (h ⟨⟨_, rfl⟩, .inl rfl⟩).elim
  on_goal 2 => exact (h ⟨⟨_, rfl⟩, .inl rfl⟩).elim
  obtain ⟨i, neg⟩ : ∃ i, (p.2 i).1 ≤ 0 := by
    contrapose! h
    exact ⟨⟨_, rfl⟩, .inr ⟨(p.1, fun i => ⟨δ - p.2 i, (sub_le_self _ (h i).le).trans l⟩), by simp [Blocks.Spot.mark, Blocks.Spot.dual]⟩⟩
  have top (u) : p.mark.ideal u = ⊤ := top_unique <| le_iSup_of_le i <| by
    simp [Blocks.Spot.mark, Blocks.pointMark, Factor.Mark.ideal, Factor.Mark.product, saturate, Nat.ceil_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg (Rat.cast_nonpos (K := ℝ).2 neg) (u i).cast_nonneg)]
    exact Ideal.map_top _
  let j := Omega.needed.of W (a, δ) (.inl (p, k))
  obtain ⟨y, q⟩ := Neumann.regular (G none)
  let v (k : Option (Omega.needed W (a, δ))) : F := k.elim 0 fun _ => 1
  have T (s) := Germs.IsModel.tendsto_solve model s (v := v) (l := fun _ k => k.elim 0 fun _ => 1) (Option.rec .zero fun _ => .one)
  have A : pair {j} v G = pair ∅ v G := mul_left_cancel₀ (a := (n : ℝ)) (by positivity) <| tendsto_nhds_unique (T {j}) <| (T ∅).congr fun _ =>
    congrArg (fun A : Submodule R _ => rdim R A / _) (Submodule.ext fun _ => by
      simp only [Marked.solve, Submodule.mem_inf, Submodule.mem_iInf, Finset.forall_mem_insertNone, Finset.mem_singleton, forall_eq]
      refine and_congr_right' (and_congr_right' (iff_of_true nofun (show _ ∈ (((p.mark.ideal _).map S.reduce).restrictScalars Qbar).baseChange R from ?_)))
      simp [top, Ideal.map_top])
  have mem {s x} : x ∈ (ofTuple G).solve s v ↔ x * evens (G none) = 0 ∧ ∀ k ∈ s, x * evens (G k) = 0 := mem_solve_kernels.trans (by simp [v])
  have : Module.Finite F ((ofTuple G).solve {j} v) := by
    rw [show (ofTuple G).solve {j} v = (LinearMap.toSpanSingleton F _ (evens (G none), evens (G j))).ker by ext; simp [mem]]; infer_instance
  have := (mem.1 ((eq_of_le_of_realDim_le (A := (ofTuple G).solve {j} v) (B := (ofTuple G).solve ∅ v) (fun _ h => mem.2 ⟨(mem.1 h).1, nofun⟩) A.ge).ge
    (mem (x := evens (1 - G none * y)) |>.2 ⟨by rw [← map_mul, sub_mul, q]; simp, nofun⟩))).2 j (by simp)
  refine ⟨_, copyAlong e (y * G j), ⟨⟨.inl k, rfl⟩, .inl rfl⟩, fun _ => ?_⟩
  rw [← map_mul, ← norm_eq_zero, norm_ringHom, norm_eq_zero, sub_mul, one_mul, sub_eq_zero] at this
  simpa [← map_mul, ← mul_assoc] using congrArg (copyAlong e) this

variable {F' : Type} [OpField F'] [Algebra Qbar F'] {γ' : Germs F' R} (φ : γ.Hom γ')

variable (T) in
def Stays (B : Problem S F Unit) : Prop := SmoothOn T γ B ∧ SmoothOn T γ' (B.map φ.emb)

variable (T) in
theorem eventually_smooth {a₀} (r : γ.RegularFrom a₀ W) : ∀ᶠ a in atTop, ∀ᶠ l in atTop, ∀ᶠ g in atTop, ∀ δ : ℕ → Set.Ioc (0 : ℚ) 1, ∀ n > 0, ∀ W',
    γ.IsSmoothed S.room W (steps a g (δ ·) l) n W' → ∃ B, Stays T φ B ∧ ∀ (X) [Embedded X S], γ.cl X B = γ.cl X W' := by
  filter_upwards [eventually_block S γ.all, eventually_block S γ'.all] with a h h'
  filter_upwards [h, h'] with l h h'
  let Δ (δ : ℕ → Set.Ioc (0 : ℚ) 1) (j) : ℝ := δ j
  have m (i : _ × ℕ) (j) : Δ i.1 j ∈ Set.Ioc 0 1 := ⟨Rat.cast_pos.2 (i.1 j).2.1, show (i.1 j : ℝ) ≤ 1 from mod_cast (i.1 j).2.2⟩
  obtain ⟨⟨K⟩, ⟨K'⟩⟩ := And.intro (h Prod.snd _ m) (h' Prod.snd _ m)
  let ψ : γ.Hom γ'.all := ⟨γ'.emb.comp φ.emb, φ.index, φ.tendsto, φ.n_eq, φ.comm⟩
  filter_upwards [(Projection.id S).eventually_multiplies γ.toAll K r, (Projection.fst S T).eventually_multiplies γ.toAll K r,
    (Projection.id S).eventually_multiplies ψ K' r, (Projection.fst S T).eventually_multiplies ψ K' r] with g A B A' B' δ n n0 W' s
  have i : Implies {w ∈ W' | w.1 = .zero ∨ ∃ p : S.Spot, w.1 = p.mark} W' := by
    cases l <;> obtain ⟨_, _, _, rfl, -, -, -, -, h⟩ := s.built <;> exact implies_spots (δ _).2.2 (Nat.pos_of_mul_pos_left n0) h
  have c := s.regular.1.mono i.1
  refine ⟨_, ⟨⟨c, fun _ => (·.2), (A δ n n0 W' s).imp fun _ h => h.of_implies (i.map γ.emb.toRingHom) rfl, (B δ n n0 W' s).imp fun _ h => h.of_implies (i.map γ.emb.toRingHom) sum_zero⟩,
    c.image _, Set.forall_mem_image.2 fun _ => (·.2), ?_, ?_⟩, fun X _ => (cl_iso X i.iso c s.regular).2⟩ <;> rw [map_map]
  exacts [(A' δ n n0 W' s).imp fun _ h => h.of_implies (i.map ψ.emb.toRingHom) rfl, (B' δ n n0 W' s).imp fun _ h => h.of_implies (i.map ψ.emb.toRingHom) sum_zero]

variable {φ}
variable {X : Variety Qbar} [Embedded X S] {ℓ : Λ X γ →ₗ[ℝ] ℝ} {x : Λ X γ}

theorem ray_vanish (h : ∃ᶠ t : ℤ in cofinite, ℓ (ray X γ t * x) = 0) (t) : ℓ (ray X γ t * x) = 0 := by
  let P : Polynomial ℝ := ∑ k ∈ .range (S.dim + 1), .monomial k ((k.factorial : ℝ)⁻¹ * ℓ ((∑ j, Λ.ω X γ j) ^ k * x))
  have (t : ℤ) : ℓ (ray X γ t * x) = P.eval (t : ℝ) := by
    simp only [P, ray, Λ.line, ← Finset.smul_sum, smul_pow, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, Polynomial.eval_finsetSum, Polynomial.eval_monomial, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [this] at h ⊢
  rw [P.eq_zero_of_infinite_isRoot (frequently_cofinite_iff_infinite.1 (Int.cast_injective.tendsto_cofinite.frequently h)), Polynomial.eval_zero]

theorem ray_vanish' (h : ∀ᶠ t : ℕ in atTop, ℓ (ray X γ t * x) = 0) (t) : ℓ (ray X γ t * x) = 0 :=
  ray_vanish (Nat.cast_injective.tendsto_cofinite.frequently (Nat.cofinite_eq_atTop ▸ h.frequently)) t

theorem tendsto_step {a₀ a} (r : γ.RegularFrom a₀ W) (l : a₀ + S.room ≤ a) (l' : 2 * S.room ≤ a) {s : Set ℝ}
    (h : ∀ δ : Set.Ioc (0 : ℚ) 1, ∀ n > 0, ∀ W', γ.IsSmoothed S.room W [(a, δ)] n W' → n * ℓ (γ.cl X W') ∈ s) : ∃ x ρ : ℕ → ℝ, (∀ k, x k ∈ s ∧ 0 < ρ k) ∧
      Tendsto ρ atTop (𝓝 (S.jetRank 0)) ∧ Tendsto (fun k => (Λ.chi (ray X γ a * γ.cl X W) * ℓ 1 - x k) / ρ k) atTop (𝓝 (ℓ (ray X γ a * γ.cl X W))) := by
  choose! n n0 V sm using fun δ (m : δ ∈ Set.Ioc (0 : ℝ) 1) => r.exists_smoothed (steps := [(a, δ)]) nofun l (by simpa [l'] using m)
  obtain ⟨μ, grid, C, t, high, val⟩ := γ.exists_test (ℓ ∘ₗ .mulLeft ℝ (ray X γ a)) fun _ => (S.room + a : ℕ)
  have shift {V : Problem S F Unit} (r : γ.RegularFrom S.room V) := (val _ _ (cl_shift X r le_rfl a).1.2).limUnder_eq.trans (congrArg ℓ (cl_shift X r le_rfl a).2)
  have lim := r.tendsto_jets l l' t (fun b m k => by simpa [add_comm] using high b m k) sm
  unfold Problem.part at lim
  beta_reduce at lim
  rw [shift (γ.regular_empty _), (γ.cl_empty X).2, (val _ _ (r.mono (by omega)).2).limUnder_eq, dim_eq X (r.mono (b := a) (by omega))] at lim
  let δ (k : ℕ) : Set.Ioc (0 : ℚ) 1 := ⟨(k + 1)⁻¹, by positivity, inv_le_one_of_one_le₀ (by simp)⟩
  have m (k) : (δ k : ℝ) ∈ Set.Ioc 0 1 := ⟨mod_cast (δ k).2.1, mod_cast (δ k).2.2⟩
  have z : Tendsto (fun k => (δ k : ℝ)) atTop (𝓝 0) := by simpa [δ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have c : Continuous S.jetRank := continuous_finsetProd _ fun i _ => by split_ifs <;> fun_prop
  exact ⟨_, fun k => S.jetRank (δ k), fun k => ⟨h _ _ (n0 _ (m k)) _ (sm _ (m k)), Finset.prod_pos fun _ _ => have := (m k).1; by positivity⟩, (c.tendsto 0).comp z,
    (lim.comp (tendsto_nhdsWithin_iff.2 ⟨z, .of_forall (m · |>.1)⟩)).congr fun k => by rw [comp_apply, shift (sm _ (m k)).regular]⟩

theorem remove_steps {P : (Λ X γ →ₗ[ℝ] ℝ) → Λ X γ → Prop} {Ω : ℕ → Module.End ℝ (Λ X γ)} (step : ∀ ℓ {a₀ a} {V : Problem S F Unit}, γ.RegularFrom a₀ V → a₀ + S.room ≤ a → 2 * S.room ≤ a →
      (∀ δ : Set.Ioc (0 : ℚ) 1, ∀ n > 0, ∀ V', γ.IsSmoothed S.room V [(a, δ)] n V' → P ℓ (γ.cl X V')) → P (ℓ ∘ₗ Ω a) (γ.cl X V))
    (h : ∀ B, Stays T φ B → P ℓ (γ.cl X B)) {a₀} (r : γ.RegularFrom a₀ W) : ∀ᶠ a in atTop, ∀ᶠ l in atTop, ∀ᶠ g in atTop, P ((ℓ ∘ₗ Ω (a + a) ^ l) ∘ₗ Ω g) (γ.cl X W) := by
  filter_upwards [eventually_smooth T φ r, eventually_ge_atTop S.room] with a H la
  filter_upwards [H] with l H
  filter_upwards [H, eventually_ge_atTop (a₀ + 2 * S.room)] with g K lg
  replace K (δ n p W' s) : P ℓ (γ.cl X W') := have ⟨B, a, b⟩ := K δ n p W' s; b X ▸ h B a
  clear h H
  induction l generalizing ℓ with
  | zero => exact step ℓ r (by omega) (by omega) fun δ => K fun _ => δ
  | succ l ih =>
    rw [pow_succ']
    refine ih (ℓ := ℓ ∘ₗ Ω (a + a)) fun δ n p V s => step ℓ s.regular (by omega) (by omega) fun d m q V' t => K (update δ (l + 1) d) (n * m) (mul_pos p q) V' ?_
    have this (k) (h : k ≤ l) : steps a g (update δ (l + 1) d ·) k = steps a g (δ ·) k := by induction k <;> simp (disch := omega) [steps, update_of_ne, *]
    rw [steps, update_self, this l le_rfl]; exact s.trans t

theorem exists_regular {W : Problem S F α} (h : γ.IsCycle W) (c : W.Countable) : ∃ a, γ.RegularFrom (a + 1) W := h.exists_nat.imp fun _ h => Germs.RegularFrom.mono ⟨c, h⟩ le_self_add

theorem eq_zero_of_smooth (h : ∀ B, Stays T φ B → ℓ (γ.cl X B) = 0) (one : ℓ 1 = 0) {a₀} (r : γ.RegularFrom a₀ W) : ℓ (γ.cl X W) = 0 := by
  have idem : S.jetRank 0 = 0 ∨ S.jetRank 0 = 1 := Finset.prod_induction _ (fun x => x = 0 ∨ x = 1) (by grind) (.inr rfl) fun i _ => by cases (S.factor i).d <;> simp [em]
  generalize hκ : S.jetRank 0 = κ at idem
  let D : Module.End ℝ (Λ X γ) := (κ • Λ.chi.toLinearMap).smulRight 1 - 1
  have hD (ψ : Λ X γ →ₗ[ℝ] ℝ) (x) : ψ (D x) = κ * Λ.chi x * ψ 1 - ψ x := by simp [D]
  let Ω (a : ℕ) := D ∘ₗ .mulLeft ℝ (ray X γ a)
  have H {a₀ W} (r : γ.RegularFrom a₀ W) := remove_steps (P := fun ℓ x => ℓ x = 0) (Ω := Ω) (fun ψ b a V r l l' h => (hD ..).trans <| by
    obtain ⟨x, ρ, k, s, t⟩ := tendsto_step (ℓ := ψ) (s := {0}) r l l' fun δ n p V s => mul_eq_zero_of_right _ (h δ n p V s)
    simp only [show ∀ n, x n = 0 from (k · |>.1), sub_zero] at t
    have := tendsto_const_nhds_iff.1 ((t.mul (hκ ▸ s)).congr fun n => div_mul_cancel₀ _ (k n).2.ne')
    obtain rfl | rfl := idem
    · simpa [this, eq_comm] using t
    · simpa [sub_eq_zero] using this) h r
  have good : ∀ᶠ a : ℕ in atTop, Λ.chi (ray X γ (-(a + a : ℕ)) * 1) = 0 → Λ.chi (1 : Λ X γ) = 0 := by
    by_contra! n
    have := ray_vanish (ℓ := Λ.chi.toLinearMap) (x := (1 : Λ X γ))
      ((Injective.tendsto_cofinite (f := fun a : ℕ => (-(a + a : ℕ) : ℤ)) fun _ _ => by grind).frequently (Nat.cofinite_eq_atTop ▸ n.mono fun _ => (·.1))) 0
    exact n.exists.choose_spec.2 (by simpa using this)
  obtain ⟨a, ⟨A, B⟩, good⟩ := (((H r).and (H (γ.regular_empty _))).and good).exists
  obtain ⟨l, A, B⟩ := (A.and B).exists
  generalize a + a = a at A B good
  let Z (ψ : Λ X γ →ₗ[ℝ] ℝ) := ∀ t, ∀ x ∈ ({γ.cl X W, 1} : Set _), ψ (D (ray X γ t * x)) = 0
  have z : Z (ℓ ∘ₗ Ω a ^ l) := by
    rintro t _ (rfl | rfl)
    exacts [ray_vanish' (ℓ := (ℓ ∘ₗ Ω a ^ l) ∘ₗ D) A t, (γ.cl_empty X).2 ▸ ray_vanish' (ℓ := (ℓ ∘ₗ Ω a ^ l) ∘ₗ D) B t]
  clear A B
  induction l with
  | zero => simpa [hD, one] using z 0 _ (.inl rfl)
  | succ l ih =>
    rw [pow_succ, Module.End.mul_eq_comp, ← LinearMap.comp_assoc] at z
    generalize ℓ ∘ₗ Ω a ^ l = ψ at z ih
    have key (t x m) : κ * Λ.chi (ray X γ (-a + t) * x) * (ψ ∘ₗ Ω a) 1 = ψ (D (ray X γ t * x)) :=
      (sub_eq_zero.1 ((hD ..).symm.trans (z (-a + t) x m))).trans (congrArg (ψ <| D ·) ((ray_ray ..).trans (by rw [add_neg_cancel_left])))
    have A := key 0 1 (.inr rfl)
    have B := (hD ..).symm.trans (z 0 1 (.inr rfl))
    simp only [hD, ray_zero, one_mul, add_zero] at A B
    exact ih fun t x m => (key t x m).symm.trans (mul_eq_zero_of_right _ (by grind))

theorem eq_zero_of_nonneg (h : ∀ B, Stays T φ B → 0 ≤ ℓ (γ.cl X B)) (lines : ∀ t, ℓ (ray X γ t) = 0) {a₀} (r : γ.RegularFrom a₀ W) : ℓ (γ.cl X W) = 0 := by
  obtain ⟨a, H⟩ := (remove_steps (P := fun ℓ x => (∀ t, ℓ (ray X γ t * 1) = 0) → 0 ≤ ℓ x) (Ω := fun a => -.mulLeft ℝ (ray X γ a)) (fun ψ b a V r l l' h z => by
    replace z (t) : ψ (ray X γ t * 1) = 0 := by simpa [ray_ray, -mul_one] using z (-a + t)
    obtain ⟨x, ρ, k, -, t⟩ := tendsto_step (ℓ := ψ) (s := .Ici 0) r l l' fun δ n p V s => mul_nonneg n.cast_nonneg (h δ n p V s z)
    simp only [show ψ 1 = 0 by simpa using z 0, mul_zero, zero_sub] at t
    simpa using le_of_tendsto' t fun n => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (k n).1) (k n).2.le) (fun B s _ => h B s) r).exists
  obtain ⟨l, A, B⟩ := (H.and ((tendsto_add_atTop_nat 1).eventually H)).exists
  generalize a + a = a at A B
  have pow (l : ℕ) (t x) : ((-LinearMap.mulLeft ℝ (ray X γ a)) ^ l) (ray X γ t * x) = (-1 : ℝ) ^ l • (ray X γ (t + l * a) * x) := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.neg_apply, LinearMap.mulLeft_apply, ray_ray, pow_succ, mul_smul, neg_one_smul]; congr 4; push_cast; ring
  have key (l) (h : ∀ᶠ g : ℕ in atTop, letI ψ := (ℓ ∘ₗ (-.mulLeft ℝ (ray X γ a)) ^ l) ∘ₗ (-.mulLeft ℝ (ray X γ g)); (∀ t, ψ (ray X γ t * 1) = 0) → 0 ≤ ψ (γ.cl X W)) :
      ∀ᶠ g : ℕ in atTop, (-1 : ℝ) ^ l * ℓ (ray X γ g * γ.cl X W) ≤ 0 := by
    rw [← map_add_atTop_eq_nat (l * a)]
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.mulLeft_apply, ray_ray, map_neg, pow, map_smul] at h
    exact h.mono fun g h => by simpa [lines, -Int.cast_add] using h
  simpa using ray_vanish' (ℓ := ℓ) (x := γ.cl X W) (((key _ A).and (key _ B)).mono fun g ⟨a, b⟩ => by simpa using a.antisymm (by rw [pow_succ] at b; linarith)) (0 : ℤ)

end GaussianVarieties.Product
