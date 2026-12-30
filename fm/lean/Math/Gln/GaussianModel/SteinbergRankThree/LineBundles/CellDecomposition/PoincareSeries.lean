import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.FineSets

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam Set Filter MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  {μ ν : Line P Γ H} {C Z : Set H} {θ : P → Cl} {R : ℕ}

theorem Line.Nef.of_le {ι : Type*} [Finite ι] (s : ι → Sect P Γ H) (f : ∀ c γ z, (s c).line.factor γ z = μ.factor γ z)
    (l : ∀ c g z, (s c).line.log g z ≤ μ.log g z) (k : ∀ g z, ∃ c, (g, z) ∈ (s c).supp ∧ μ.log g z ≤ (s c).line.log g z) : μ.Nef := by
  have e c γ z : (μ - (s c).line).factor γ z = 1 := by simp [f]
  exact .of_finite (fun c => (s c).mul (.one (isVertical (e c)) (by simpa using l c))) (by simp [vert_log (e _)]) fun x =>
    (k x.1 x.2).imp fun c h => by simpa [h.1, sub_eq_zero] using h.2.antisymm (l ..)

theorem Line.Nef.sup {δ ε : H → P → ℝ} (a : IsVertical Γ δ) (b : IsVertical Γ ε) :
    (μ + vert Γ δ).Nef → (μ + vert Γ ε).Nef → (μ + vert Γ fun g z => δ g z ⊔ ε g z).Nef := fun ⟨V, v⟩ ⟨W, w⟩ =>
  .of_le (Sum.elim V.sect W.sect) (by simp [BasePointFreeSections.line_sect, v, w]) (by simp [BasePointFreeSections.line_sect, v, w, a, b, a.sup b])
    (by simp [BasePointFreeSections.line_sect, v, w, a, b, a.sup b, BasePointFreeSections.cover, le_total])

structure IsDominantUnit (p : Polarisation P Γ) (R : ℕ) (θ : P → Cl) (d : P → ℝ) : Prop where
  unit : IsUnitFn θ
  lg_eq (z) : lg (θ z) = Real.logb ℓ (p.ω z) + d z
  one_le : ∀ z ∈ region P R, 1 ≤ d z
  bounded (T) : ∃ R', ∀ z, T ≤ d z → z ∈ region P R'
  beats {u} : IsUnitFn u → ∀ᶠ n : ℕ in atTop, ∀ z, d z ≤ -1 → lg (u z) + n * d z ≤ 0

theorem exists_isDominantUnit (p : Polarisation P Γ) (R) : ∃ θ d, IsDominantUnit p R θ d := by
  obtain e | ⟨⟨y⟩⟩ := isEmpty_or_nonempty P
  · exact ⟨_, 0, .one, by simp, by simp, by simp, by simp⟩
  obtain ⟨s, h, k⟩ := p.ample.exists_peaks (exists_region y).choose
  obtain ⟨θ, m, -⟩ := k y (exists_region y).choose_spec
  obtain ⟨C, h⟩ := h θ m
  obtain ⟨T, l⟩ := ((IsTrop.lg h.isUnitFn).sub p.ample.isTrop).exists_le R
  obtain ⟨k, t⟩ := exists_nat_ge (T + 1)
  set d := fun z => lg (θ z) - Real.logb ℓ (p.ω z) + k
  have pos z : 0 < ‖θ z‖₊ / p.ω z := div_pos (nnnorm_pos.2 (h.ne_zero z)) (p.pos z)
  obtain ⟨D, decay⟩ : ∃ D : ℕ, ∀ z, Real.logb ℓ (height z) ≤ D - C * d z := by
    obtain ⟨D, u⟩ := exists_nat_ge (Real.logb ℓ ((ℓ * height y) ^ C : ℝ≥0) - C * (d y - 2 * k))
    refine ⟨D, fun z => ?_⟩
    have a := mul_pos (pow_pos (mul_pos (pos y) (pos z)) C) (height_pos z)
    have := (logb_le_iff a (a.trans_le (h.decay y z))).2 (h.decay y z)
    conv_lhs at this => simp [Real.logb_mul, Real.logb_div, Real.logb_pow, h.ne_zero, (height_pos z).ne']
    simp only [d, lg] at u ⊢; linarith
  have mem {z} {R : ℕ} (h : Real.logb ℓ (height z) ≤ R) : z ∈ region P R := mem_region_iff_height.2 <| by
    simpa [rpow_logb] using ell_rpow_strictMono.monotone h
  refine ⟨_, d, h.isUnitFn.mul (IsUnitFn.ell.inv.pow k), fun z => ?_, fun z m => by linarith [neg_le_of_abs_le (l z m)],
    fun T => ⟨⌈D - C * T⌉₊, fun z l => mem (by grw [decay, ← l]; exact Nat.le_ceil _)⟩, fun a => ?_⟩
  · rw [logNorm_mul₃ (h.ne_zero z) (by simp [NeZero.ne])]; simp [d]; ring
  · obtain ⟨n, l⟩ := a.exists_le
    filter_upwards [eventually_ge_atTop (n * (D + 2 + C))] with N u z v
    have := Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_ell_real (NNReal.one_le_coe.2 (one_le_height z)))
    replace u : (n * (D + 2 + C) : ℝ) ≤ N := mod_cast u
    grw [l _ z (mem (Nat.le_ceil _)), show (⌈Real.logb ℓ (height z)⌉₊ + 1 : ℝ) ≤ (D + 2 + C) * -d z by nlinarith [decay z, D.cast_nonneg (α := ℝ)]]
    nlinarith

variable [IsLamination P Γ H]

theorem finite_moves (c : IsCompact C) {D : Set H} (d : IsCompact D) (R R') :
    {γ : Γ | (∃ g ∈ C, γ • g ∈ D) ∧ ∃ z ∈ region P R, γ • z ∈ region P R'}.Finite :=
  (IsLamination.proper (P := P) (R ⊔ R') (c.union d)).subset fun _ ⟨⟨g, a, b⟩, z, x, y⟩ =>
    ⟨⟨g, .inl a, .inr b⟩, z, region_mono le_sup_left x, region_mono le_sup_right y⟩

theorem isVertical_finsum {φ : H → P → ℝ} (s : ∀ R, IsStep fun g (z : region P R) => φ g z) (t : ∀ g, IsTrop (φ g)) (c : IsCompact C)
    (h : ∀ g z, φ g z ≠ 0 → g ∈ C ∧ z ∈ region P R) : IsVertical Γ fun g z => ∑ᶠ γ : Γ, φ (γ • g) (γ • z) := by
  lamination_instances P Γ H
  have e {D} (d : IsCompact D) R' : ∃ F : Finset Γ, ∀ g ∈ D, ∀ z ∈ region P R', ∑ᶠ γ : Γ, φ (γ • g) (γ • z) = ∑ γ : F, φ (γ.1 • g) (γ.1 • z) := by
    refine ⟨(finite_moves (P := P) d c R' R).toFinset, fun g a z b => ?_⟩
    rw [Finset.sum_coe_sort _ fun γ : Γ => φ (γ • g) (γ • z)]
    exact finsum_eq_sum_of_support_subset _ fun γ n => (Finite.mem_toFinset _).2 ⟨⟨g, a, (h _ _ n).1⟩, z, b, (h _ _ n).2⟩
  refine ⟨fun γ g z => ?_, fun R' => .of_locally (β := region P R' → ℝ) fun D d => ?_, fun g => .of_locally fun R' => ?_⟩
  · simpa [mul_smul] using finsum_comp_equiv (.mulRight γ) (f := fun γ : Γ => φ (γ • g) (γ • z))
  · obtain ⟨F, e⟩ := e d R'
    choose S m using fun γ : Γ => (LeafAction.isFn (P := P) γ).exists_mapsTo R'
    exact ⟨_, (IsStep.pi fun γ : F => (s (S γ)).smul γ.1).map fun f (z : region P R') => ∑ γ, f γ ⟨_, m γ z.2⟩, fun g a g' b k =>
      funext fun z => by rw [e g a z z.2, e g' b z z.2]; exact congrFun k z⟩
  · obtain ⟨F, e⟩ := e (isCompact_singleton (x := g)) R'
    exact ⟨_, .sum (s := .univ) fun (γ : F) _ => (t (γ.1 • g)).comp (LeafAction.isFn γ.1), e g rfl⟩

theorem Line.Nef.exists_sect (n : μ.Nef) (u : IsUnitFn θ) (c : IsCompact C) (s : Z ⊆ C) (m : MeasurableSet Z) (a : Alone P Γ R Z)
    (near : ∀ g ∈ Z, ∀ z, μ.log g z - 1 < lg (θ z) → z ∈ region P R) (far : ∀ T, ∃ R, ∀ g ∈ Z, ∀ z, μ.log g z + T ≤ lg (θ z) → z ∈ region P R) :
    ∃ t : Sect P Γ H, t.line.Nef ∧ t.line.factor = μ.factor ∧ (∀ g ∈ Z, ∀ z, μ.log g z ≤ lg (θ z) → (g, z) ∈ t.supp ∧ t.line.log g z = lg (θ z)) ∧
      ∀ g z, t.line.log g z = μ.log g z ∨ ∃ γ : Γ, γ • g ∈ Z ∧ γ • z ∈ region P R := by
  classical
  lamination_instances P Γ H
  let φ (g z) : ℝ := if g ∈ Z then (lg (θ z) - μ.log g z) ⊔ 0 else 0
  have supp {g z} (h : φ g z ≠ 0) : g ∈ Z ∧ μ.log g z < lg (θ z) := by simpa [φ] using h
  have near' {g z} (h : φ g z ≠ 0) := near g (supp h).1 z (by linarith [(supp h).2])
  have v := isVertical_finsum (Γ := Γ) (φ := φ) (fun R => (isStep_mem m).map₂ (μ.step R) fun p f (z : region P R) => if p then (lg (θ z) - f z) ⊔ 0 else 0)
    (fun g => by simp only [φ]; split; exacts [((IsTrop.lg u).sub (μ.trop g)).sup .zero, .zero]) c fun g z h => ⟨s (supp h).1, near' h⟩
  set b := fun g z => ∑ᶠ γ : Γ, φ (γ • g) (γ • z)
  have pos g z : 0 ≤ b g z := finsum_nonneg fun _ => by positivity
  have eq {g z} (h : g ∈ Z) (l : μ.log g z ≤ lg (θ z)) : μ.log g z + b g z = lg (θ z) := by
    simp only [b]; rw [finsum_eq_single _ 1 fun γ => not_imp_comm.1 fun k => a γ g h (supp k).1 z (near g h z (by linarith)) (near' k)]; simp [φ, h, l]
  have zero g z : b g z = 0 ∨ ∃ γ : Γ, φ (γ • g) (γ • z) ≠ 0 := or_iff_not_imp_right.2 fun h => finsum_eq_zero_of_forall_eq_zero (by simpa using h)
  clear_value b
  have lg_eq (γ : Γ) g z : lg (μ.factor γ z * θ (γ⁻¹ • z)) = μ.log g z + (lg (θ (γ⁻¹ • z)) - μ.log (γ⁻¹ • g) (γ⁻¹ • z)) := by
    rw [logNorm_mul₃ (by simp) (u.3 _), ← μ.keeps γ g z]; ring
  let t : Sect P Γ H :=
    { line := μ + vert Γ b
      α := Γ
      Z γ := γ • Z
      θ γ z := μ.factor γ z * θ (γ⁻¹ • z)
      measurable γ := m.const_smul γ
      unit γ := (μ.unit γ).mul (u.comp (LeafAction.isFn _))
      le {γ g} h z := by
        rw [lg_eq γ g, log_add, log_vert v, ← v.smul γ⁻¹]
        by_contra! l
        linarith [eq (z := γ⁻¹ • z) (mem_smul_set_iff_inv_smul_mem.1 h) (by linarith [pos (γ⁻¹ • g) (γ⁻¹ • z)])]
      permutes γ := ⟨.mulLeft γ, fun _ => by simp [mul_smul, μ.mul, mul_assoc]⟩
      small R T D d := by
        obtain ⟨S, l⟩ := μ.exists_le R d
        obtain ⟨R', h⟩ := far (T - S)
        refine (finite_moves (P := P) (Γ := Γ) d c R R').inv.subset fun γ ⟨⟨g, x, y⟩, z, r, k⟩ => ?_
        rw [mem_smul_set_iff_inv_smul_mem] at x
        exact ⟨⟨g, y, s x⟩, z, r, h _ x _ (by linarith [lg_eq γ g z, le_of_abs_le (l g y z r)])⟩
      apart {γ δ g z} x y h k := by
        rw [mem_smul_set_iff_inv_smul_mem] at x y
        rw [lg_eq _ g, log_add, log_vert v] at h k
        exact (inv_mul_eq_one.1 (a _ _ x (by simpa [mul_smul]) _ (near _ x (γ⁻¹ • z) (by linarith [pos g z]))
          (by simpa [mul_smul] using near _ y (δ⁻¹ • z) (by linarith [pos g z])))).symm }
  have log g z : t.line.log g z = μ.log g z + b g z := by simp [t, v]
  have mem {g z} (h : g ∈ Z) (l : μ.log g z ≤ lg (θ z)) : (g, z) ∈ t.supp := ⟨(1 : Γ), by simpa [t], by simp [t, v, eq h l]⟩
  obtain ⟨W, w⟩ := n
  refine ⟨t, .of_le (Option.elim · t W.sect) (by simp [Option.forall, W.line_sect, w, t]) (by simp [Option.forall, W.line_sect, w, log, pos]) fun g z => ?_,
    by ext; simp [t], fun g h z l => ⟨mem h l, (log g z).trans (eq h l)⟩, fun g z => (zero g z).imp (by simp [log]) (.imp fun _ h => ⟨(supp h).1, near' h⟩)⟩
  obtain e | ⟨γ, h⟩ := zero g z
  · obtain ⟨c, h⟩ := W.cover (g, z); exact ⟨some c, h, by simp [W.line_sect, w, log, e]⟩
  · exact ⟨none, (t.smul_mem_iff (γ := γ)).1 (mem (supp h).1 (supp h).2.le), le_rfl⟩

omit [IsLamination P Γ H] in
theorem IsDominantUnit.beats_nef {p : Polarisation P Γ} {d} (h : IsDominantUnit p R θ d) (n : μ.Nef) (c : IsCompact C) :
    ∃ n : ℕ, ∀ g ∈ C, ∀ z, d z ≤ -1 → n * d z ≤ μ.log g z := by
  obtain e | ⟨⟨y⟩⟩ := isEmpty_or_nonempty P
  · simp
  obtain ⟨W, rfl⟩ := n
  obtain ⟨R, r⟩ := exists_region y
  obtain ⟨T, l⟩ := W.line.exists_le R c
  refine (eventually_all.2 fun k => ((W.sect k).small R (-T) c).eventually_all.2 fun a _ => h.beats ((W.sect k).unit a).inv).exists.imp fun n h g m z o => ?_
  obtain ⟨k, a, x, e⟩ := W.cover (g, y)
  have := (W.sect k).le x z
  rw [W.line_sect] at e this
  linarith [logNorm_inv₂ ((W.sect k).θ a z), h k a ⟨⟨g, x, m⟩, y, r, e ▸ neg_le_of_abs_le (l g m y r)⟩ z o]

theorem IsDominantUnit.exists_sect {p : Polarisation P Γ} {d u R'} (h : IsDominantUnit p R θ d) (r : ∀ z, -1 ≤ d z → z ∈ region P R') (c : IsCompact C) (s : Z ⊆ C)
    (m : MeasurableSet Z) (a : Alone P Γ R' Z) [LeafAction P Γ] (o : (p.line H).Nef) (n : μ.Nef) (i : IsUnitFn u) :
    ∀ᶠ n : ℕ in atTop, ∃ t : Sect P Γ H, t.line.Nef ∧ t.line.factor = (μ + n • p.line H).factor ∧
      (∀ g ∈ Z, ∀ z ∈ region P R, (g, z) ∈ t.supp ∧ t.line.log g z = lg (u z) + n * lg (θ z)) ∧
      ∀ g z, t.line.log g z = (μ + n • p.line H).log g z ∨ ∃ γ : Γ, γ • g ∈ Z ∧ γ • z ∈ region P R' := by
  obtain ⟨x, hx⟩ := (h.beats i).exists
  obtain ⟨y, hy⟩ := h.beats_nef n c
  obtain ⟨S, hS⟩ := (IsTrop.lg i).exists_le R
  obtain ⟨T, hT⟩ := μ.exists_le R c
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (S + T), tendsto_natCast_atTop_atTop.eventually_ge_atTop (x + y + 1 : ℝ)] with N big big'
  have e z : lg (u z * θ z ^ N) = lg (u z) + N * lg (θ z) := by rw [logNorm_mul₃ (i.3 z) ((h.unit.pow N).3 z), logNorm_pow₆]
  have far {g z} (k : g ∈ Z) (l : d z ≤ -1) : lg (u z * θ z ^ N) ≤ (μ + N • p.line H).log g z + d z := by
    simp only [e, h.lg_eq, Line.log_add, Line.log_nsmul, Polarisation.line_log]; nlinarith [hx z l, hy g (s k) z l]
  obtain ⟨t, n, f, k, v⟩ := (n.add (o.nsmul N)).exists_sect (i.mul (h.unit.pow N)) c s m a (fun g k z l => r z (not_lt.1 fun n => by linarith [far k n.le]))
    fun T => (h.bounded (-1 ⊓ T)).imp fun _ b g k z l => b z (inf_le_iff.2 ((le_total _ _).imp_right fun n => by linarith [far k n]))
  refine ⟨t, n, f, fun g m z b => e z ▸ k g m z ?_, v⟩
  simp only [e, h.lg_eq, Line.log_add, Line.log_nsmul, Polarisation.line_log]
  nlinarith [h.one_le z b, neg_le_of_abs_le (hS z b), le_of_abs_le (hT g (s m) z b), N.cast_nonneg (α := ℝ)]

end SteinbergRankThree.Bundles
