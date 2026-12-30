import Gln.GaussianModel.Varieties.CycleClasses.BasePointFreeCone

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties
open Filter Topology GaussianCohomology ClassSpace GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Class

variable {R : Type} [OpField R] [Algebra Qbar R] {X Y : Variety Qbar} {S T : Blocks} [e : Embedded X S] [e' : Embedded Y T]
  {u : S.ι → ℕ} {E E' : X.Rep R} {g h : X.G} {c C : ℝ}

namespace Embedded.Positive

theorem fine (p : e.Positive E) (a : X.Generated g) : E.Fine g := by
  obtain ⟨v, rfl⟩ | l := generated_cases a
  · exact p v
  · exact Rep.fine_of_null (E.null_iff.2 (Set.eq_empty_of_forall_notMem fun x _ => x.relevant (l.trans (x.isPrime.radical_le_iff.2 bot_le)))) g

theorem regularFrom (p : e.Positive E) (b : X.Generated h) (a : X.Generated g) : E.RegularFrom h g := fun n => p.fine (a.add (b.nsmul n))

theorem isSheaf (p : e.Positive E) : E.IsSheaf := (p.regularFrom (generated_unit X 1) .zero).isSheaf (e.polarises fun _ => one_pos).ample

theorem twist (p : e.Positive E) (a : X.Generated g) : e.Positive (E.twist g) := fun v => Rep.fine_twist.2 (p.fine ((generated_unit X v).add a))

theorem like (p : e.Positive E) (l : E.Like E') : e.Positive E' := fun v => l.fine (p v)

end Embedded.Positive

namespace Class

theorem dimH_le (s : E.IsSheaf) (a : X.Generated (h - g)) : E.dimH 0 g ≤ (S.width + 1) * E.dimH 0 h := by
  obtain ⟨x, d⟩ := exists_system a
  have := s.finite 0 h
  refine (realDim_le_of_injective (.pi fun j => (E.H 0).mulPart (x.form j) g h (eq_sub_iff_add_eq'.1 d)) ?_).trans (by simp [Rep.dimH])
  exact (injective_iff_map_eq_zero _).2 fun m z => Rep.Part.ext <|
    Mod.H_eq_zero_of_smul (s := x.form) x.irr_le (by simp) m.2 fun j => congr(($z j).val)

theorem window_le (p : Seminorm ℝ (ClassSpace X R)) (s : E.IsSheaf) (a : X.Generated h) (b : ∀ j ≤ S.width, p (twist (g + j • h) E.cl) ≤ c) (m : ℤ) :
    p (twist (g + m • h) E.cl) ≤ ((S.width + 1) * 2 ^ (S.width + 1) + 1) ^ (m.natAbs + 1) * c := by
  obtain ⟨x, rfl⟩ := exists_system a
  have : Rep.Cost fun (E : X.Rep R) c => E.IsSheaf ∧ p E.cl ≤ c := Rep.cost_sizeBound_of_triangle_inequalities (fun E n => by simp [cl_of_null n]) fun E F G s a b => by
    rw [s.cl a b]
    exact ⟨by simpa using map_sub_le_add p (E.cl + G.cl) G.cl, map_add_le_add .., by simpa using map_sub_le_add p E.cl (E.cl + G.cl)⟩
  simpa using (this.window (E := E) (g := g) x ((apply_nonneg ..).trans (b 0 (Nat.zero_le _))) (fun j l => ⟨s.twist _, by simpa using b j (by omega)⟩) m).2

theorem exists_dimH_le (m : ℕ) : ∃ C > 0, ∀ u (E : X.Rep R) g, e.Positive E → X.Generated (m • e.unit u - g) → E.dimH 0 g ≤ C * E.dimH 0 ((S.width + 1) • e.unit u) := by
  refine ⟨(S.width + 1) * (((S.width + 1) * 2 ^ (S.width + 1) + 1) ^ (m + 1) * (S.width + 1)), by positivity, fun u E g p a => ?_⟩
  have k (j : ℕ) : |chi (E.twist (j • e.unit u)).cl| = E.dimH 0 (j • e.unit u) := by
    rw [← twist_cl, chi_twist_cl p.isSheaf, (p.fine ((generated_unit X u).nsmul j)).chi, abs_of_nonneg (E.dimH_nonneg ..)]
  have := window_le ((normSeminorm ℝ ℝ).comp chi.toLinearMap) (g := 0) p.isSheaf (generated_unit X u) (fun j l => by
    simpa [k] using dimH_le (h := (S.width + 1) • e.unit u) (g := j • e.unit u) p.isSheaf (by rw [sub_eq_add_neg, ← sub_nsmul _ (by omega)]; exact (generated_unit X u).nsmul _)) m
    (c := (S.width + 1) * E.dimH 0 ((S.width + 1) • e.unit u))
  rw [mul_assoc, mul_assoc]
  exact (dimH_le p.isSheaf a).trans (mul_le_mul_of_nonneg_left (by simpa [k] using this) (by positivity))

theorem eventually_ordinary {V : X.Mod} (c : X.Coherent V) (g : X.G) : ∀ᶠ n : ℕ in atTop, ∀ v i, V.cohomologyDegreePart (i + 1) (g + n • e.unit 1 + e.unit v) = ⊥ := by
  refine ((e.polarises (u := 1) fun _ => one_pos).ample.eventually_H_eq_bot_uniform c g (.image (fun j => e.unit (Pi.single j 1)) .univ)
    (by simp [generated_unit])).mono fun n h v => h _ ?_
  induction v using Pi.single_induction with
  | zero => simp [unit_zero]
  | add v w a b => rw [unit_add]; exact add_mem a b
  | single j m =>
    rw [show Pi.single j m = m • (Pi.single j 1 : S.ι → ℕ) by simp [← Pi.single_smul], unit_nsmul]
    exact nsmul_mem (AddSubmonoid.subset_closure (by simp)) _

theorem eventually_positive (s : E.IsSheaf) : ∀ᶠ n : ℕ in atTop, e.Positive (E.twist (n • e.unit 1)) := by
  obtain ⟨h, g, a, r⟩ := s
  obtain ⟨d, _, -, H⟩ := Rep.exists_resolution a g
  obtain ⟨K, rfl, H⟩ := H R E r
  have sp (j) := (H j).2.1.fine.space 0
  filter_upwards [(eventually_all_finset (.range X.width)).2 fun j _ => eventually_ordinary (V := X.O) .of_finite (-d j)] with n z v
  exact Rep.fine_twist.2 <| Rep.fine_of_resolution (fun j => (H j).1) (fun j => (Rep.isFree_free _ (sp j) _).isSheaf) fun j l =>
    Rep.fine_free _ (sp j) fun i => (congrArg (X.O.cohomologyDegreePart (i + 1)) (by abel)).trans (z j (Finset.mem_range.2 l) v i)

variable [IsHard (lin R)] [AlgClosed R]

theorem mem_of_positive {A : Submodule ℝ (ClassSpace X R)} (h : ∀ E, e.Positive E → E.cl ∈ A) (x : ClassSpace X R) : x ∈ A :=
  mem_of_twist A.closed_of_finiteDimensional (e.polarises (u := 1) fun _ => one_pos).ample 0 (fun _ s => (eventually_positive s).mono fun _ => h _) x

theorem bddAbove_norms (u) : BddAbove {p : Seminorm ℝ (ClassSpace X R) | ∀ E : X.Rep R, e.Positive E → p E.cl ≤ E.dimH 0 ((S.width + 1) • e.unit u)} := by
  refine Seminorm.bddAbove_iff.2 (bddAbove_pi.2 fun x => ?_)
  simp only [bddAbove_def, Set.forall_mem_image]
  induction mem_of_positive (A := .span ℝ (Rep.cl '' {E | e.Positive E})) (fun E p => Submodule.subset_span ⟨E, p, rfl⟩) x using Submodule.span_induction with
  | mem x h => obtain ⟨E, p, rfl⟩ := h; exact ⟨_, fun q h => h E p⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ a b => exact ⟨_, fun p h => (map_add_le_add p x y).trans (add_le_add (a.choose_spec h) (b.choose_spec h))⟩
  | smul c x _ a => exact ⟨_, fun p h => (map_smul_eq_mul p c x).trans_le (mul_le_mul_of_nonneg_left (a.choose_spec h) (norm_nonneg c))⟩

theorem _root_.GaussianVarieties.Embedded.Positive.norm_le (p : e.Positive E) (u) : e.norm R u E.cl ≤ E.dimH 0 ((S.width + 1) • e.unit u) := by
  rw [Embedded.norm, Seminorm.sSup_apply (bddAbove_norms u)]
  exact Real.iSup_le (fun q => q.2 E p) (E.dimH_nonneg ..)

theorem le_norm {B : Type*} [AddCommGroup B] [Module ℝ B] (p : Seminorm ℝ B) (f : ClassSpace X R →ₗ[ℝ] B) (pos : 0 < C)
    (h : ∀ E : X.Rep R, e.Positive E → p (f E.cl) ≤ C * E.dimH 0 ((S.width + 1) • e.unit u)) (x : ClassSpace X R) : p (f x) ≤ C * e.norm R u x := by
  have k (x t) : p.comp (C⁻¹ • f) x ≤ t ↔ p (f x) ≤ C * t := by simp [map_smul_eq_mul, abs_of_pos pos, inv_mul_le_iff₀ pos]
  exact (k ..).1 (le_csSup (bddAbove_norms u) (fun E a => (k ..).2 (h E a)) x)

variable (e) in
theorem _root_.GaussianVarieties.Embedded.norm_eq_zero (h : ∀ i, 0 < u i) {x : ClassSpace X R} (z : e.norm R u x = 0) : x = 0 := by
  obtain ⟨A, A0, a⟩ := exists_norm_cl_le (e.polarises h).ample 0
  obtain ⟨n, B, B0, b⟩ := (Rep.eventually_size_le (e.polarises h).ample 0).exists
  obtain ⟨C, C0, c⟩ := exists_dimH_le (X := X) (R := R) n
  simpa [z] using le_norm (u := u) (normSeminorm ℝ _) .id (C := (A + 1) * ((B + 1) * C)) (by positivity) (fun E p => by
    have r := p.regularFrom (generated_unit X u) .zero
    have := E.dimH_nonneg 0 ((S.width + 1) • e.unit u)
    change ‖E.cl‖ ≤ _
    grw [a R E r, b R E r, c u E _ p (by simpa using Variety.Generated.zero), mul_assoc, mul_assoc]
    gcongr <;> linarith) x

theorem abs_chi_le (u) (x : ClassSpace X R) : |chi x| ≤ (S.width + 1) * e.norm R u x :=
  le_norm (normSeminorm ℝ ℝ) chi.toLinearMap (by positivity) (fun E p => by
    change |chi E.cl| ≤ _
    rw [chi_cl p.isSheaf, (p.fine .zero).chi, abs_of_nonneg (E.dimH_nonneg ..)]
    exact dimH_le p.isSheaf (by simpa using (generated_unit X u).nsmul (S.width + 1))) x

variable (X R) in
theorem exists_norm_twist_le (m : ℕ) (k : ℤ) : ∃ C > 0, ∀ u g, X.Generated g → X.Generated (m • e.unit u - g) →
    ∀ x, e.norm R u (twist (k • g) x) ≤ C * e.norm R u x := by
  obtain ⟨C, C0, c⟩ := exists_dimH_le (X := X) (R := R) (S.width + 1 + S.width * m)
  refine ⟨((S.width + 1) * 2 ^ (S.width + 1) + 1) ^ (k.natAbs + 1) * C, by positivity, fun u g a b => le_norm _ (twist _).toLinearMap (by positivity) fun E p => ?_⟩
  rw [mul_assoc, ← zero_add (k • g)]
  refine window_le _ p.isSheaf a (fun j l => ?_) k
  obtain ⟨i, l⟩ := exists_add_of_le l
  rw [zero_add, twist_cl]
  refine ((p.twist (a.nsmul j)).norm_le u).trans ?_
  rw [Rep.dimH_twist]
  exact c u E _ p (generated_cast ((b.nsmul j).add ((generated_unit X u).nsmul (i * m))) (by rw [l]; module))

variable (R) in
theorem exists_norm_push_le (f : Map Y X) [f.Linear] (m : ℕ) : ∃ C > 0, ∀ u v, Y.Generated (m • e'.unit v - f.deg (e.unit u)) →
    ∀ y, e.norm R u (push f y) ≤ C * e'.norm R v y := by
  obtain ⟨C, C0, c⟩ := exists_dimH_le (X := Y) (R := R) ((S.width + 1) * m)
  refine ⟨C, C0, fun u v a => le_norm _ (push f).toLinearMap C0 fun E p => ?_⟩
  have pol := e.polarises (u := 1) fun _ => one_pos
  have r {g} (a : X.Generated g) := p.regularFrom ((generated_unit X 1).comap f) (a.comap f)
  have r' {g} (a : X.Generated g) := (r a).push f pol (generated_unit X 1)
  rw [ContinuousLinearMap.coe_coe, push_cl f p.isSheaf pol (r .zero)]
  refine (Embedded.Positive.norm_le (fun w => (r' (generated_unit X w)).2.fine) u).trans ?_
  rw [Rep.dimH_of_good (r' ((generated_unit X u).nsmul _)).1.good, realModuleDim_congr (Rep.pushPart ..)]
  exact c v E _ p (generated_cast (a.nsmul (S.width + 1)) (by rw [map_nsmul]; module))

variable (X Y R) in
theorem exists_norm_box_le : ∃ C > 0, ∀ u (x : ClassSpace X R) (y : ClassSpace Y R),
    (Embedded.prod (e := e) (e' := e')).norm R u (x ⊠ y) ≤ C * e.norm R (u ∘ .inl) x * e'.norm R (u ∘ .inr) y := by
  obtain ⟨A, A0, a⟩ := exists_dimH_le (X := X) (R := R) ((S.prod T).width + 1)
  obtain ⟨B, B0, b⟩ := exists_dimH_le (X := Y) (R := R) ((S.prod T).width + 1)
  have weak {X : Variety Qbar} {S} [e : Embedded X S] {u} (p : Seminorm ℝ (ClassSpace X R)) {C : ℝ} (pos : 0 ≤ C)
      (h : ∀ E : X.Rep R, e.Positive E → p E.cl ≤ C * E.dimH 0 ((S.width + 1) • e.unit u)) (x : ClassSpace X R) : p x ≤ C * e.norm R u x :=
    ge_of_tendsto (((continuous_mul_const _).tendsto C).mono_left (nhdsWithin_le_nhds (s := .Ioi C))) <| eventually_nhdsWithin_of_forall fun D l =>
      le_norm p .id (pos.trans_lt l) (fun E a => (h E a).trans (mul_le_mul_of_nonneg_right (le_of_lt l) (E.dimH_nonneg ..))) x
  refine ⟨A * B, by positivity, fun u x y => ?_⟩
  refine weak ((Embedded.norm R _ u).comp (box (.sites Qbar R) x).toLinearMap) (by positivity) (fun F q => ?_) y
  rw [mul_right_comm]
  refine weak ((Embedded.norm R _ u).comp ((box (.sites Qbar R)).flip F.cl).toLinearMap) (mul_nonneg (by positivity) (F.dimH_nonneg ..)) (fun E p => ?_) x
  have k {g h} (a : X.Generated g) (b : Y.Generated h) :=
    have r := p.regularFrom (generated_unit X 1) a
    have r' := q.regularFrom (generated_unit Y 1) b
    And.intro ((Pairing.sites Qbar R).regularFrom_box (e.polarises fun _ => one_pos) (generated_unit X 1) (e'.polarises fun _ => one_pos) (generated_unit Y 1) r r').fine
      ((Pairing.sites Qbar R).dimH_box (e.polarises fun _ => one_pos) (generated_unit X 1) (e'.polarises fun _ => one_pos) (generated_unit Y 1) r r')
  change Embedded.norm R _ u (E.cl ⊠ F.cl) ≤ _
  rw [box_cl _ p.isSheaf q.isSheaf]
  refine (Embedded.Positive.norm_le (fun w => (k (generated_unit X _) (generated_unit Y _)).1) u).trans ?_
  refine (k ((generated_unit X (u ∘ .inl)).nsmul _) ((generated_unit Y (u ∘ .inr)).nsmul _)).2.trans_le ?_
  exact (mul_le_mul (a (u ∘ .inl) E _ p (by simpa using Variety.Generated.zero)) (b (u ∘ .inr) F _ q (by simpa using Variety.Generated.zero)) (F.dimH_nonneg ..)
    (mul_nonneg A0.le (E.dimH_nonneg ..))).trans_eq (by ring)

end Class

end GaussianVarieties
