import Gln.GaussianModel.MaassForms.Descent.Separation.Points

namespace Maass.Descent.Separation
open GaussianFoundations GaussianFoundations.Galois Filter Topology Function MulAction

variable {Ω F : Lin} [Tensor Ω] [Tensor F] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P]
  {C : Curve Ω G P} {v : C.Var} {σ : PartialFieldEmb v.const F} {B : Ω.Sub Unit} {p : Pt v σ} {x y z : P}

theorem exists_gap (n : ¬v.const B) : ∃ c > 0, ∀ X, v.const X → c ≤ dist B X :=
  (Metric.isOpen_iff.1 (v.const.closed Unit).isOpen_compl B n).imp fun _ h => ⟨h.1, fun _ m => not_lt.1 fun l => h.2 (Metric.mem_ball'.2 l) m⟩

variable [Complete Ω] [IsRich Ω]

structure Asymptotic (B : Ω.Sub Unit) (p : Pt v σ) (x : P) : Prop where
  field : v.field B
  rational : v.Rational x
  tendsto : Tendsto (fun g : G => dist ((g • p).val B) (σ (v.val (g • x) B))) (farAt G x) (𝓝 0)

namespace Asymptotic
variable (h : Asymptotic B p x)
include h

theorem const (g : G) : v.const (v.val (g • x) B) := v.const_val (h.rational.smul g) h.field

theorem smul (u : G) : Asymptotic B (u • p) (u • x) := ⟨h.field, h.rational.smul u, by
  have : Tendsto (· * u) (farAt G (u • x)) (farAt G x) := tendsto_comap_iff.2 (tendsto_comap.congr fun g => (mul_smul g u x).symm)
  simpa only [comp_def, mul_smul] using h.tendsto.comp this⟩

theorem exists_near (n : ¬v.const B) {V : Set G} (m : V ∈ 𝓝 1) {s : ℕ → G} (e : ∀ i, s i • x = z) :
    ∃ i j, i ≠ j ∧ ∃ u ∈ V, u • s i • p = s j • p := by
  obtain ⟨c, pos, gap⟩ := exists_gap n
  have pos : 0 < c / 4 := by positivity
  obtain ⟨S, far, l⟩ := h.tendsto.eventually_le_const pos
  obtain ⟨_, ⟨g, rfl⟩, far⟩ := ((Points.unbounded (G := G) z).and_eventually (q := (· ∈ S)) far).exists
  have b : v.const (v.val (g • z) B) := by simpa only [mul_smul, e] using h.const (g * s 0)
  obtain ⟨N, k⟩ := v.card_special h.field (v.const_le b) (V := (g⁻¹ * · * g) ⁻¹' V) (ContinuousAt.preimage_mem_nhds (by fun_prop) (by simpa)) pos
  by_contra! no
  obtain ⟨i, k⟩ := k σ (fun i => (g • s i • p).val) (fun _ => Pt.const _) fun i j ne u m t =>
    no i j (Fin.val_injective.ne ne) _ m (by rw [mul_smul, mul_smul, Pt.moves_iff.1 t, inv_smul_smul])
  have near := @l (g * s i) (by simpa [mul_smul, e] using far)
  have gap := gap _ b
  simp only [Set.mem_ofPred_eq, mul_smul, e] at near
  rw [dist_eq_two_mul_excess, (v.val _).rk_eq h.field] at gap
  rw [(Pt.const _).eq b] at k
  linarith [(excess_le_dist₂ _ _).trans near]

theorem far_le (h' : Asymptotic B p y) (n : ¬v.const B) : farAt G x ≤ farAt G y := by
  obtain ⟨c, pos, gap⟩ := exists_gap n
  have pos : 0 < c / 8 := by positivity
  have V := Pt.eventually_dist (σ := σ) h.field pos
  refine Tendsto.le_comap fun S m => by_contra fun no => ?_
  obtain ⟨t, -, net⟩ := exists_net (s := Sᶜ) (by simpa using m) V
  obtain ⟨z, -, fr⟩ := t.frequently_exists.1 ((not_eventually (f := farAt G x) (p := (· • y ∈ S))).1 no |>.mono fun g => net (g • y))
  obtain ⟨g, a, b⟩ := exists_seq_of_forall_finset_exists _ (fun g g' : G => 3 * c / 4 < dist (v.val (g' • x) B) (v.val (g • x) B)) fun s _ =>
    ((fr.and_eventually (h.tendsto.eventually_le_const pos)).and_eventually (s.eventually_all.2 fun g _ => by
      have := ((v.tendsto_dist_val h.field (v.const_le (h.const g))).comp (tendsto_comap (f := fun g : G => g • x))).eventually_const_lt
        (u := 3 * c / 4) (by linarith [gap _ (h.const g)])
      simpa only [comp_apply, v.val_const _ (h.const g), farAt] using this)).exists
  choose u hu e using fun i => (a i).1
  obtain ⟨i, j, ne, w, hw, k⟩ := h'.exists_near n V (s := fun i => (u i)⁻¹ * g i) (z := z) fun i => by simp [mul_smul, ← e]
  have near (i) : dist ((((u i)⁻¹ * g i) • p).val B) (σ (v.val (g i • x) B)) ≤ c / 8 + c / 8 :=
    (dist_triangle_left _ _ ((g i • p).val B)).trans (add_le_add (by simpa [mul_smul] using hu i (((u i)⁻¹ * g i) • p)) (a i).2)
  have mid := hw (((u i)⁻¹ * g i) • p)
  rw [k] at mid
  have := (dist_triangle4 ..).trans (add_le_add_three ((dist_comm ..).trans_le (near j)) mid (near i))
  rw [σ.dist_eq (h.const _) (h.const _)] at this
  obtain l | l := ne.lt_or_gt
  · linarith [b i j l]
  · rw [dist_comm] at this; linarith [b j i l]

theorem agree (h' : Asymptotic B p y) : Tendsto (fun g => dist (v.val (g • y) B) (v.val (g • x) B)) (farAt G x) (𝓝 0) := by
  by_cases n : v.const B
  · simp [v.val_const _ n, tendsto_const_nhds]
  refine squeeze_zero (fun _ => dist_nonneg) (fun g => ?_) (by simpa using (h'.tendsto.mono_left (h.far_le h' n)).add h.tendsto)
  rw [← σ.dist_eq (h'.const g) (h.const g)]; exact dist_triangle_left ..

theorem exists_fixed (n : ¬v.const B) (s : ∀ g : G, g • p = p → g • x = x) {f : G} (e : f • x = x) (o : ¬IsOfFinOrder f) :
    ∃ f : G, ¬IsOfFinOrder f ∧ f • p = p := by
  have e (i : ℕ) : f ^ i • x = x := (stabilizer G x).pow_mem e i
  obtain ⟨i, j, ne, u, free, k⟩ := h.exists_near n (LocallyFree.free (G := G) (P := P)) e
  obtain rfl : u = 1 := free x (by simpa [mul_smul, inv_smul_eq_iff, e] using s ((f ^ j)⁻¹ * u * f ^ i) (by simp [mul_smul, k]))
  rw [one_smul] at k
  wlog l : i < j generalizing i j
  · exact this j i ne.symm k.symm (by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt l
  exact ⟨f ^ (d + 1), fun t => o (t.of_pow (by simp)), by rwa [add_assoc, pow_add, mul_smul, smul_left_cancel_iff, eq_comm] at k⟩

end Asymptotic

theorem _root_.Maass.Descent.Special.separates {Q ℬ} (s : Special v x Q) (r : v.Rational x) (d : Distinguishes v x Q ℬ)
    (b : ∀ B ∈ ℬ, v.field B) : Separates v x ℬ := by
  intro F _ p σ e t
  have h (B) (m : B ∈ ℬ) : Asymptotic B (.of p e) x := ⟨b B m, r, (t B m).congr fun g => by
    rw [Pt.smul_apply (b B m), Pt.of_apply (v.field_tr g (b B m)), e.eq (v.const_val (r.smul g) (b B m))]⟩
  have stab (g : G) (k : g • Pt.of p e = .of p e) : g • x = x := by_contra fun n => by
    obtain ⟨B, m, no⟩ := d _ n (.inl (mem_orbit x g))
    exact no ((h B m).agree (k ▸ (h B m).smul g))
  obtain ⟨B, m, n⟩ : ∃ B ∈ ℬ, ¬v.const B := by
    obtain ⟨y, o, n⟩ := ((Points.unbounded (G := G) x).and_eventually (q := (· ≠ x)) (mem_far.2 ⟨{1}, {x}, by simp⟩)).exists
    exact (d y n (.inl o)).imp fun B k => ⟨k.1, fun c => k.2 (by simp [v.val_const _ c, tendsto_const_nhds])⟩
  obtain ⟨f₀, k, o⟩ := s.exists_fixed
  obtain ⟨f, o, k⟩ := (h B m).exists_fixed n stab k o
  obtain ⟨y, q, r', i⟩ := s.actual p e o ((Pt.stabilises_iff e).2 k) fun g k => stab g ((Pt.stabilises_iff e).1 k)
  obtain rfl | ne := eq_or_ne y x; · exact i
  obtain ⟨B, m, no⟩ := d y ne (.inr ⟨q, f, o, stab f k, by rwa [(Pt.isAt_iff e r').1 i, Pt.smul_actual, Pt.actual_inj] at k⟩)
  refine (no ((h B m).tendsto.congr fun g => ?_)).elim
  rw [(Pt.isAt_iff e r').1 i, Pt.smul_actual, Pt.actual_apply (b B m), σ.dist_eq (v.const_val (r'.smul g) (b B m)) ((h B m).const g)]

end Maass.Descent.Separation
