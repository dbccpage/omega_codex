import Gln.GaussianModel.Foundations.Motives.Readings.Values.DigitLists
import Gln.GaussianModel.Foundations.Motives.Readings.Values.TypicalRegisters
import Gln.GaussianModel.Foundations.Motives.Readings.RegisterFlags
import Gln.GaussianModel.Foundations.Motives.Readings.ExistenceClasses

noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Set Function _root_.GaussianFoundations.Flag Filter Topology
variable {L : Lin} [World L] {ℓ w a b : ℕ} {I Ω α β : Type} [two : Fact (1 < ℓ)] (R : SitedCharts L ℓ I)

def ofCharts : Lists L I (Fin ℓ) := ⟨R.gate, fun T => R.q (ones T), R.gate_smul_q_ones, fun ε p => ⟨0, fun S T l => by
  have := R.d2_flag_of_factors (.digits S) (.digits T) fun _ _ h => restrict_eq_iff_eqOn.2 ((restrict_eq_iff_eqOn.1 h).mono l)
  simp [← this]; positivity⟩⟩

theorem flag_ofCharts {k : _ → α} (h : Reads k a) : (ofCharts R).flag k = R.flag k :=
  let ⟨_, _, _, _, _, e⟩ := h.exists_chart h.finitary.choose_spec; ((ofCharts R).flag_eq e).trans (R.flag_eq e).symm

theorem exists_copies [Infinite I] [Finite Ω] [Finite α] [Finite β] {π : (I → Fin ℓ) → Ω} (s : Samples π) {f : Ω → α} {g : Ω → β} (u : Uniform f) (v : Uniform g)
    (c : Nat.card Ω = ℓ ^ w) (ca : Nat.card α = ℓ ^ a) (cb : Nat.card β = ℓ ^ b) (m : ℕ) : ∃ ρ : _ → Fin m → Ω, Samples ρ ∧
    d2 (R.flag fun x i => f (ρ x i)) (R.flag fun x i => g (ρ x i)) ^ 2 = m * d2 (R.flag fun x => f (π x)) (R.flag fun x => g (π x)) ^ 2 := by
  rw [← Fintype.card_fin ℓ] at c ca cb
  induction m with
  | zero => exact ⟨fun _ => Fin.elim0, s.comp (f := fun _ => Fin.elim0) (have : Nonempty Ω := ⟨π 0⟩; .of_fibre (by simp [eq_iff_true_of_subsingleton])),
      by simpa using R.flag_congr (by simp)⟩
  | succ m ih =>
    obtain ⟨ρ, t, ih⟩ := ih
    obtain ⟨T, d⟩ := t.finitary
    obtain ⟨π', s', d'⟩ := exists_samples c T
    have pow {α : Type} {a} (c : Nat.card α = Fintype.card (Fin ℓ) ^ a) : Nat.card (Fin m → α) = Fintype.card (Fin ℓ) ^ (a * m) := by simp [Nat.card_fun, c, pow_mul]
    have split {α : Type} [Finite α] {a} {f : Ω → α} (u : Uniform f) (c : Nat.card α = Fintype.card (Fin ℓ) ^ a) :
        let y := R.flag fun x i => f (ρ x i); let z := R.flag fun x => f (π' x)
        (R.flag fun x i => f (Fin.cons (α := fun _ => Ω) (π' x) (ρ x) i)) = y + z ∧ y.In (On (R.site '' T) ·) ∧ z.In (On (R.site '' (↑T)ᶜ) ·) ∧ y.mean = 0 := by
      have h := (t.comp u.pi).reads (pow c); have k := (s'.comp u).reads c
      have e := dependsOn_map d fun x i => f (x i); have e' := dependsOn_map d' f
      exact ⟨(R.flag_congr (by simp [funext_iff, Fin.forall_fin_succ, and_comm])).trans (R.flag_indep h k (h.pair k e e')).1,
        R.on_of (R.of_flag h e), R.on_of (R.of_flag k e'), R.mean_flag h⟩
    refine ⟨fun x => Fin.cons (π' x) (ρ x), (Samples.of_reads ((t.reads (pow c)).pair (s'.reads c) d d') (by rw [Nat.card_prod, pow c, c, pow_add])).comp
      (.equiv ((Equiv.prodComm ..).trans (Fin.consEquiv fun _ => Ω))), ?_⟩
    obtain ⟨e, y, z, o⟩ := split u ca; obtain ⟨e', y', z', o'⟩ := split v cb
    obtain ⟨γ, q⟩ := s.exists_gate_comp_eq_of_samples s'
    rw [e, e', (Flag.factors_on (Set.disjoint_image_of_injective R.site.injective disjoint_compl_right)).d2_add_sq y z y' z', ih, o, o']; simp only [← q]
    rw [R.flag_comp_eq_gate_inv_smul ((s.comp u).reads ca), R.flag_comp_eq_gate_inv_smul ((s.comp v).reads cb), d2_aut]; push_cast; ring

theorem condEntropy_eq [Fintype Ω] [Nonempty Ω] {π : (I → Fin ℓ) → Ω} (s : Samples π) {k : _ → α} {k' : _ → β} (h : Reads k' b) {γ : Type} {f : Ω → γ}
    (e : ∀ x y, k x = k y ∧ k' x = k' y ↔ f (π x) = f (π y)) : condEntropy k k' = entropy ℓ f - b := by
  rw [entropy, ← Fintype.expect_const (ι := Ω) (b : ℝ), ← Finset.expect_sub_distrib, ← s.integral, condEntropy]; congr with x
  simp only [e]; rw [h.fibre, s.pr (f · = f (π x)), Real.logb_div (by positivity) (prob_pos₅ (p := (f · = f (π x))) rfl).ne']
  simp [Real.logb_pow, Real.logb_self_eq_one (Nat.one_lt_cast.2 two.out)]; ring

instance hasEntropy : HasEntropy := ⟨fun {L _ ℓ two I _} R _ _ k k' n n' h h' => by
  classical
  obtain ⟨T, d⟩ := h.finitary.pair h'.finitary
  obtain ⟨f, u, e⟩ := exists_register h (dependsOn_map d (·.1))
  obtain ⟨g, v, e'⟩ := exists_register h' (dependsOn_map d (·.2))
  have s := Samples.digits (A := Fin ℓ) T
  have c : Nat.card (T → Fin ℓ) = ℓ ^ T.card := by simp
  rw [R.flag_congr e, R.flag_congr e', condEntropy_eq s h' (f := fun x => (f x, g x)) (by simp [e, e']),
    condEntropy_eq s h (f := fun x => (f x, g x)) (by simp [e, e', and_comm])]
  have ex := (ofCharts R).exists_registers
  rw [Fintype.card_fin] at ex; obtain ⟨V, eq⟩ := ex
  set H := entropy ℓ fun x => (f x, g x)
  have t : Continuous fun ε => √(H + ε - n') + √(H + ε - n) + 2 * (ε * √(H + ε) + ε) := by fun_prop
  refine ge_of_tendsto ((t.tendsto' 0 _ (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (eventually_nhdsWithin_of_forall fun ε (p : 0 < ε) => ?_)
  obtain ⟨δ, q, C, key⟩ := V.usually p
  obtain ⟨m, ⟨b, r, ψ, le : _ ≤ (H + ε) * _, w, rare⟩, big, m0⟩ := ((above two.out c (fun x => (f x, g x)) p q).and <|
    (((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop p).eventually_ge_atTop C).and (eventually_gt_atTop 0)).exists
  have size n : Nat.card (Fin m → Fin n → Fin ℓ) = ℓ ^ (n * m) := by simp [pow_mul]
  have half {n} (φ : _ → Fin n → Fin ℓ) (u : Uniform fun x => φ (f x, g x)) :
      d2 (V.flag fun (x : Fin m → _) i => φ (f (x i), g (x i))) (V.flag r) ≤ (√(H + ε - n) + ε * √(H + ε) + ε) * √m := by
    refine (key (b := b) (size n) (by simp) u.pi w rare fun x y a b e => funext fun i =>
      congrArg φ (congrFun ((not_not.1 a).trans (e ▸ (not_not.1 b).symm)) i)).trans ?_
    grw [le, big, Nat.cast_mul, ← sub_mul]; simp; linarith
  obtain ⟨ρ, t, sq⟩ := exists_copies R (a := n) (b := n') s u v c (by simp) (by simp) m
  rw [← flag_ofCharts R ((t.comp u.pi).reads (n := n * m) (by simp [pow_mul])), ← flag_ofCharts R ((t.comp v.pi).reads (n := n' * m) (by simp [pow_mul])),
    eq (fun x i => f (x i)) (fun x i => g (x i)) t] at sq
  have := (d2_triangle ..).trans (add_le_add (half Prod.fst u) ((d2_comm ..).trans_le (half Prod.snd v)))
  rw [← Real.sqrt_sq (d2_nonneg ..), sq, Real.sqrt_mul m.cast_nonneg, Real.sqrt_sq (d2_nonneg ..)] at this
  exact le_of_mul_le_mul_left (this.trans_eq (by ring)) (by positivity)⟩

end GaussianFoundations.Motives.Readings.Values
