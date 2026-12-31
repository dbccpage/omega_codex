import Gln.GaussianModel.TensorProducts.Windows.Period.FullRank
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.SmallerLattices

noncomputable section
namespace GaussianTensorProducts.Window.Period
open Grand Grand.𝔸 Set Filter Topology MeasureTheory
open Matrix hiding vec diag
open FormsAsCovers.Tube (diag win)

variable {n p j k : ℕ} {c c' c'' : Chain n} {a b d : ℝ} {u : Fin n → ℝ} {x : Fin n → 𝔸}

theorem exists_matrix {Λ : AddSubgroup (Fin n → ℤ)} (h : Λ.index ≠ 0) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, (∀ v, v ∈ Λ ↔ ∃ w, A *ᵥ w = v) ∧ |(A.map (Int.cast : ℤ → ℝ)).det| = Λ.index := by
  obtain ⟨e⟩ := (Int.submodule_toAddSubgroup_index_ne_zero_iff (N := Λ.toIntSubmodule)).1 h
  replace e := e.symm
  refine ⟨LinearMap.toMatrix' (Λ.toIntSubmodule.subtype ∘ₗ e.1), fun v => ?_, ?_⟩
  · simp only [LinearMap.toMatrix'_mulVec]
    exact ⟨fun m => ⟨e.symm ⟨v, m⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩, fun ⟨w, f⟩ => f ▸ (e w).2⟩
  rw [← Int.cast_det, LinearMap.det_toMatrix', ← Int.cast_abs, ← Nat.cast_natAbs]
  exact congrArg _ (Submodule.natAbs_det_equiv _ e)

theorem re_join (G : GL (Fin n) ℝ) (κ) : re ((joinGL G κ).1 *ᵥ x) = G.1 *ᵥ re x := by rw [joinGL_mulVec]; rfl

theorem green_inv (g : GL (Fin n) 𝔸) (K) : (g⁻¹ • c).fwd.green a b ((g.1 *ᵥ ·) ⁻¹' K) = c.fwd.green a b K := by
  rw [← (measurableEmbedding_mulVec g).map_apply, (g⁻¹ • c).carries_smul g, smul_inv_smul]; rfl

theorem sharp_smul (h : Sharp c a) (g : GL (Fin n) 𝔸) : Sharp (g • c) a := fun b => Chain.Radii.ae_move g one_pos (h b)

theorem obeys_inv {τ} (h : Obeys c τ) (g : GL (Fin n) 𝔸) : Obeys (g⁻¹ • c) fun σ => τ (position g + σ) := fun k => by
  simpa [mul_smul, position, Real.log_mul (absDet_pos g).ne' (absDet_pos k).ne', add_comm] using h (g * k)

structure Agree (c c' : Chain n) (k : ℕ) (d : ℝ) : Prop where
  frame : ∃ g : GL (Fin n) 𝔸, absDet g = 1 ∧ g • c = c'
  mem : ∀ {a u}, a ≤ d → Low k u → (u ∈ ball c' a ↔ u ∈ ball c a)
  green : ∀ {a b j}, b ≤ d → j ≤ k → c'.fwd.green a b (cube n j 1) = c.fwd.green a b (cube n j 1)

theorem low_single {i : Fin n} (l : i < k) : Low k (Pi.single i 1) := fun _ _ => Pi.single_eq_of_ne (by omega) _

namespace Agree

protected theorem refl : Agree c c k d := ⟨⟨1, by simp⟩, fun _ _ => .rfl, fun _ _ => rfl⟩

variable (h : Agree c c' k d)
include h

theorem mono (l : a ≤ d) (m : j ≤ k) : Agree c c' j a := ⟨h.1, fun x y => h.mem (x.trans l) (y.mono m), fun x y => h.green (x.trans l) (y.trans m)⟩

protected theorem trans (h' : Agree c' c'' k d) : Agree c c'' k d := let ⟨g, a, b⟩ := h.1; let ⟨g', a', b'⟩ := h'.1
  ⟨⟨g' * g, by simp [mul_smul, a, a', b, b']⟩, fun x y => (h'.mem x y).trans (h.mem x y), fun x y => (h'.green x y).trans (h.green x y)⟩

theorem entire {i} (l : a ≤ d) (m : j ≤ k) : Entire c' j i a ↔ Entire c j i a :=
  forall_congr' fun _ => ⟨fun e x y => e ((h.mem l (y.mono m)).2 x) y, fun e x y => e ((h.mem l (y.mono m)).1 x) y⟩

theorem alive (a : HasIntegralTailCovectors c' k d) (b : HasIntegralTailCovectors c j d) : HasIntegralTailCovectors c' (min j k) d := fun i l =>
  (le_or_gt k i).elim (a i) fun o => (h.entire le_rfl o).2 (b i (by omega))

theorem sharp (s : ∀ r, Sharp c r) (r) : Sharp c' r := let ⟨g, _, e⟩ := h.1; e ▸ sharp_smul (s r) g

theorem obeys {τ} (o : Obeys c τ) : Obeys c' τ := by obtain ⟨g, e, rfl⟩ := h.1; simpa [position, e] using obeys_inv o g⁻¹

theorem next_eq : next c' p = next c p := by obtain ⟨g, -, rfl⟩ := h.1; rfl

theorem simple (s : c.z = 0 ∧ ∀ r, c.Atomic r) : c'.z = 0 ∧ ∀ r, c'.Atomic r := by obtain ⟨g, -, rfl⟩ := h.1; simpa

end Agree

variable [Fact p.Prime]

theorem exists_window {W : Type} [AddCommGroup W] [Finite W] (f : (Fin n → ZMod p) →+ W) (s : Function.Surjective f) (G : GL (Fin n) ℝ) :
    ∃ g : GL (Fin n) 𝔸, absDet g = |G.1.det| / Nat.card W ∧ ∀ x, re (g.1 *ᵥ x) = G.1 *ᵥ re x ∧ (x ∈ integralVectors₃ n ↔ ∃ w, Res (g.1 *ᵥ x) w ∧ f w = 0) := by
  have index : (f.comp (red p)).ker.index = Nat.card W := by
    rw [AddSubgroup.index_ker, (f.comp (red p)).range_eq_top.2 (s.comp red_surjective), AddSubgroup.card_top]
  obtain ⟨A, mem, det⟩ := exists_matrix (index.trans_ne Nat.card_pos.ne')
  choose B e using fun i => (mem (Pi.single i p)).1 (by simp [show red p (Pi.single i p) = 0 by ext; simp [Pi.single_apply]])
  have AB : A * (Matrix.of B)ᵀ = p := by ext i k; exact (congrFun (e k) i).trans (by simp [Pi.single_apply, Matrix.natCast_apply])
  obtain ⟨γ, i⟩ := FormsAsCovers.Tube.exists_isInt AB (NeZero.ne p)
  have key {x w} : Res x w → (x ∈ win γ ↔ f w = 0) := fun ⟨m, e, o⟩ => by
    have : x - diag m ∈ win γ := by simpa [FormsAsCovers.Tube.mem_window_iff_mem_lattice] using i.inv_mem (M := 1) AB (NeZero.ne p) (by rwa [mul_one])
    rw [← sub_add_cancel x (diag m), add_mem_cancel_left this, ← e]
    exact .trans ⟨i.exists_of_mem, fun ⟨w, e⟩ => e ▸ i.diag_mem w⟩ (mem m).symm
  refine ⟨joinGL G (finiteGL γ), ?_, fun x => ⟨re_join .., ?_⟩⟩
  · have : (realGL γ).1 = A.map Int.cast := by ext a b; exact congrArg (fun M => (M a b).1) i
    rw [show joinGL G (finiteGL γ) = joinGL G 1 * (joinGL (realGL γ) 1)⁻¹ * γ from eq_of_realGL_eq_of_finiteGL_eq (by simp) (by simp), map_mul, map_mul, map_inv, i.absDet,
      absDet_joinGL _ (one_mem _), absDet_joinGL _ (one_mem _), this, det, index, mul_one, div_eq_mul_inv]
  have : (joinGL G (finiteGL γ)).1 *ᵥ x ∈ win γ ↔ x ∈ integralVectors₃ n := by
    rw [FormsAsCovers.Boundary.Bars.mem_integers_iff₂, ← FormsAsCovers.Tube.mulVec_mem_adelicLattice_iff (g := γ)]
    simp only [FormsAsCovers.Tube.mem_window_iff_mem_lattice, finite_mulVec]; rfl
  exact this.symm.trans ⟨fun m => (exists_res (i.le m)).imp fun w r => ⟨r, (key r).1 m⟩, fun ⟨w, r, e⟩ => (key r).2 e⟩

theorem exists_covectors (o : Born c n d) (l : d ≤ next c p d) (h : HasIntegralTailCovectors c k (next c p d)) :
    ∃ f : (Fin n → ZMod p) →+ {i : Fin n // k ≤ i} → ZMod p, Function.Surjective f ∧
      ∀ x ∈ c.fwd.stab d, ∀ w, Res x w → (f w = 0 ↔ ∀ i : Fin n, k ≤ i → ∃ m : ℤ, re x i = p * m) := by
  let K := {i : Fin n // k ≤ i}
  have int (i : K) {x} (a) (b : x ∈ integralVectors₃ n) := (o.mono l).entire (i := i) h (absurd · i.2.not_gt) _ (re_mem a b) low_top
  let S : Submodule (ZMod p) ((Fin n → ZMod p) × (K → ZMod p)) := AddSubgroup.toZModSubmodule p
    { carrier := {w | ∃ x ∈ c.fwd.stab d, Res x w.1 ∧ ∃ m : K → ℤ, ∀ i : K, re x i = m i ∧ w.2 i = m i}
      zero_mem' := ⟨0, zero_mem _, .zero, 0, by simp⟩
      add_mem' := fun ⟨x, a, b, m, e⟩ ⟨y, a', b', m', e'⟩ => ⟨x + y, add_mem a a', b.add b', m + m', by simp [e, e']⟩
      neg_mem' := fun ⟨x, a, b, m, e⟩ => ⟨-x, neg_mem a, b.neg, -m, by simp [e]⟩ }
  have dvd (m : ℤ) : (m : ZMod p) = 0 ↔ ∃ z : ℤ, (m : ℝ) = p * z := by rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_cast
  obtain ⟨π, inv⟩ := (S.mkQ ∘ₗ .inr ..).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun y z => funext fun i => by
    obtain ⟨x, st, res, m, e⟩ := (Submodule.Quotient.mk_eq_zero S).1 z
    have := int i (mem_next.2 (by rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (NeZero.ne _)])) (res_zero.1 res)
    simp only [re_smul, (e i).1, Rat.cast_inv, Rat.cast_natCast, inv_mul_eq_iff_eq_mul₀ (NeZero.ne (p : ℝ))] at this
    exact (e i).2.trans ((dvd _).2 this))
  let f := (-(π ∘ₗ S.mkQ ∘ₗ .inl ..)).toAddMonoidHom
  have val {w y} (m : (w, y) ∈ S) : f w = y := by
    have e : π (S.mkQ ((w, 0) + (0, y))) = 0 := by simp [(Submodule.Quotient.mk_eq_zero S).2 m]
    rw [map_add, map_add] at e
    exact (neg_eq_of_add_eq_zero_right e).trans (LinearMap.congr_fun inv y)
  refine ⟨f, fun y => ?_, fun x st w res => ?_⟩
  · obtain ⟨x, m, e⟩ := o.mem (u := fun i => ((if h : k ≤ i then (y ⟨i, h⟩).val else 0 : ℤ) : ℝ)) low_top fun _ => ⟨_, rfl⟩
    exact (exists_res m.2).imp fun w res => val ⟨x, m.1, res, fun i => (y i).val, fun i => by simp [e, i.2]⟩
  choose m e using fun i => int i (c.stab_mono l st) res.int
  rw [val (y := fun i => m i) ⟨x, st, res, m, fun i => ⟨e i, rfl⟩⟩, funext_iff]
  simp only [Pi.zero_apply, dvd, ← e]; exact Subtype.forall

theorem exists_step (s : ∀ r, Sharp c r) (o : Born c n (next c p a)) (o' : Born c k a) (lt : ∀ r, r ≤ next c p r) (l : next c p a ≤ d)
    (h : HasIntegralTailCovectors c k (next c p d)) : ∃ c', Agree c c' k d ∧ Born c' n a ∧ HasIntegralTailCovectors c' k d := by
  have p0 : (p : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨f, onto, ker⟩ := exists_covectors (o.mono l) (lt d) h
  have det : (diagonal fun i : Fin n => if k ≤ i then (p : ℝ) else 1).det = Nat.card ({i : Fin n // k ≤ i} → ZMod p) := by
    simp [Finset.prod_ite, Fintype.card_subtype]
  have ne := det.trans_ne (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  obtain ⟨g, abs, H⟩ := exists_window f onto (.mkOfDetNeZero _ ne)
  have val (x i) : re (g.1 *ᵥ x) i = (if k ≤ i then (p : ℝ) else 1) * re x i := (congrFun (H x).1 i).trans (mulVec_diagonal ..)
  have key {x a} (l : a ≤ d) (m : g.1 *ᵥ x ∈ c.fwd.stab a) : x ∈ integralVectors₃ n ↔ g.1 *ᵥ x ∈ integralVectors₃ n ∧ ∀ i : Fin n, k ≤ i → ∃ m : ℤ, re x i = m := by
    have := ker _ (c.stab_mono l m)
    simp +contextual only [val, ite_true, mul_right_inj' p0] at this
    exact (H x).2.trans ⟨fun ⟨w, r, e⟩ => ⟨r.int, (this w r).1 e⟩, fun h => (exists_res h.1).imp fun w r => ⟨r, (this w r).2 h.2⟩⟩
  have same {x a u} (l : a ≤ d) (m : g.1 *ᵥ x ∈ c.fwd.stab a) (low : Low k u) : x ∈ integralVectors₃ n ∧ re x = u ↔ g.1 *ᵥ x ∈ integralVectors₃ n ∧ re (g.1 *ᵥ x) = u := by
    have : re (g.1 *ᵥ x) = u ↔ re x = u := by simp only [funext_iff, val]; exact forall_congr' fun i => by have := low i; split <;> simp [*]
    rw [this]
    exact and_congr_left fun e => (key l m).trans (and_iff_left fun i o => ⟨0, by simp [e, low i o]⟩)
  have surj : Function.Surjective (g.1 *ᵥ ·) := (mulEquiv g).surjective
  have A : Agree c (g⁻¹ • c) k d := by
    refine ⟨⟨g⁻¹, ?_, rfl⟩, fun l low => ?_, fun {a b j} l m => ?_⟩
    · rw [map_inv, abs, inv_eq_one, div_eq_one_iff_eq (det ▸ ne)]; exact (congrArg _ det).trans (Nat.abs_cast _)
    · rw [mem_ball, mem_ball, iff_comm, surj.exists]
      simp only [and_assoc, FormsAsCovers.Tube.mem_stab_inv]
      exact exists_congr fun x => and_congr_right fun m => (same l m low).symm
    rw [show cube n j 1 = (g.1 *ᵥ ·) ⁻¹' ((g⁻¹.1 *ᵥ ·) ⁻¹' cube n j 1) by simp only [preimage_preimage, Chain.inv_mulVec_mulVec]; rfl, green_inv]
    refine measure_congr ((s b a).mono (surj.forall.2 fun x st => propext ?_))
    change g⁻¹.1 *ᵥ g.1 *ᵥ x ∈ cube n j 1 ↔ g⁻¹.1 *ᵥ g.1 *ᵥ g.1 *ᵥ x ∈ cube n j 1
    simp only [Chain.inv_mulVec_mulVec]
    exact ⟨fun o => let ⟨a, e⟩ := (same l st (o.2.1.mono m)).1 ⟨o.1, rfl⟩; ⟨a, e ▸ o.2⟩, fun o => let ⟨a, e⟩ := (same l st (o.2.1.mono m)).2 ⟨o.1, rfl⟩; ⟨a, e ▸ o.2⟩⟩
  refine ⟨_, A, fun i _ => ?_, ?_⟩
  · obtain m | m := lt_or_ge i.1 k
    · exact (A.mem ((lt a).trans l) (low_single m)).2 (o' i m)
    obtain ⟨x, ⟨st, int⟩, e⟩ := surj.exists.1 (mem_ball.1 (smul_mem_ball (o i i.2)))
    replace e : re x = Pi.single i 1 := funext fun t => by
      have := congrFun e t
      simp only [val, Pi.smul_apply, Pi.single_apply, nsmul_eq_mul] at this ⊢
      clear * - this p0 m; grind
    exact e ▸ re_mem (FormsAsCovers.Tube.mem_stab_inv.2 st) ((key ((lt a).trans l) st).2 ⟨int, fun t _ => ⟨if t = i then 1 else 0, by simp [e, Pi.single_apply]⟩⟩)
  rintro i m _ ⟨x, ⟨st, int⟩, rfl⟩ -
  exact ((key le_rfl (FormsAsCovers.Tube.mem_stab_inv.1 st)).1 int).2 i m

end GaussianTensorProducts.Window.Period
