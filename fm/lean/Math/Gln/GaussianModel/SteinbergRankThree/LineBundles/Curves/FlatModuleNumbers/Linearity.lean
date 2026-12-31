import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.FlatModuleNumbers.Main

noncomputable section
namespace SteinbergRankThree.Bundles.Curves
open NefGradedModule Numbers Finset
universe u
variable {M : Weights} {R : Type u} [Ring R] [Length R] {e n : ℕ} {T : NefGradedModule M R} {C C' : Coefficients} {a b : M.nef} {δ : M.Vert}
  {ι : Type} [Fintype ι]

def State.diff (ρ : State M R e) (T : NefGradedModule M R) (a b : M.nef) (μ : Fin n → M.nef) : ℝ :=
  ∑ I : Finset (Fin n), (-1) ^ (n - #I) * ρ.size (T.quot (a + ∑ i ∈ I, μ i) (b + ∑ i ∈ I, μ i))

def State.QuotientLengthDegreeLT (ρ : State M R e) (T : NefGradedModule M R) (n : ℕ) : Prop :=
  ∀ m ≥ n, ∀ (μ : Fin m → M.nef) {a b : M.nef} {δ}, 0 ≤ δ → b - a = M.wt δ → ρ.diff T a b μ = 0

def Factor.Like (F : Factor M C) (F' : Factor M C') (z : C.X → C.T → ℝ) : Prop :=
  ∃ (p : C.X ≃ᵐ C'.X) (q : C.T ≃ C'.T) (r : Fin C.m → Fin C'.m), (∀ x, C'.colour (p x) = r (C.colour x)) ∧
    (∀ U, MeasurableSet U → F'.bump U = F.bump (p ⁻¹' U)) ∧ (∀ t, F'.curve (q t) = F.curve t) ∧ F'.base = F.base ∧ ∀ x t, z x t = C'.coef (p x) (q t)

namespace Numbers
variable {g g' : M.Vert → M.Λ → ℝ} {F : Factor M C}

def mix (c : ι → ℝ) (o : ι → M.Λ) : Module.End ℝ (M.Λ → ℝ) := ∑ i, c i • move (o i)

theorem mix_apply (c : ι → ℝ) (o : ι → M.Λ) (f a) : mix c o f a = ∑ i, c i * f (a + o i) := by simp [mix]

abbrev dif (μ : Fin n → M.Λ) := mix (fun I : Finset (Fin n) => (-1) ^ (n - #I)) fun I => ∑ i ∈ I, μ i

theorem Cocycle.sum {g : ι → M.Vert → M.Λ → ℝ} (h : ∀ i, Cocycle (g i)) (c : ι → ℝ) : Cocycle fun δ => ∑ i, c i • g i δ :=
  ⟨fun p => sum_mem fun i _ => ((h i).smul _).poly p, fun p q => by simp [(h _).add p q, sum_add_distrib],
    fun _ _ e => by simp [(h _).adds e, sum_add_distrib]⟩

theorem Cocycle.zero : Cocycle (M := M) 0 := ⟨by simp, by simp, by simp [Adds]⟩

theorem Cocycle.move (h : Cocycle g) (o) : Cocycle fun δ => move o (g δ) := by
  convert h.pull (.id M) o; ext; exact congrArg _ (add_comm ..)

theorem Cocycle.mix (h : Cocycle g) (c : ι → ℝ) (o) : Cocycle fun δ => mix c o (g δ) := by
  simpa [Numbers.mix] using Cocycle.sum (fun i => h.move (o i)) c

theorem abs_sum_sub_le (c : ι → ℝ) {x y w : ι → ℝ} {η} (h : ∀ i, |x i - y i| ≤ η * w i) : |∑ i, c i * x i - ∑ i, c i * y i| ≤ η * ∑ i, |c i| * w i := by
  grw [← sum_sub_distrib, abs_sum_le_sum_abs, mul_sum]
  exact sum_le_sum fun i _ => by grw [← mul_sub, abs_mul, h, mul_left_comm]

theorem Step.sum {g g' : ι → M.Vert → M.Λ → ℝ} (h : ∀ i, Step F (g i) (g' i)) (c : ι → ℝ) {o : ι → M.Λ} (m : ∀ i, o i ∈ M.nef) :
    ∃ W : M.Vert → M.Λ → ℝ, Adds W ∧ ∀ {η a ε v}, 0 ≤ η → Fits a ε → F.Near η ε v →
      |(∑ i, c i • move (o i) (g' i ε)) a - op F v (∑ i, c i • move (o i) (g i ε)) a| ≤ η * W ε a := by
  refine ⟨fun ε a => ∑ i, |c i| * op F 1 (g i ε) (a + o i), fun _ _ e => by ext; simp [(h _).old.adds e, mul_add, sum_add_distrib], fun p f n => ?_⟩
  have this (v f o a) : op F v (move o f) a = op F v f (a + o) := by simp [op_apply, add_right_comm a o]
  simpa [this] using abs_sum_sub_le c fun i => (h i).near p (f.add (m i)) n

theorem Step.dif (h : Step F g g') (μ : Fin n → M.nef) : ∃ W : M.Vert → M.Λ → ℝ, Adds W ∧ ∀ {η a ε v}, 0 ≤ η → Fits a ε → F.Near η ε v →
    |dif (μ ·) (g' ε) a - op F v (dif (μ ·) (g ε)) a| ≤ η * W ε a := by
  simpa only [mix, LinearMap.sum_apply, LinearMap.smul_apply] using
    Step.sum (fun _ => h) (fun I : Finset (Fin n) => (-1) ^ (n - #I)) fun I => sum_mem fun i (_ : i ∈ I) => (μ i).2

theorem op_dif (F : Factor M C) (μ : Fin n → M.Λ) (v f a) :
    op F v (dif μ f) a = ∑ t, v t * (dif (Fin.append (2 • F.curve t) μ) f (a + pt F (t, ∅)) / 8) := by
  simp only [op_apply, mix_apply, ← (sumEquiv.toEquiv.symm.trans (finSumFinEquiv (m := 3) (n := n)).finsetCongr).sum_comp, Fintype.sum_prod_type,
    mul_sum, sum_div]
  refine sum_congr rfl fun t _ => sum_congr rfl fun I _ => sum_congr rfl fun J _ => ?_
  rw [show (sumEquiv.toEquiv.symm.trans finSumFinEquiv.finsetCongr) (I, J) = (I.disjSum J).map finSumFinEquiv.toEmbedding from rfl, card_map,
    card_disjSum, ← tsub_add_tsub_comm (card_finset_fin_le I) (card_finset_fin_le J), sum_map, sum_disjSum]
  simp only [Equiv.coe_toEmbedding, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right, pt, sg, Pi.smul_apply,
    sum_empty, ← smul_sum, smul_zero, add_zero, pow_add, add_assoc]
  ring

theorem size_twist (ρ : State M R e) (t : T.Flat) (p : 0 ≤ δ) (w : b - a = M.wt δ) (o : M.nef) :
    ρ.size (T.quot (a + o) (b + o)) = (Size.of ρ).lengths T δ (a + o) := size_quot ρ t p (by simpa)

theorem diff_eq (ρ : State M R e) (t : T.Flat) (p : 0 ≤ δ) (w : b - a = M.wt δ) (μ : Fin n → M.nef) :
    ρ.diff T a b μ = dif (μ ·) ((Size.of ρ).lengths T δ) a := by simp [State.diff, mix_apply, size_twist ρ t p w]

theorem op_dif_eq (F : Factor M C) (ρ : State M R e) (t : T.Flat) (p : 0 ≤ δ) (B : MultilinearMap ℤ (fun _ : Fin (3 + n) => M.Λ) ℝ)
    (h : ∀ (μ) {a b : M.nef}, b - a = M.wt δ → ρ.diff T a b μ = B (μ ·)) (μ : Fin n → M.nef) (v a) :
    op F v (dif (μ ·) ((Size.of ρ).lengths T δ)) a = ∑ t, v t * B (Fin.append (F.curve t) (μ ·)) := by
  have k (μ : Fin (3 + n) → M.Λ) (m : ∀ i, μ i ∈ M.nef) : dif μ ((Size.of ρ).lengths T δ) = fun _ => B μ := by
    lift μ to Fin (3 + n) → M.nef using m
    exact eq_of_quot ((((Size.of ρ).cocycle t).mix ..).poly p) (mem_poly.2 fun _ => ⟨1, by simp⟩) δ fun a b w => (diff_eq ρ t p w μ).symm.trans (h μ w)
  refine (op_dif ..).trans (sum_congr rfl fun s _ => congrArg _ ?_)
  rw [k _ (Fin.addCases (fun i => by simpa using nsmul_mem (cone_le F (F.curve_mem s i)) 2) (by simp)), div_eq_iff (by simp)]
  convert B.map_smul_univ (Fin.append (fun _ : Fin 3 => 2) fun _ : Fin n => 1) (Fin.append (F.curve s) (μ ·)) using 1
  · exact congrArg B (funext (Fin.addCases (by simp [ofNat_zsmul]) (by simp)))
  · simp [Fin.prod_univ_add, mul_comm]

theorem start_diff (t : T.Flat) (p : 0 ≤ δ) (w : b - a = M.wt δ) (μ : Fin n → M.nef) :
    (State.start M R).diff T a b μ = ∑ I : Finset (Fin n), (-1) ^ (n - #I) * (T.quot a b).hilbert (∑ i ∈ I, μ i) := sum_congr rfl fun I _ => by
  rw [size_twist _ t p w, (stands_quot t p w).shift]
  refine congrArg _ ((State.start_rk _).trans ?_)
  rw [id_app, LinearMap.range_id]; exact congrArg (T.quot a b).hilbert (add_zero _)

end Numbers

theorem NefGradedModule.HasDim.start_quotientLengthDegreeLT (d : T.HasDim n) (t : T.Flat) : (State.start M R).QuotientLengthDegreeLT T (n + 1) := fun m l μ a b δ p w => by
  simpa only [start_diff t p w, zero_add] using (t.good p w).regular.difference_eq_zero (t.good p w).finite (d p w) l 0 μ fun i => (μ i).2

theorem State.QuotientLengthDegreeLT.next {ρ : State M R e} (d : ρ.QuotientLengthDegreeLT T n) (t : T.Flat) (F : Factor M C) : (F.next ρ).QuotientLengthDegreeLT T (n - 3) := fun m l μ a b δ p w => by
  obtain ⟨W, u, k⟩ := (step_next F ρ t).dif μ
  refine (diff_eq _ t p w μ).trans (congrFun (((step_next F ρ t).new.mix ..).ext F F (mild C) .zero u p fun η p a ε x _ f n _ => ?_) a)
  simpa [op_dif_eq F ρ t f.nonneg 0 (fun μ _ _ => d (3 + m) (by omega) μ f.nonneg)] using k p f n

theorem State.QuotientLengthDegreeLT.size_eq_zero {ρ : State M R e} (d : ρ.QuotientLengthDegreeLT T 0) (p : 0 ≤ δ) (w : b - a = M.wt δ) : ρ.size (T.quot a b) = 0 := by
  simpa [State.diff] using d 0 le_rfl 0 p w

theorem Factor.next_sum (F : Factor M C) {e : ι → ℕ} (ρ : ∀ i, State M R (e i)) {T : ι → NefGradedModule M R} (t : ∀ i, (T i).Flat) (c : ι → ℝ) (o : ι → M.nef)
    (h : ∀ {a b : M.nef} {δ}, 0 ≤ δ → b - a = M.wt δ → ∑ i, c i * (ρ i).size ((T i).quot (a + o i) (b + o i)) = 0) (p : 0 ≤ δ) (w : b - a = M.wt δ) :
    ∑ i, c i * (F.next (ρ i)).size ((T i).quot (a + o i) (b + o i)) = 0 := by
  have s (i) := step_next F (ρ i) (t i)
  obtain ⟨W, u, k⟩ := Step.sum s c fun i => (o i).2
  have := (Cocycle.sum (fun i => (s i).new.move (o i)) c).ext F F (mild C) .zero u p fun η p a ε x _ f n _ => ?_
  · simpa [size_twist _ (t _) p w] using congrFun this a
  have z := eq_of_quot ((Cocycle.sum (fun i => (s i).old.move (o i)) c).poly f.nonneg) (zero_mem _) ε fun a b w => by
    simpa [size_twist _ (t _) f.nonneg w] using h f.nonneg w
  simpa only [z, map_zero, Pi.zero_apply] using k p f n

theorem Factor.sum_next (F : Factor M C) {C' : ι → Coefficients} {F' : ∀ i, Factor M (C' i)} {z : ι → C.X → C.T → ℝ} (l : ∀ i, F.Like (F' i) (z i))
    (c : ι → ℝ) {v : C.T → ℝ} (h : ∀ x t, ∑ i, c i * z i x t = v t) (ρ : State M R e) (t : T.Flat) (p : 0 ≤ δ) (w : b - a = M.wt δ) :
    ∑ i, c i * ((F' i).next ρ).size (T.quot a b) = ∑ t, v t * central (fun o => ρ.size (T.quot (a + o) (b + o))) F.base (F.curve t) := by
  have s (i) := step_next (F' i) ρ t
  have g := (Size.of ρ).cocycle t
  have m : Mild fun x (k : ι × C.T) => z k.1 x k.2 := fun ⟨i, t⟩ => by
    obtain ⟨p, q, _, -, -, -, -, e⟩ := l i
    obtain ⟨m, K, k⟩ := mild (C' i) (q t)
    simp only [e]; exact ⟨m.comp p.measurable, K, fun _ => k _⟩
  have := (Cocycle.sum (fun i => (s i).new) c).ext F F m (W := fun ε a => ∑ i, |c i| * op F 1 ((Size.of ρ).lengths T ε) a)
    (g' := fun ε => op F v ((Size.of ρ).lengths T ε)) (g.mix ..) (fun _ _ e => by ext; simp [g.adds e, mul_add, sum_add_distrib]) p ?_
  · simp only [size_twist ρ t p w, size_quot _ t p w]
    obtain o | ⟨⟨j⟩⟩ := isEmpty_or_nonempty (Fin C.m)
    · obtain rfl : δ = 0 := cut_colours F (· = 0) rfl (by simp +contextual) p fun _ => o.elim
      simp [(s _).new.adds.zero, g.adds.zero, central]
    simpa [central_eq F j, op_apply, Fintype.sum_prod_type, mul_sum, mul_assoc] using congrFun this a
  intro η o a ε x _ f ⟨U, j, n, m, u, k, y⟩ _
  have this (f) : op F v f a = ∑ i, c i * op F (z i x) f a := by simp only [op_apply, ← h x, sum_mul, mul_sum, mul_assoc]; exact sum_comm
  rw [this, Finset.sum_apply]
  refine abs_sum_sub_le c fun i => ?_
  obtain ⟨p, q, r, col, bump, curve, base, e⟩ := l i
  have d (v f) : op (F' i) v f a = op F (fun t => v (q t)) f a := by simp only [op_apply, Fintype.sum_prod_type, ← q.sum_comp, pt, curve, base]
  have := (s i).near (v := (C' i).coef (p x)) o f ⟨p.symm ⁻¹' U, r j, n, p.symm.measurable m,
    p.surjective.forall.2 fun x k => (col x).trans (congrArg r (u (by simpa using k))),
    by simpa [bump _ (p.symm.measurable m), Set.preimage_preimage],
    p.surjective.forall.2 fun x k => q.surjective.forall.2 fun t => by simpa only [e] using y x (by simpa using k) (i, t)⟩
  simp only [d, ← e] at this; exact this

end SteinbergRankThree.Bundles.Curves
