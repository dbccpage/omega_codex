import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.BoundedGrowth
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.NoetherReesTheorem

noncomputable section
namespace SteinbergForms.Length
open Filter Topology Maass SteinbergRankThree SteinbergRankThree.Half Set
open scoped NNReal

variable [SteinbergRankThree.Datum] {σ : Scale} {P : Type} [Leaf P] {𝕜 : Coef} {Y Z : Set P} {t : Set (P → Cl)} {f : P → Cl}

theorem exists_span_integral {A : Subalgebra 𝕜.int (P → Cl)} (M : IsModel Y A) : ∃ b : Set (P → Cl), b.Finite ∧ b ⊆ Integral 𝕜 Y ∧
    ∀ j : ℕ, ∀ f ∈ Integral 𝕜 Y, ∃ g ∈ Submodule.span A b, ∃ h ∈ Integral 𝕜 Y, f = g + (ℓ : P → Cl) ^ j * h := by
  obtain ⟨b, k⟩ := M.noetherian_one (J := Empty) (s := Empty.elim) (·.elim) (α := Integral 𝕜 Y) (κ := Unit) 0 (fun f _ => f) fun f _ => by
    rw [Fintype.prod_empty]; exact f.2
  refine ⟨Subtype.val '' (b : Set (Integral 𝕜 Y)), toFinite _, image_subset_iff.2 fun f _ => f.2, fun j f m => ?_⟩
  induction j with
  | zero => exact ⟨0, zero_mem _, f, m, by simp⟩
  | succ j i =>
    obtain ⟨g, mg, h, mh, rfl⟩ := i
    obtain ⟨u, mu, r, s, c, e, k⟩ := k ⟨h, mh⟩
    refine ⟨g + (ℓ ^ j) • ∑ a ∈ r, c a * a, add_mem mg (nsmul_mem (sum_mem fun a m => ?_) _), u * h, mul_mem (M.le mu) mh, by rw [← e ()]; simp only [nsmul_eq_mul]; push_cast; ring⟩
    obtain ⟨n, -, k⟩ := k a m
    rw [Subsingleton.elim n 0, Rees.ideal_zero] at k
    exact Submodule.smul_mem _ (⟨_, k⟩ : A) (Submodule.subset_span ⟨a, s m, rfl⟩)

theorem exists_finite_adjoin {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {t : Set A} (h : (Algebra.adjoin R t).FG) :
    ∃ s ⊆ t, s.Finite ∧ Algebra.adjoin R t ≤ Algebra.adjoin R s := by
  obtain ⟨g, e⟩ := h
  have (a) (m : a ∈ Algebra.adjoin R t) : ∀ᶠ s : Finset t in atTop, a ∈ Algebra.adjoin R (Subtype.val '' (s : Set t)) := by
    induction m using Algebra.adjoin_induction with
    | mem a m => exact (eventually_ge_atTop {⟨a, m⟩}).mono fun s l => Algebra.subset_adjoin ⟨⟨a, m⟩, l (by simp), rfl⟩
    | algebraMap r => exact .of_forall fun _ => Subalgebra.algebraMap_mem _ r
    | add _ _ _ _ a b => exact a.mp (b.mono fun _ b a => add_mem a b)
    | mul _ _ _ _ a b => exact a.mp (b.mono fun _ b a => mul_mem a b)
  obtain ⟨s, k⟩ := (g.eventually_all.2 fun a m => this a (e.le (Algebra.subset_adjoin m))).exists
  exact ⟨Subtype.val '' (s : Set t), Subtype.coe_image_subset _ _, s.finite_toSet.image _, e.ge.trans (Algebra.adjoin_le k)⟩

inductive Deg (t : Set (P → Cl)) : ℕ → (P → Cl) → Prop
  | const (k c) : Deg t k fun _ => c
  | gen : ∀ {f}, f ∈ t → Deg t 1 f
  | protected add : ∀ {k f g}, Deg t k f → Deg t k g → Deg t k (f + g)
  | protected mul : ∀ {j k f g}, Deg t j f → Deg t k g → Deg t (j + k) (f * g)

omit [Leaf P] in
theorem Deg.mono {j k} (h : Deg t j f) (l : j ≤ k) : Deg t k f := by simpa [l, ← Pi.one_def] using h.mul (.const (k - j) 1)

theorem Deg.hasTaylor {k} (h : Deg t k f) (fn : ∀ f ∈ t, IsFn 𝕜 f) (z) : HasTaylor z f (taylor z f) := by
  suffices ∃ F, HasTaylor z f F from this.elim fun _ h => h.eq ▸ h
  induction h with
  | const => exact ⟨_, hasTaylor_const ..⟩
  | gen m => exact ⟨_, (fn _ m).hasTaylor z⟩
  | add _ _ a b => exact ⟨_, a.choose_spec.add b.choose_spec⟩
  | mul _ _ a b => exact ⟨_, a.choose_spec.mul b.choose_spec⟩

theorem Inner.exists_model (h : Inner Y Z) (𝕜₀ : Coef) : ∃ 𝕜 ≥ 𝕜₀, ∃ (S : Set (P → Cl)) (r : ℝ≥0) (W : Set P), S.Finite ∧ r < 1 ∧ (S ⊆ Sec 𝕜 Y fun _ => r) ∧
    Y ⊆ W ∧ W ⊆ Z ∧ IsModel W (Algebra.adjoin 𝕜.int S) := by
  obtain ⟨R, 𝕜₁, F, ρ, lt, finF, fnF, inY, inZ⟩ := h
  obtain ⟨𝕜, l₀, l₁⟩ := exists_ge_ge 𝕜₀ 𝕜₁
  obtain ⟨t₀, bd, M⟩ := exists_isModel_region P 𝕜 (R + 1)
  obtain ⟨s, sub, fin, le⟩ := exists_finite_adjoin M.fg
  let r : ℝ≥0 := max ρ.toNNReal (ℓ : ℝ≥0)⁻¹
  have r₁ : r < 1 := max_lt (Real.toNNReal_lt_one.2 lt) (inv_lt_one_of_one_lt₀ one_lt_ell)
  have sm : s ∪ F ⊆ Sec 𝕜 Y fun _ => r := union_subset (fun f m => Sec_mono (subset_univ _) (fun z m => le_max_of_le_right (by
    grw [mem_region_iff_height.1 (inY z m).1, pow_succ, ← div_div, div_self_le_one, one_div])) (bd (sub m)))
    fun f m => ⟨(fnF f m).mono l₁, fun z k => le_max_of_le_left (((inY z k).2 f m).trans ρ.le_coe_toNNReal)⟩
  have int : Algebra.adjoin 𝕜.int (s ∪ F) ≤ Integral 𝕜 Y := Algebra.adjoin_le fun f m => Sec_mono .rfl (fun _ _ => r₁.le) (sm m)
  refine ⟨𝕜, l₀, _, r, _, fin.union finF, r₁, sm, ?_, ?_, M.extend (le.trans (Algebra.adjoin_mono subset_union_left))
    (Subalgebra.fg_def.2 ⟨_, fin.union finF, rfl⟩) fun f m => (int m).1⟩
  exacts [fun z m => ⟨region_mono R.le_succ (inY z m).1, fun f k => (int k).2 z m⟩, fun z k => inZ z k.1 fun f m => k.2 f (Algebra.subset_adjoin (.inr m))]

theorem Inner.exists_approx (h : Inner Y Z) (𝕜₀ : Coef) : ∃ 𝕜 ≥ 𝕜₀, ∃ (t : Set (P → Cl)) (D : ℕ), t.Finite ∧ (∀ f ∈ t, IsFn 𝕜 f) ∧
    ∀ j, ∀ f ∈ Integral 𝕜₀ Z, ∃ g, Deg t (D * j + 1) g ∧ f - g ∈ Sec 𝕜 Y fun _ => ‖(ℓ : Cl)‖₊ ^ j := by
  obtain ⟨𝕜, l₀, S, r, W, fin, r₁, sm, inY, inZ, M⟩ := h.exists_model 𝕜₀
  obtain ⟨b, finb, ib, span⟩ := exists_span_integral M
  have anti := Integral_anti (𝕜 := 𝕜) inY
  obtain ⟨D, lD⟩ := NNReal.exists_pow_lt_of_lt_one (nnnorm_pos.2 l_ne) r₁
  refine ⟨𝕜, l₀, S ∪ b, D, fin.union finb, fun f m => m.elim (fun m => (sm m).1) fun m => (ib m).1, fun j f m => ?_⟩
  let N (k) (f : P → Cl) := ∃ g, Deg (S ∪ b) k g ∧ f - g ∈ Sec 𝕜 Y fun _ => ‖(ℓ : Cl)‖₊ ^ j
  have small {k f} (m : f ∈ Sec 𝕜 Y fun _ => ‖(ℓ : Cl)‖₊ ^ j) : N k f := ⟨0, .const k 0, by rwa [sub_zero]⟩
  have add {k f g} : N k f → N k g → N k (f + g) := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.add c, by rw [add_sub_add_comm]; exact add_mem b d⟩
  have mul {k n f g} (d : Deg (S ∪ b) n g) (m : g ∈ Integral 𝕜 Y) : N k f → N (k + n) (f * g) := fun ⟨_, a, b⟩ =>
    ⟨_, a.mul d, by rw [← sub_mul, mul_comm]; exact Integral.mul_mem_Sec m b⟩
  have alg (a) (m : a ∈ Algebra.adjoin 𝕜.int S) : N (D * j) a := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at m
    induction m using Submodule.span_induction with
    | zero => exact small (zero_mem _)
    | add _ _ _ _ a b => exact add a b
    | smul c a _ h => rw [Algebra.smul_def, mul_comm _ a]; exact mul (.const 0 c) (Subalgebra.algebraMap_mem _ c) h
    | mem a m =>
      obtain ⟨n, d, k⟩ : ∃ n, Deg (S ∪ b) n a ∧ a ∈ Sec 𝕜 Y fun _ => r ^ n := by
        induction m using Submonoid.closure_induction_right with
        | one => exact ⟨0, .const 0 1, isFn_one, by simp⟩
        | mul_right a _ c m h => exact h.elim fun n h => ⟨n + 1, h.1.mul (.gen (.inl m)), mul_mem_Sec h.2 (sm m)⟩
      obtain l | l := le_total n (D * j)
      · exact ⟨a, d.mono l, by simp⟩
      · exact small (Sec_mono .rfl (fun _ _ => by grw [← lD, ← pow_mul]; exact pow_le_pow_right_of_le_one' r₁.le l) k)
  obtain ⟨g, mg, h, mh, rfl⟩ := span j f ⟨m.1.mono l₀, fun z k => m.2 z (inZ k)⟩
  refine add ?_ (small ⟨((isFn_natCast ℓ).pow j).mul mh.1, fun z m => by
    grw [Pi.mul_apply, nnnorm_mul, (anti mh).2 z m]; simp⟩)
  obtain ⟨n, c, x, rfl⟩ := Submodule.mem_span_set'.1 mg
  exact Finset.sum_induction _ _ (fun _ _ => add) (small (zero_mem _)) fun i _ => mul (.gen (.inr (x i).2)) (anti (ib (x i).2)) (alg _ (c i).2)

structure IsDegree {R : Type} [CommRing R] [Algebra Cl R] (deg : R → ℕ) : Prop where
  const (c) : deg (algebraMap Cl R c) = 0
  add (p q) : deg (p + q) ≤ max (deg p) (deg q)
  mul (p q) : deg (p * q) ≤ deg p + deg q

theorem IsDegree.exists_denom {R A ι : Type} [CommRing R] [Algebra Cl R] [CommRing A] [Algebra Cl A] {deg : R → ℕ} (h : IsDegree deg) (G : Submonoid R) (z : ι → P)
    (Ψ : ι → MvPowerSeries (Var P) Cl →ₐ[Cl] A) (φ : ι → R →ₐ[Cl] A) (fin : t.Finite) (fn : ∀ f ∈ t, IsFn 𝕜 f)
    (fr : ∀ f ∈ t, ∃ p, ∃ q ∈ G, ∀ b, Ψ b (taylor (z b) f) * φ b q = φ b p) :
    ∃ q ∈ G, ∃ D, ∀ k f, Deg t k f → ∃ p, deg p ≤ D * k ∧ ∀ b, Ψ b (taylor (z b) f) * φ b q ^ k = φ b p := by
  choose! p q m e using fr
  choose! r er using fun f (m : f ∈ t) => Finset.dvd_prod_of_mem q (fin.mem_toFinset.2 m)
  obtain ⟨D, l, l'⟩ := ((eventually_ge_atTop (deg (∏ f ∈ fin.toFinset, q f))).and (fin.eventually_all.2 fun f _ => eventually_ge_atTop (deg (p f * r f)))).exists
  refine ⟨_, G.prod_mem fun f k => m f (fin.mem_toFinset.1 k), D, fun k f d => ?_⟩
  generalize ∏ f ∈ fin.toFinset, q f = Q at *
  induction d with
  | const k c =>
    refine ⟨algebraMap Cl R c * Q ^ k, ?_, fun b => by simp [MvPowerSeries.c_eq_algebraMap]⟩
    induction k with
    | zero => simp [h.const]
    | succ k i => grw [pow_succ, ← mul_assoc, h.mul, i, l, mul_add_one]
  | @gen f m => exact ⟨p f * r f, by simpa using l' f m, fun b => by rw [pow_one, er f m, map_mul, ← mul_assoc, e f m, map_mul]⟩
  | add a b x y =>
    obtain ⟨⟨p, l, e⟩, p', l', e'⟩ := And.intro x y
    exact ⟨p + p', (h.add ..).trans (max_le l l'), fun _ => by simp [((a.hasTaylor fn _).add (b.hasTaylor fn _)).eq, Pi.add_def, add_mul, e, e']⟩
  | mul a b x y =>
    obtain ⟨⟨p, l, e⟩, p', l', e'⟩ := And.intro x y
    exact ⟨p * p', by grw [h.mul, l, l', mul_add], fun _ => by rw [Pi.mul_def, ((a.hasTaylor fn _).mul (b.hasTaylor fn _)).eq, map_mul, map_mul, ← e, ← e']; ring⟩

variable (σ) in
theorem Inner.exists_fraction (h : Inner Y Z) (𝕜 : Coef) (T : ℕ) : ∀ᶠ C in atTop, ∀ {R A ι : Type} [CommRing R] [Algebra Cl R] [CommRing A] [Algebra Cl A]
    {deg : R → ℕ} (G : Submonoid R) (z : ι → P) (Ψ : ι → MvPowerSeries (Var P) Cl →ₐ[Cl] A) (φ : ι → R →ₐ[Cl] A), IsDegree deg → (∀ b, z b ∈ Y) →
    (∀ 𝕜 f, IsFn 𝕜 f → ∃ p, ∃ q ∈ G, ∀ b, Ψ b (seriesAt C (z b) f) * φ b q = φ b p) → ∃ q ∈ G, ∃ D, ∀ f : σ → P → Cl, (∀ i, f i ∈ Integral 𝕜 Z) →
      ∃ p : σ → R, (∀ i, deg (p i) ≤ D * σ.N i) ∧ ∀ b, ∃ e : σ → MvPowerSeries (Var P) Cl, Sized (-T) e ∧
        ∀ i, Ψ b (seriesAt C (z b) (f i) - e i) * φ b q ^ σ.N i = φ b (p i) := by
  obtain ⟨U, inn, deep⟩ := h.exists_deep
  obtain ⟨𝕜₁, l₁, t, D, fin, fn, ap⟩ := inn.exists_approx 𝕜
  filter_upwards [deep] with C deep R A ι _ _ _ _ deg G z Ψ φ hd mz fr
  obtain ⟨q, mq, D', den⟩ := hd.exists_denom G z (fun b => (Ψ b).comp (MvPowerSeries.rescaleAlgHom fun _ => (ℓ : Cl) ^ C)) φ fin fn fun f m => by
    simpa only [AlgHom.comp_apply, MvPowerSeries.rescaleAlgHom_apply] using fr _ f (fn f m)
  refine ⟨_, pow_mem mq (D * T + 1), D' * (D * T + 1), fun f m => ?_⟩
  choose g dg sg using fun i => ap (T * σ.N i) _ (m i)
  choose p dp e using fun i => den ((D * T + 1) * σ.N i) _ ((dg i).mono (by linarith [σ.N_pos i]))
  refine ⟨p, fun i => mul_assoc D' .. ▸ dp i, fun b => ⟨fun i => seriesAt C (z b) (f i - g i), ?_, fun i => ?_⟩⟩
  · obtain ⟨𝕜₂, l, k⟩ := ((eventually_ge_atTop 𝕜₁).and (Coef.eventually_has (z b))).exists
    refine ⟨𝕜₂, 1, zero_le_one, .of_forall fun i => (deep _ (mz b)).bound ((sg i).1.mono l) k fun y m => le_trans ((sg i).2 y m) ?_⟩
    rw [neg_mul, Real.rpow_neg l_pos.le, ← Nat.cast_mul, Real.rpow_natCast]; simp
  · rw [← e, pow_mul, map_pow, ← map_sub, Pi.sub_def, (((m i).1.hasTaylor _).sub ((dg i).hasTaylor fn _)).eq, sub_sub_cancel, AlgHom.comp_apply,
      MvPowerSeries.rescaleAlgHom_apply]

variable (P) in
def wallPolys : Submonoid (MvPolynomial (Var P) Cl) where
  carrier := {q | ∃ s, ∀ z : P, q.eval (coord z) = wallProd s z}
  one_mem' := ⟨0, by simp [wallProd]⟩
  mul_mem' := fun ⟨s, a⟩ ⟨t, b⟩ => ⟨s + t, by simp [wallProd_add, a, b]⟩

theorem exists_quotient (h : IsFn 𝕜 f) : ∃ p, ∃ q ∈ wallPolys P, ∀ z, taylor z f * expandAt (coord z) q = expandAt (coord z) p := by
  obtain ⟨p, s, e⟩ := isFn_iff_quotient.1 h
  choose w ew using fun a : walls (P := P) => (Leaf.isWall a.1 a.2).exists_poly
  have k (z : P) : (s.map w).prod.eval (coord z) = wallProd s z := by simp only [map_multiset_prod, Multiset.map_map, wallProd, ew]; rfl
  exact ⟨p.map (algebraMap _ _), _, ⟨s, k⟩, fun z => by rw [← taylor_eval, funext k, ← h.taylor_fun_mul (isFn_wallProd s).1, funext e, taylor_aeval]⟩

end SteinbergForms.Length
