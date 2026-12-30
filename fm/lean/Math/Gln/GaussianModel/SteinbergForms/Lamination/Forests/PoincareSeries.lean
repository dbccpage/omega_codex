import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.Skoda
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal Pointwise
open MulOpposite

variable [SteinbergRankThree.Datum] {σ : Scale} {P Γ H : Type} [Leaf P] {ω δ : P → ℝ≥0}

structure DecaysPolynomially (ω δ : P → ℝ≥0) : Prop where
  nef : Nef ⊥ fun z => δ z * ω z
  le_one (z) : δ z ≤ 1
  slow : ∃ C : ℕ, ∀ z, 1 ≤ δ z * (ℓ * height z) ^ C
  small : ∀ η > 0, ∃ R, ∀ z ∉ region P R, δ z ≤ η

theorem exists_decaysPolynomially_of_ample [Nonempty P] (a : Ample ω) {n : ℕ} (h : ∀ z, ω z ≤ height z ^ n) : ∃ δ, DecaysPolynomially ω δ := by
  obtain ⟨y⟩ := ‹Nonempty P›
  obtain ⟨R, r⟩ := exists_region y
  obtain ⟨C, k⟩ := (ample_iff.1 a).exists
  obtain ⟨s, -, pk, k⟩ := k R
  obtain ⟨θ, m, e⟩ := k y r
  replace pk := pk θ m
  obtain ⟨b, l⟩ := pk.inv.exists_bound
  refine ⟨fun z => ‖θ z‖₊ / ω z, by simpa [(a.1 _).ne'] using pk.isFn.nef, pk.div_le_one, ⟨n + 2 * b, fun z => ?_⟩, fun η p => ?_⟩
  · obtain ⟨R, u, v⟩ := exists_nat_pow_near (one_le_height z) one_lt_ell
    have x : height z ≤ ℓ * height z := le_mul_of_one_le_left' one_lt_ell.le
    have y : ‖θ z‖₊⁻¹ ≤ (ℓ * height z) ^ (2 * b) := by
      rw [← nnnorm_inv, pow_mul]; refine (l _ z (mem_region_iff_height.2 v.le)).trans ?_
      rw [pow_mul']; refine pow_le_pow_left' ?_ _
      rw [pow_succ, pow_succ', sq]; exact mul_le_mul' (mul_le_mul_right u _) (le_mul_of_one_le_right' (one_le_height z))
    grw [pow_add, ← y, ← x, ← h]
    have := a.1 z; have := nnnorm_pos.2 (pk.ne_zero z)
    exact le_of_eq (by field_simp)
  obtain ⟨S, l⟩ := pow_unbounded_of_one_lt ((ℓ * height y) ^ C / η ^ C) one_lt_ell
  refine ⟨S, fun z m => not_lt.1 fun k => l.not_ge ?_⟩
  rw [mem_region_iff_height, not_le] at m
  grw [le_div_iff₀' (pow_pos p _), ← pk.decay y z, e, div_self (a.1 y).ne', one_mul, ← k.le, m.le]

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [TopologicalSpace H] [MeasureSpace H] {ρ τ : σ → H → P → ℝ≥0}

theorem DecaysPolynomially.isWeight (f : DecaysPolynomially ω δ) : IsWeight fun (_ : σ) (_ : H) => δ := .of_bounded fun _ => ⟨1, fun z _ => f.le_one z⟩

theorem DecaysPolynomially.isNef (f : DecaysPolynomially ω δ) (a : Ample ω) (w : IsWide ω τ) : ∀ᶠ c in 𝓝[>] 0, IsNef fun i g z => τ i g z * δ z ^ expo c i :=
  (w.eventually a).mono fun c h => by
    convert (h.isNef a).mul (f.nef.isNef.power (.expo c)) using 4 with i g z
    have := a.1 z; rw [mul_pow]; field_simp

theorem DecaysPolynomially.runge [OpensMeasurableSpace H] (f : DecaysPolynomially ω δ) (L : Cuts K P H) (a : Ample ω) (R) : ∃ (R' : ℕ) (d : P → ℝ≥0), (∀ z, d z ≤ 1) ∧
    (∃ (n : ℕ) (A : ℝ≥0), ∀ z, d z ^ n ≤ A * δ z) ∧ ∀ ε > 0, ∀ ρ τ, IsWeight ρ → IsWeight τ → (IsNef fun i g z => τ i g z / ω z ^ expo ε i) → τ ≤ ρ →
      (∀ i, ∀ g ∈ L.window, ∀ z ∈ region P R', ρ i g z ≤ τ i g z) → ∀ s, L.Le s ρ →
        ∃ φ, (L.Le φ fun i g z => τ i g z * d z ^ expo ε i) ∧ L.Le (s - φ) fun i g z => ρ i g z * lowerOnPatch .univ R 1 g z ^ expo ε i := by
  obtain ⟨c, p, h⟩ := a.runge
  obtain ⟨R', B, r, h⟩ := h R _ (inv_pos.2 ell_pos)
  have le (z : P) : (1 ⊓ B / height z) ^ c ≤ 1 := NNReal.rpow_le_one inf_le_left p.le
  refine ⟨R', _, le, ?_, fun ε e ρ τ w w' n lt gt s l => ?_⟩
  · obtain ⟨C, k⟩ := f.slow
    obtain ⟨n, l⟩ := exists_nat_ge (C / c)
    refine ⟨n, (B * ℓ) ^ C, fun z => ?_⟩
    have := height_pos z
    calc _ ≤ (1 ⊓ B / height z) ^ C * 1 := by
          rw [← NNReal.rpow_mul_natCast, ← add_sub_cancel (C : ℝ) (c * n), NNReal.rpow_add_of_nonneg _ C.cast_nonneg (sub_nonneg.2 ((div_le_iff₀' p).1 l)),
            NNReal.rpow_natCast]
          exact mul_le_mul_right (NNReal.rpow_le_one inf_le_left (sub_nonneg.2 ((div_le_iff₀' p).1 l))) _
      _ ≤ _ := (mul_le_mul' (pow_le_pow_left' inf_le_right _) (k z)).trans_eq (by simp only [mul_pow, div_pow]; field_simp)
  have w₁ : IsWeight fun (_ : σ) (_ : H) (z : P) => (1 ⊓ B / height z) ^ c := .of_bounded fun _ => ⟨1, fun z _ => le z⟩
  obtain ⟨x, b, e⟩ := l.split (B := fun (_ : Fin 2) _ f => f) (τ := ![_, _]) w
    (Fin.forall_fin_two.2 ⟨w'.mul (w₁.power (.expo ε)), w.mul ((isWeight_dip_univ_one R).power (.expo ε))⟩) (fun _ => .id) <| by
    filter_upwards [n.eventually] with 𝕜 n S t δ d
    obtain ⟨𝓡, nf, n⟩ := n (S ⊔ R') _ L.bounded
    refine ⟨S ⊔ R', fun g m => ?_⟩
    filter_upwards [n, (tendsto_exponent_atTop e).eventually (h 𝕜 _ 𝓡 (region_mono le_sup_right) nf)] with i n h f hf
    obtain ⟨θ, k, u⟩ := n g (subset_closure m)
    replace u z (m : z ∈ region P (S ⊔ R')) : τ i g z = θ z * ω z ^ expo ε i := (div_eq_iff (pow_pos (a.1 z) _).ne').1 (u m)
    obtain ⟨y, hy, near⟩ := h θ k f (Sec_mono (region_mono le_sup_right) (fun z o => (gt i g m z o).trans (u z (region_mono le_sup_right o)).le) hf)
    have b z (m : z ∈ region P S) : ‖y z‖₊ ≤ τ i g z * ((1 ⊓ B / height z) ^ c) ^ expo ε i := by
      simpa only [u z (region_mono le_sup_left m), mul_pow, mul_assoc] using hy.2 z (region_mono le_sup_left m)
    refine ⟨![y, f - y], Fin.forall_fin_two.2 ⟨⟨hy.1, fun z m => le_mul_of_one_le_of_le (one_le_size.2 d.le) (b z m)⟩,
      near.1, fun z m => le_mul_of_one_le_of_le (one_le_size.2 d.le) ?_⟩, by simp⟩
    by_cases k : z ∈ region P R
    · simpa [lowerOnPatch, k, mul_comm] using (near.2 z k).trans (mul_le_mul_right ((u z (region_mono le_sup_left m)).ge.trans (lt i g z)) _)
    · simpa [lowerOnPatch, k, sub_eq_add_neg] using (IsUltrametricDist.nnnorm_add_le_max (f z) (-y z)).trans (max_le (hf.2 z (region_mono le_sup_left m))
        (by simpa using (b z m).trans (mul_le_of_le_of_le_one (lt i g z) (pow_le_one' (le z) _))))
  exact ⟨x 0, b 0, by simpa [← e] using b 1⟩

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H] {p : Polarisation P Γ} {j : Cocycle σ P Γ} (L : Label K P Γ H)

theorem DecaysPolynomially.decays (f : DecaysPolynomially ω δ) (k : j.Keeps ρ) (w : IsWeight ρ) (w' : IsWeight τ) {c} (p : 0 < c)
    (l : ∀ i g z, τ i g z ≤ ρ i g z * δ z ^ expo c i) : j.Decays τ := k.decays_of_ratio w w' fun t => by
  obtain ⟨η, q, h⟩ := exists_pos_pow_exponent_le_size (σ := σ) p t
  exact (f.small η q).imp fun R k _ => h.mono fun i h g z m => by grw [l, k z m.2, h, mul_comm]

variable (j) in
def feeds (A : L.Sub) : L.Sub where
  carrier := {φ | L.Decays j φ ∧ L.series j φ ∈ A}
  zero_mem' := by simp [Label.Decays, Label.series]
  add_mem' a b := ⟨a.1.add b.1, a.1.series_add b.1 ▸ add_mem a.2 b.2⟩
  smul_mem' c _ a := ⟨a.1.smul c, a.1.series_smul c ▸ A.smul_mem c a.2⟩

theorem exists_series_of_near (w : IsWeight ρ) (k : j.Keeps ρ) (n : IsNef τ) (dec : j.Decays τ) (le : τ ≤ ρ) {C ε} (o : 0 ≤ C) (q : ε < 0)
    (h : ∀ s ∈ L.sections j, L.Le s ρ → ∃ φ, (L.Le φ fun i g z => size C i * τ i g z) ∧ L.Le (s - L.series j φ) fun i g z => size ε i * ρ i g z)
    {s} (m : s ∈ L.T j ρ) : ∃ φ t, (L.Le φ fun i g z => size t i * τ i g z) ∧ L.series j φ = s := by
  lamination_instances P Γ H
  have D {φ t} (l : L.Le φ fun i g z => size t i * τ i g z) : L.Decays j φ := Label.decays_of_le l (dec.mono ((IsMetric.size t).1.mul n.1) t (by simp))
  replace h (t s) (m : s ∈ L.sections j) (l : L.Le s fun i g z => size t i * ρ i g z) :
      ∃ φ, (L.Le φ fun i g z => size (t + C) i * τ i g z) ∧ L.Le (s - L.series j φ) fun i g z => size (t + ε) i * ρ i g z := by
    obtain ⟨φ, a, b⟩ := h (op (dilate K (-t)) • s) (Submodule.smul_mem _ _ m) ((le_dilate.2 l).trans fun _ _ _ => by simp [size_neg])
    refine ⟨op (dilate K t) • φ, by simpa only [size_add, mul_assoc] using le_dilate.2 a, ?_⟩
    simpa [size_add, mul_assoc, (D a).series_smul, smul_sub, smul_smul, ← op_mul, ← dilate_add] using (le_dilate (t := t)).2 b
  obtain ⟨m, t, l⟩ := (Label.mem_T w).1 m
  choose! X a b using h
  let u (n : ℕ) : L.Fun := n.rec s fun n s => s - L.series j (X (t + n * ε) s)
  have hu (n : ℕ) : u n ∈ L.sections j ∧ L.Le (u n) fun i g z => size (t + n * ε) i * ρ i g z := by
    induction n with
    | zero => exact ⟨m, by simpa using! l⟩
    | succ n ih => exact ⟨sub_mem ih.1 (L.series_mem _), by simpa only [Nat.cast_succ, add_one_mul, add_assoc] using! b _ _ ih.1 ih.2⟩
  let φ (n : ℕ) := X (t + n * ε) (u n)
  replace a (n : ℕ) : L.Le (φ n) _ := a _ _ (hu n).1 (hu n).2
  have lim : Tendsto (fun n : ℕ => t + n * ε + C) atTop atBot :=
    tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg q))
  have sum : Summable φ := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (Nat.cofinite_eq_atTop ▸ tendsto_zero_of_le n.1 a lim)
  obtain ⟨𝕜, field⟩ := L.exists_field n
  have tail (n : ℕ) : L.Le (∑' k, φ (k + n)) fun i g z => size (t + n * ε + C) i * τ i g z := le_tsum (fun _ => (a _).1) fun k =>
    field _ _ ((a _).trans fun i g z => mul_le_mul_left (size_mono (by push_cast; nlinarith [k.cast_nonneg (α := ℝ)])) _)
  have e (n : ℕ) : u n - L.series j (∑' k, φ (k + n)) = s - L.series j (∑' k, φ (k + 0)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, ((summable_nat_add_iff n).2 sum).tsum_eq_zero_add]
      simp only [zero_add, add_assoc, add_comm 1]
      rw [(D (a n)).series_add (D (tail _)), ← sub_sub]
  refine ⟨_, _, tail 0, (sub_eq_zero.1 (eq_zero_of_le w fun v => ?_)).symm⟩
  obtain ⟨n, l⟩ := (lim.eventually_le_atBot v).exists
  exact e n ▸ ((hu n).2.trans fun i g z => mul_le_mul_left (size_mono (by linarith)) _).sub
    (Label.le_series ((tail n).trans fun i g z => mul_le_mul' (size_mono l) (le i g z)) ((IsMetric.size v).1.mul w) (k.mul_left (.const _)))

theorem DecaysPolynomially.exists_series (f : DecaysPolynomially p.ω δ) : ∃ R, ∀ (j : Cocycle σ P Γ) ρ τ, IsWide p.ω ρ → j.Keeps ρ → IsWide p.ω τ → τ ≤ ρ →
    (∀ i, ∀ g ∈ L.window, ∀ z ∈ region P R, ρ i g z ≤ τ i g z) → ∀ᶠ c in 𝓝[>] 0, ∀ s ∈ L.T j ρ,
      ∃ φ t, (L.Le φ fun i g z => size t i * (τ i g z * δ z ^ expo c i)) ∧ L.series j φ = s := by
  classical
  lamination_instances P Γ H
  obtain ⟨R, h⟩ := exists_colouring p L.isOpen_window L.nonempty L.bounded
  obtain ⟨R₀, d, le, ⟨N, A, slow⟩, ru⟩ := f.runge L.toCuts p.ample R
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (pow_pos (inv_pos.2 ell_pos) N) A
  obtain ⟨R', far⟩ := f.small η q
  replace far (z) (m : z ∉ region P R') : d z ≤ (ℓ : ℝ≥0)⁻¹ := (lt_of_pow_lt_pow_left' N (lt_of_le_of_lt (by grw [slow, far z m]) small)).le
  obtain ⟨C, pk, ap⟩ := h (R ⊔ R')
  refine ⟨R₀, fun j ρ τ w k w' lt gt => ?_⟩
  obtain ⟨ε, e : 0 < ε, n, n'⟩ := (eventually_mem_nhdsWithin.and ((w.shade (Γ := Γ) p.ample).and (w'.shade (Γ := Γ) p.ample))).exists
  filter_upwards [f.isNef p.ample w', self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_const_mul (N : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const e)]
    with c nef (pos : 0 < c) (cε : N * c ≤ ε) s m
  have dec : j.Decays fun i g z => τ i g z * δ z ^ expo c i := f.decays k w.1 nef.1 pos fun i g z => mul_le_mul_left (lt i g z) _
  obtain ⟨T, hT⟩ := (IsCount.expo (σ := σ) c).pow_le_size A
  have fade : ∀ᶠ i : σ in σ.𝒰, ∀ z, d z ^ expo ε i ≤ size (T ⊔ 0) i * δ z ^ expo c i := by
    filter_upwards [hT, scaledExponent_mono cε, eventually_exponent_nat_mul N c] with i a b c z
    grw [pow_le_pow_right_of_le_one' (le z) b, c, pow_mul, slow, mul_pow, a, ← le_max_left]
  have D {φ t} (l : L.Le φ fun i g z => size t i * (τ i g z * δ z ^ expo c i)) : L.Decays j φ :=
    Label.decays_of_le l (dec.mono ((IsMetric.size t).1.mul nef.1) t (by simp))
  refine exists_series_of_near L w.1 k nef dec (fun i g z => mul_le_of_le_of_le_one (lt i g z) (pow_le_one' (f.le_one z) _)) (le_max_right T 0)
    (ε := -ε / 2) (by linarith) (fun s m l => ?_) m
  let Q (μ : H → P → ℝ≥0) := ∃ φ, (L.Le φ fun i g z => size (T ⊔ 0) i * (τ i g z * δ z ^ expo c i)) ∧
    L.Le (s - L.series j φ) fun i g z => ρ i g z * μ g z ^ expo ε i
  suffices Q fun _ _ => (ℓ : ℝ≥0)⁻¹ from this.imp fun _ h => ⟨h.1, h.2.mono fun _ =>
    (inv_pow_exponent_le_size (by linarith : -ε < -ε / 2)).mono fun i l _ _ _ _ => by rw [mul_comm]; gcongr⟩
  refine C.net.shade_induction (σ := σ) p.ample.isMetric (Q := Q) (fun μ o => ⟨0, .zero, ?_⟩) ?_ (.least C.net.nef)
  · simpa [Label.series] using l.trans fun i g z => le_mul_of_one_le_right' (one_le_pow₀ (n := expo ε i) (o g z))
  rintro x ν sh₀ ⟨ψ, hψ, r⟩
  obtain ⟨μ, hμ⟩ := exists_eq (a' := fun g z => ν g z ⊔ C.net.shade x g z)
  have sh : IsShade σ Γ p.ω μ := hμ ▸ sh₀.sup (C.net.isShade p.ample.isMetric x)
  have W := sh.isMetric.1.power (.expo ε)
  have M := C.measurable x
  obtain ⟨φ, a, b⟩ := ru ε e _ _ (w.1.mul W) (w'.1.mul W) (n' μ sh).2 (fun i g z => mul_le_mul_left (lt i g z) _)
    (fun i g a z b => mul_le_mul_left (gt i g a z b) _) (s - L.series j ψ) (by rwa [hμ])
  have a' : L.Le (L.only (C.Z x) φ) fun i g z => if g ∈ C.Z x then τ i g z * μ g z ^ expo ε i * d z ^ expo ε i else 0 :=
    a.only M fun _ => .of_forall fun i g m => by simp [m.1]
  have cmp : ∀ᶠ i in σ.𝒰, ∀ g z, (if g ∈ C.Z x then τ i g z * μ g z ^ expo ε i * d z ^ expo ε i else 0) ≤ size (T ⊔ 0) i * (τ i g z * δ z ^ expo c i) :=
    fade.mono fun i l g z => by split_ifs; swap; simp; grw [sh.le, l]; exact le_of_eq (by ring)
  have hφ := a'.mono fun _ => cmp.mono fun _ l g _ z _ => l g z
  have le' (i : σ) g z y : τ i g z * μ g z ^ expo ε i * d y ^ expo ε i ≤ ρ i g z * μ g z ^ expo ε i := by grw [le, lt i g z]; simp
  refine ⟨ψ + L.only (C.Z x) φ, hψ.add hφ, L.section_le_translates_of_le_peak C (pk x) k sh₀ (n _ sh₀).1 (sub_mem m (L.series_mem _)) ?_⟩
  have eq : L.only (C.Z x) φ + L.only (C.Z x)ᶜ φ = φ := by
    rw [← LinearMap.add_apply, ← only_union M M.compl disjoint_compl_right, Set.union_compl_self, a.only_univ]
  rw [← hμ, show s - L.series j (ψ + L.only (C.Z x) φ) = s - L.series j ψ - φ + L.only (C.Z x)ᶜ φ - (L.series j (L.only (C.Z x) φ) - L.only (C.Z x) φ) by
    rw [(D hψ).series_add (D hφ), eq_sub_of_add_eq' eq]; abel]
  refine ((b.trans fun i g z => ?_).add (a.only M.compl fun _ => .of_forall fun i g m z _ => ?_)).sub (L.le_series_sub a'
    (dec.mono (.ite M ((w'.1.mul W).mul ((IsWeight.of_bounded fun _ => ⟨1, fun z _ => le z⟩).power (.expo ε))) (.const 0)) _
      fun _ => cmp.mono fun _ l g z _ => l g z) fun γ n _ => ?_)
  · dsimp only; rw [mul_assoc, ← mul_pow]; gcongr
    exact (sh.mul_dip_one_le_dip ..).trans (sh.dip_univ_le_dip ..)
  · simpa [lowerOnPatch, show g ∉ C.Z x from m.1] using le' i g z z
  filter_upwards [sh.keeps k (expo ε) γ] with i k g _ _ z _
  unfold Cocycle.translate; dsimp only; split_ifs with u; swap; · simp
  grw [show τ i _ _ ≤ _ from lt i (γ⁻¹ • g) (γ⁻¹ • z), ← mul_assoc, k, lowerOnPatch]; split_ifs with v; swap; · grw [le]; simp
  rw [mul_assoc, ← mul_pow]; gcongr
  exact mul_le_of_le_one_of_le (sh.le g z) (far _ fun m => n (inv_eq_one.1 (ap x _ g v.1 u z (region_mono le_sup_left v.2) (region_mono le_sup_right m))))

end SteinbergForms.Lam
