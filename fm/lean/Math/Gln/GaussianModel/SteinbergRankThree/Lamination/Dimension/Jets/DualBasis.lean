import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Jets.Pivots
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Jets.Ordinary
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Operators

noncomputable section

namespace SteinbergRankThree.Lam.Dim

open GaussianFoundations Maass RankTwoForms Half Filter Topology Matrix
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P : Type} [Leaf P] (J : Jets K P) {𝕜 : Coef} {z : P} {R : ℕ}
  {f : P → Cl} {A : σ → (P → Cl) → P → Cl} {r t : ℝ}

theorem eq_zero_of_smul (m : z ∈ region P R) (a : IsFn 𝕜 f) (h : ∀ c ∈ 𝕜, c • f ∈ Sec 𝕜 (region P R) 1) : f = 0 := by
  obtain ⟨r, p, l⟩ := exists_pos_mul_lt one_pos (height z)
  rw [mul_comm] at l
  rw [← a.taylor_eq_zero z]; ext α
  have := (a.cauchy (B := 0) l).1 (fun y k => not_lt.1 fun p => ?_) α
  · simpa [p.ne'] using this
  obtain ⟨n, o⟩ := exists_pow_lt_of_lt_one p (inv_lt_one_of_one_lt₀ one_lt_ell)
  have := (h _ (inv_mem (pow_mem (natCast_mem 𝕜 ℓ) n))).2 y (by rwa [mem_region_iff_height, height_eq_of_mem_disc l k, ← mem_region_iff_height])
  rw [Pi.smul_apply, nnnorm_smul, nnnorm_inv, nnnorm_pow, nnnorm_ell] at this
  exact o.not_ge ((inv_mul_le_one₀ (pow_pos (inv_pos.2 ell_pos) n)).1 this)

theorem exists_control (m : z ∈ region P R) (k : 𝕜.Has z) (l : ∀ᶠ i in σ.𝒰, IsLinear 𝕜 (A i))
    (h : ∀ᶠ i in σ.𝒰, ∀ f ∈ Sec 𝕜 (region P R) 1, ∀ z ∈ region P (R + 1), ‖A i f z‖₊ ≤ size t i) :
    ∃ (S : Finset P) (c : ℕ), (∀ y ∈ S, 𝕜.Has y) ∧
      ∀ᶠ i in σ.𝒰, ∀ f, IsFn 𝕜 f → A i f = f → (∀ w, ‖jets J S i f w‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (c * σ.N i)) → f ∈ Sec 𝕜 (region P R) 1 := by
  obtain ⟨S, c, s, q⟩ := exists_points J m k 0 (1 + t)
  refine ⟨S, c, fun y m => (s y m).2, ?_⟩
  filter_upwards [l, h] with i l h f a e j
  have p := ell_pos
  obtain ⟨n, b⟩ : ∃ n : ℕ, ∀ z ∈ region P R, ‖f z‖₊ ≤ ℓ ^ n := ⟨_, a.exists_bound.choose_spec R⟩
  induction n generalizing f with
  | zero => exact ⟨a, by simpa using b⟩
  | succ n ih =>
    have e : A i ((ℓ : Cl) • f) = (ℓ : Cl) • f := by rw [l.smul (natCast_mem 𝕜 ℓ) a, e]
    have o := ih ((ℓ : Cl) • f) ((isFn_const (natCast_mem 𝕜 ℓ)).mul a) e
      (fun w => by simpa using mul_le_of_le_one_of_le (inv_le_one_of_one_le₀ one_lt_ell.le) (j w))
      fun z m => by simpa [inv_mul_le_iff₀ p, pow_succ'] using b z m
    refine ⟨a, fun y m => ((q i f ⟨a, fun y m => ?_⟩ j).2 y m).trans (by simp)⟩
    have : ‖f y‖₊ ≤ ℓ * size t i := by simpa [e, inv_mul_le_iff₀ p] using h _ o y m
    change _ ≤ size _ i
    grw [this, size_add, ← Nat.cast_one (R := ℝ), size_natCast, ← le_self_pow₀ one_lt_ell.le (by simpa using (σ.N_pos i).ne')]

open Classical in
theorem exists_dual (h : IsProjection A r) : ∃ (𝕜 : Coef) (S : Finset P) (D : ∀ i, Finset (S × J.Idx i)) (e : ∀ i, S × J.Idx i → P → Cl),
    Tendsto (fun i => ((D i).card / σ.N i ^ Fintype.card (Var P) : ℝ)) σ.𝒰 (𝓝 r) ∧
    (∀ R, ∃ t, ∀ᶠ i in σ.𝒰, ∀ w, (e i w ∈ Sec 𝕜 (region P R) fun _ => size t i) ∧ A i (e i w) = e i w) ∧
    ∀ᶠ i in σ.𝒰, (∀ w ∉ D i, e i w = 0) ∧ (∀ w, ∀ u ∈ D i, jets J S i (e i w) u = if u = w then 1 else 0) ∧
      ∀ f, IsFn ⊥ f → ∑ w, jets J S i (A i f) w • e i w = A i f := by
  obtain ⟨z⟩ : Nonempty P := denseRange_coord.nonempty
  obtain ⟨R₀, m⟩ := exists_region z
  obtain ⟨𝕜₀, B, _, b, lim, hb⟩ := h.basis
  obtain ⟨𝕜, le, k, ⟨l, -⟩, R₁, u⟩ := ((eventually_ge_atTop 𝕜₀).and ((Coef.eventually_has z).and (h.isOper.eventually.and h.uniform))).exists
  have m := region_mono (le_max_left R₀ R₁) m
  have mono : Sec 𝕜 (region P (R₀ ⊔ R₁)) 1 ≤ Sec 𝕜 (region P R₁) 1 := Sec_mono (region_mono le_sup_right) fun _ _ => le_rfl
  obtain ⟨S, c, s, q⟩ := exists_control J m k l ((u _).choose_spec.mono fun i h f m => h f (mono m))
  have fix : ∀ᶠ i in σ.𝒰, ∀ f ∈ Submodule.span 𝕜.field (.range (b i)), IsFn 𝕜 f ∧ A i f = f := by
    filter_upwards [hb, l] with i hb l f m
    induction m using Submodule.span_induction with
    | mem f m => obtain ⟨u, rfl⟩ := m; exact (hb.2.1 u).imp_left (·.mono le)
    | zero => exact ⟨isFn_const (zero_mem _), l.zero⟩
    | add f g _ _ a b => exact ⟨a.1.add b.1, by rw [l.add a.1 b.1, a.2, b.2]⟩
    | smul c f _ a => exact ⟨(isFn_const c.2).mul a.1, (l.smul c.2 a.1).trans (by rw [a.2]; rfl)⟩
  have inj : ∀ᶠ i in σ.𝒰, ∀ f, IsFn 𝕜 f → A i f = f → jets J S i f = 0 → f = 0 := by
    filter_upwards [q, l] with i q l f a e j
    exact eq_zero_of_smul m a fun c k => q (c • f) ((isFn_const k).mul a) (by rw [l.smul k a, e]) (by simp [j])
  have (i : σ) : ∃ D e, (∀ u, IsFn 𝕜₀ (b i u)) → Pivots (jets J S i) 𝕜 (b i) D e := by
    by_cases a : ∀ u, IsFn 𝕜₀ (b i u)
    · simpa [a] using exists_pivots (jets J S i) fun u w => jet_mem J ((a u).mono le) (s _ w.1.2) i w.2
    · exact ⟨∅, 0, (absurd · a)⟩
  choose D e p using this
  have p := hb.mono fun i h => p i fun u => (h.2.1 u).1
  refine ⟨𝕜, S, D, e, lim.congr' ?_, fun R => ?_, ?_⟩
  · filter_upwards [p, hb, fix, inj] with i p hb fix inj
    rw [p.card_eq ((hb.1.restrict_scalars' 𝕜.field).map (f := (jets J S i).restrictScalars 𝕜.field)
      (Submodule.disjoint_def.2 fun f m => inj f (fix f m).1 (fix f m).2))]
  · obtain ⟨t, u⟩ := u R
    refine ⟨c + t, ?_⟩
    filter_upwards [p, fix, q, u, l] with i p fix q u l w
    obtain ⟨a, o⟩ := fix _ (p.mem w)
    have k := pow_mem (natCast_mem 𝕜 ℓ) (c * σ.N i)
    have o' := l.smul k a
    rw [o] at o'
    refine ⟨⟨a, fun y m => ?_⟩, o⟩
    have := u _ (mono (q (_ • e i w) ((isFn_const k).mul a) o' fun v => by
      simpa using mul_le_of_le_one_right' (show ‖jets J S i (e i w) v‖₊ ≤ 1 from p.norm_le w v))) y m
    simpa [o', size_add, size_natCast, inv_mul_le_iff₀ (pow_pos ell_pos _)] using this
  · filter_upwards [p, hb, fix, inj, l, h.idem] with i p hb fix inj l idem
    refine ⟨p.eq_zero, p.dual, fun f a => ?_⟩
    have a' := l.isFn (a.mono bot_le)
    have o := hb.2.2 _ f a
    obtain ⟨x, y⟩ := fix (∑ w, jets J S i (A i f) w • e i w) (sum_mem fun w _ => Submodule.smul_mem _ (⟨_, jet_mem J a' (s _ w.1.2) i w.2⟩ : 𝕜.field) (p.mem w))
    exact sub_eq_zero.1 (inj _ (x.sub a') (by rw [l.sub x a', y, idem _ f a]) (by rw [map_sub, p.sum_eq _ o, sub_self]))

end SteinbergRankThree.Lam.Dim
