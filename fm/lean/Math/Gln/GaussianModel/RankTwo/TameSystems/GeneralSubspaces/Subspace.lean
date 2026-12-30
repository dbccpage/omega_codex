import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.PolynomialGrowth
import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.ClassMonotonicity
import Gln.GaussianModel.RankTwo.TameSystems.Norm.Main

namespace Maass.General
open GaussianFoundations GaussianFoundations.Galois

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {N A G : Ω.Sub Unit} {X Y Z : Sys Ω} {θ : ℝ}

theorem Fills.covers (f : Fills k θ X N A G) (x : X.Over k F) (n : k N) (g : k G) (w : 0 < exc N A) (e : exc G A = exc N A) :
    Sys.Covers k θ (sys G A * X) (sys N A * X) := fun M m Λ l => by
  obtain ⟨S, P, B, Z, ⟨oN, oA, oG, oP, oB⟩, rfl, z, c, small⟩ := f
  obtain ⟨p, -, v⟩ := Sys.over_sys.1 x
  have a := Sys.unnormalizedHull_mul_mono (k := k) l c (le_refl (A ⊔ B)) M
  have b := Sys.preHull_mul_submodular (k := k) (K := G ⊓ P) (R := Z) l le_rfl (A ⊔ B) M
  grw [← Sys.unnormalised_nonneg (X := sys (G ⊓ P ⊓ Z) _ * M) l, Sys.raw_le_mul_rank (Sys.source_mem_mul (Sys.source_mem_sys.2 z) m.source) l] at b
  have m0 := m.pos
  simp only [sys_mul oN oA oP oB, sys_mul oG oA oP oB, Sys.hull_eq_div, Sys.rank_mul, Sys.rank_sys, excess_inf_sup_of_on_compl₂ oN oA oP oB, excess_inf_sup_of_on_compl₂ oG oA oP oB, e] at b ⊢
  field_simp
  linarith [mul_le_mul_of_nonneg_left small (mul_nonneg l m0.le)]

theorem covers_pow (h : Sys.Covers k θ (Y * X) (Z * X)) (y : Y.Over k F) (z : Z.Over k F) (m : ℕ) : Sys.Covers k (m * θ) (Y ^ m * X) (Z ^ m * X) := by
  induction m with
  | zero => simpa using .refl k X
  | succ m c =>
    have d := h.mul_left (z.pow m)
    rw [mul_left_comm] at d
    convert (c.mul_left y).trans d using 1
    exacts [by simp [add_mul], by rw [pow_succ', mul_assoc], by rw [pow_succ, mul_assoc]]

end Maass.General

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {N A : ∀ n, (Ω n).Sub Unit} {X : ∀ n, Sys (Ω n)} {c : ℝ}
open General

theorem Rational.exists_uncrowded (x : 𝓕.Rational X) (c0 : 0 < c) : ∃ u ≥ 0, 𝓕.HasPolynomialGrowthBound X u c := by
  obtain ⟨u, u0, small⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => (x.tendsto_deg i).eventually_const_le (sub_lt_self _ c0))).exists
  refine ⟨u, u0, fun T t σ Λ Λ' w a p l l' => a.hullIn_le (b := fun _ => t + u + c / σ) T.κ_pos (T.over.mul x.over) p (fun K k => ?_) (by simpa using l) l'
    ((sq_nonneg _).trans l)⟩
  have t0 : 0 < t := by simpa [w] using T.width_pos 0
  have y := T.rational.mul x
  have r := (y.of_share p k).1
  have mem : ∀ᶠ n in 𝓕.𝒰, (K n).rank / ((T.sys * X) n).rank ∈ Set.Icc σ 1 := by
    filter_upwards [k, y.over] with n k y using ⟨(le_div_iff₀ y.pos).2 k.2, div_le_one_of_le₀ k.1.rank_le y.pos.le⟩
  have tu := add_nonneg t0.le u0
  refine ⟨r, fun i => (r.deg_le_upper i tu).trans (add_le_add le_rfl ((le_div_iff₀' p).2 ?_))⟩
  have := y.upper_sub (p.trans_le (𝓕.lim_mem mem).1) (k.mono fun _ h => h.1) (𝓕.tendsto_lim mem) i tu
  grw [T.rational.upper_mul x i t0.le u0, T.even.upper_eq i t0.le, x.upper_le_sub i u0, w, sub_self, max_self] at this
  linarith [small i, mul_le_mul_of_nonneg_right (𝓕.lim_mem mem).1 (r.upper_nonneg i tu)]

theorem Rational.exists_subspace (x : 𝓕.Rational fun n => sys (N n) (A n)) : ∃ U, 𝓕.IsSubsystem N A U 1 ∧
    (∀ᶠ n in 𝓕.𝒰, rk (U n) ≤ 2 * exc (N n) (A n) ∧ exc (U n) (A n) = exc (N n) (A n)) ∧
      ‖𝓕.cls (fun n => sys (U n) (A n)) - 𝓕.cls fun n => sys (N n) (A n)‖ = 0 := by
  choose S o using fun n => Sys.exists_sites (N n) (A n)
  have hosts (j : ℕ) : ∃ m₀ > 0, ∀ m : ℕ, ∃ X, 𝓕.Rational X ∧ (∀ i, 𝓕.deg X i ≤ 1 / (j + 1) * (m₀ + m : ℕ)) ∧
      ∀ᶠ n in 𝓕.𝒰, HasRatioModuloSubsystem (𝓕.const n) (S n) (3 / 2) (1 / (j + 1) / (m₀ + m : ℕ) / 4) (X n) (N n) (A n) := by
    obtain ⟨u, u0, h⟩ := x.exists_uncrowded (c := 1 / (j + 1) ^ 2 / 1280) (by positivity)
    obtain ⟨m₀, h⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_div_const (r := (8 * (j + 1) : ℝ)) (by positivity)).eventually
      (h.eventually_hasRatioModuloSubsystem (s := 3 / 2) x.over u0 (by positivity) (by norm_num) (.of_forall o))))
    refine ⟨m₀, (h _ le_rfl).1, fun m => ?_⟩
    obtain ⟨p, X, r, d, h⟩ := h (m₀ + m) (by simp)
    generalize m₀ + m = m at *
    exact ⟨X, r, fun i => (d i).trans_eq (by field_simp), by convert h using 3; field_simp; norm_num⟩
  choose m₀ pos X r deg host using hosts
  have big (j m) : (1 : ℝ) ≤ (m₀ j + m : ℕ) := Nat.one_le_cast.2 (by have := pos j; omega)
  obtain ⟨U, spec⟩ := exists_diagonal (l := (𝓕.𝒰 : Filter I)) (p := fun (a : ℕ × ℕ) n (U : (Ω n).Sub Unit) =>
    (𝓕.const n U ∧ U ≤ N n ∧ rk U ≤ 2 * exc (N n) (A n) ∧ exc U (A n) = exc (N n) (A n)) ∧
      Fills (𝓕.const n) (1 / (a.1 + 1) / (m₀ a.1 + a.2 : ℕ) / 2) (X a.1 a.2 n) (N n) (A n) U) fun s => by
    obtain rfl | ⟨b, mem⟩ := s.eq_empty_or_nonempty
    · simp
    filter_upwards [x.over, (eventually_all_finset s).2 fun a _ => (host a.1 a.2).and (r a.1 a.2).over] with n x host
    obtain ⟨c, f, w⟩ := Sys.over_sys.1 x
    have h := (𝓕.term n).rich
    obtain ⟨G, ⟨g, l, rG⟩, fills⟩ := exists_fills (α := s) (θ' := fun a => 1 / (a.1.1 + 1) / (m₀ a.1.1 + a.1.2 : ℕ) / 2) h (o n).1 c (o n).2.1 (o n).2.2 w
      (by norm_num) (fun a => by have := big a.1.1 a.1.2; gcongr; norm_num) fun a => (host a a.2).1
    obtain ⟨G', g', l', rG', gen, near⟩ := Fractions.exists_exact h c ((𝓕.term n).rich.swaps_iff_le_exchangeable.1 (𝓕.term n).swaps f) g l
    refine ⟨G ⊔ G', fun a m => ⟨⟨Class.sup _ g g', sup_le l l', ?_, (excess_mono₃ (sup_le l l') le_rfl).antisymm (gen ▸ excess_mono₃ le_sup_right le_rfl)⟩, ?_⟩⟩
    · have := ((fills ⟨b, mem⟩).mono (θ' := 1 / 1 / 1 / 2) (by gcongr; exacts [by simp, big ..])).le_excess_of_fills (host b mem).2.pos
      rw [exc] at near
      linarith
    · simpa only [add_zero] using (fills ⟨a, m⟩).move (δ := 0) h (host a m).2.source c l g (Class.sup _ g g') (by simp [excess_eq_zero₂.2 (le_sup_left : G ≤ G ⊔ G')])
  have base := (spec 0).mono fun _ h => h.1
  have u : 𝓕.IsSubsystem N A U 1 := ⟨base.mono fun _ h => h.1, base.mono fun _ h => h.2.1,
    x.over.isSubsystem.share.congr' (base.mono fun _ h => by simp only [h.2.2.2])⟩
  have y := u.rational x one_pos
  refine ⟨U, u, base.mono fun _ h => h.2.2, (NumLe.of_le ((u.incl x.over).cls_le y.over x)).antisymm (Order.IsCoveredByLineBundle.numLe (fun ε e => ?_) x y)⟩
  obtain ⟨j, lt⟩ := exists_nat_one_div_lt e
  filter_upwards [eventually_ge_atTop (m₀ j)] with m l
  obtain ⟨m, rfl⟩ := exists_add_of_le l
  refine ⟨X j m, r j m, fun i => (deg j m i).trans (by gcongr), ?_⟩
  filter_upwards [spec (j, m), x.over, y.over, (r j m).over] with n ⟨⟨g, _, _, gen⟩, f⟩ x y r
  have ⟨c, _, w⟩ := Sys.over_sys.1 x
  refine ((covers_pow (f.covers r c g w gen) y x _).trans (Sys.covers_mul (𝓕.term n).rich (x.pow _) r)).mono ?_
  rw [← mul_div_assoc, mul_div_cancel₀ _ (one_pos.trans_le (big j m)).ne']
  linarith

theorem Rational.exists_bounded (x : 𝓕.Rational X) :
    ∃ U, 𝓕.Rational U ∧ 𝓕.Incl U X ∧ (∀ᶠ n in 𝓕.𝒰, (U n).size ≤ 2 * (U n).rank) ∧ ‖𝓕.cls U - 𝓕.cls X‖ = 0 := by
  obtain ⟨N, A, rfl⟩ : ∃ N A : ∀ n, (Ω n).Sub Unit, X = fun n => sys (N n) (A n) := ⟨_, _, funext fun n => (X n).sys_source.symm⟩
  obtain ⟨U, u, r, e⟩ := x.exists_subspace
  exact ⟨_, u.rational x one_pos, u.incl x.over, r.mono fun _ h => by simpa [h.2] using h.1, e⟩

end
end Maass.Varieties
