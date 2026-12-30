import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.FilledFibreCovering

noncomputable section

namespace SteinbergForms.Cover.Points

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Set
open Filling hiding pw
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf (Roots Shtuka pw)
open scoped MatrixGroups

variable [Base] [SteinbergRankThree.Datum] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {P : SplitPrime B ℓ} {I O : Type} {𝒰 : Ultrafilter I} {Ω K : Lin}
  [Tensor Ω] [Tensor K] [ValuedField K] {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Roots Cl} {Y : Filled (leafLattice P) V out y} {k : SubField V.K}
  {φ : Y.Pt → SitedFieldEmbedding Ω V.K} {J : Finset ℕ} {ε : ℝ}

theorem analytic_xi {N} (a : Fin N → Mat ℚ_[ℓ]) (Y) : Leaf.Analytic Y (xi a) := by
  have := (Leaf.analytic Y).prod_mem (t := .univ) fun b _ => sub_mem (prod_mem (t := .univ) fun j _ => prod_mem (t := .univ) fun i _ =>
    Leaf.analytic_entry (Y := Y) i j (a b j i)) (one_mem (Leaf.analytic Y))
  simpa only [Finset.prod_fn] using! this

theorem xi_le {N} (a : Fin N → Mat ℚ_[ℓ]) (z : Shtuka Cl n) : ‖xi a z‖₊ ≤ 1 :=
  (nnnorm_prod ..).trans_le (Finset.prod_le_one fun _ _ => NNReal.coe_le_one.1 (Leaf.norm_sub_le' (by simp [Shtuka.mono]) (by simp)))

def torus : Set SL(n, ℚ_[ℓ]) := {t | ∃ d : Fin n → ℚ_[ℓ], (∀ i, ‖d i‖ = 1) ∧ t.1 = .diagonal d}

theorem mem_torus (ne : J.Nonempty) {t} (m : t ∈ level n J) {d} (e : t.1 = .diagonal d) : t ∈ torus := by
  obtain ⟨j, k⟩ := ne
  have l (i) : ‖d i‖₊ ≤ 1 := NNReal.coe_le_one.1 (by simpa [e] using m.1 j k i i)
  exact ⟨d, fun i => congrArg NNReal.toReal ((Finset.prod_eq_one_iff_of_le_one (s := .univ) fun i _ => l i).1 (by simpa [e] using congr(‖$(t.2)‖₊)) i (by simp)), e⟩

theorem torus_le {t} (m : t ∈ torus) : t ∈ level n J := by
  have {t} (m : t ∈ torus) : t ∈ keeps n J := fun j _ i l => by obtain ⟨d, u, e⟩ := m; by_cases h : i = l <;> simp [e, h, u]
  refine ⟨this m, m.elim fun d h => this ⟨_, fun i => ?_, (congrArg _ h.2).trans (Matrix.adjugate_diagonal d)⟩⟩
  simp [h.1]

theorem isCompact_level (ne : J.Nonempty) : IsCompact (level n J : Set SL(n, ℚ_[ℓ])) := ne.elim fun j m =>
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage (isCompact_univ_pi fun i : Fin n => isCompact_univ_pi fun l : Fin n =>
    isCompact_closedBall (0 : ℚ_[ℓ]) (‖step j l‖ / ‖step j i‖))).of_isClosed_subset ((level n J).isClosed_of_isOpen isOpen_level) fun _ h i _ l _ =>
      mem_closedBall_zero_iff.2 ((le_div_iff₀' (by simp)).2 ((norm_mul ..).ge.trans (h.1 j m i l)))

theorem torus_of_twin (ne : J.Nonempty) {z : Pos P} {t} (m : t ∈ level n J) (e : Twin P (flip z) (flip (z.1, z.2 * t))) : t ∈ torus := by
  obtain ⟨a, b, e⟩ := Twin.of_eq (g := z.1) (s := (flip z).2) (s' := (flip (z.1, z.2 * t)).2) e
  rw [← Prod.snd_inv, ← Prod.snd_mul, ← map_inv, ← map_mul, flip_snd, show ((z.1, z.2 * t)⁻¹ * z).2⁻¹ = t by simp] at e
  exact mem_torus ne m (Matrix.transpose_eq_diagonal.1 e)

theorem Tubular.near_mul (h : Tubular Y J) : ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ u in 𝓝 1, ∀ {x w}, Core Y J x → Near Y ε x w → Near Y ε x (w.1, w.2 * u) := by
  filter_upwards [h.eventually_at, self_mem_nhdsWithin] with ε a (p : 0 < ε)
  exact (eventually_gap_smul p).mono fun _ d _ _ c k => ⟨k.1, k.2, (k.3.and (a c k).2).mono fun _ P => by simpa [mul_smul] using d _ (P.2.entry_le h.nonempty) P.1⟩

variable (h : Tubular Y J) (off : ∃ c > 0, ∀ᶠ i in 𝒰, c ≤ ‖Roots.log (Roots.up (y (out i)))‖₊)
include h off

theorem Tubular.exists_xi (j : Fin 2) : ∃ C τ : ℝ, 3 * C < τ ∧ ∀ᶠ ε in 𝓝[>] 0, ∀ R, ∃ (N : ℕ) (a : Fin N → _), ∃ e > 0, ∀ r, 0 ≤ r → r j ∈ Ioc 1 R →
    ∀ᶠ x in (deep Y.toric r).mean.ae, ∀ w, Near Y ε x w → ∀ t ∈ torus,
      ∀ᶠ i in 𝒰, ‖xi a (t • w.2⁻¹ • (Y.pt x i).2)‖₊ ∈ Icc (pw ((r j - τ + C) / e)) (pw ((r j - τ - C) / e)) := by
  obtain ⟨κ, m⟩ := h.nonempty
  obtain ⟨c, c0, off⟩ := off
  obtain ⟨o, o0⟩ := exists_ne (0 : Fin n)
  obtain ⟨C, ξ⟩ := Points.exists_xi (K := Cl) (div_pos (pow_pos Leaf.ell_gt_zero κ) Leaf.ell_gt_zero) (ℓ ^ κ * ℓ) c0 o0 j
  obtain ⟨M, big⟩ := exists_nat_gt (3 * (C + 1) / Y.toric.size j)
  obtain ⟨δ, δ0, ξ⟩ := ξ M
  refine ⟨_, _, (div_lt_iff₀ (Y.toric.size_pos j)).1 big, eventually_of_mem (Ioc_mem_nhdsGT δ0) fun ε l R => ?_⟩
  obtain ⟨N, a, e, e0, ξ⟩ := ξ R
  refine ⟨N, a, e, e0, fun r r0 rR => ?_⟩
  have : Tendsto (fun i => ![1, (Roots.up (y (out i))).size] j) 𝒰 (𝓝 (Y.toric.size j)) := by fin_cases j <;> simp [Y.size_zero, Y.size_one]
  filter_upwards [(deep Y.toric r).ae_le (tendsto_coords Y), ord_deep Y r0] with x co ord w k t ⟨d, u, q⟩
  have S : ∀ᶠ i in 𝒰, ∀ l ≠ 0, coords (Y.pt x i).2 j l ∈ Icc (pw (r j + 1)) (pw (r j - 1)) := by
    simpa only [eventually_all] using fun l (o : l ≠ 0) => (co.2 j l).eventually_mem (Icc_mem_nhds (a := pw (r j + 1)) (b := pw (r j - 1)) (by simp [ord, o]) (by simp [ord, o]))
  filter_upwards [S, k.3, h.kind_base co.1, off, Metric.tendsto_nhds.1 (this.const_mul (M : ℝ)) 1 one_pos,
    near_base co.1 (U := fun o b => ‖b‖ = ‖Roots.up (y o)‖ ∧ ‖Roots.log b‖ = ‖Roots.log (Roots.up (y o))‖) (h.kind.mono fun _ k => eventually_base (k κ m).1)] with i S g b off s E
  obtain ⟨v, p, l⟩ := ξ (w.2⁻¹ • (Y.pt x i).2) (by rw [base_sl_smul]; exact ⟨Ioc_subset_Icc_self (b κ m).size, off.trans E.2.ge⟩) (g.trans_le l.2) _ rR
    (by rwa [coords_smul (b κ m).1]) d u
  rw [base_sl_smul, show (Y.pt x i).2.base.size = (Roots.up (y (out i))).size by simp only [Roots.size, E.1]] at l
  rw [Shtuka.sl_smul _ t, q, p]
  constructor <;> gcongr pw (?_ / e) <;> linarith [abs_le.1 l, abs_lt.1 (Real.dist_eq .. ▸ s)]

theorem Tubular.exists_forms_lattice_le_ball (j : Fin 2) (z : Pos P) : ∃ T, IsOpen T ∧ torus ⊆ T ∧ ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ Z in (𝓝 z.1).smallSets, IsOpen Z → ∀ᶠ ρ in atTop,
    ∃ u ≥ 0, ∃ v > 0, ∃ (N : ℕ) (f : (Fin 2 → Fin n) → _), (∀ p, Y.Integral (poles n J N) (f p)) ∧
      (∀ᶠ x in (ray Y.toric ρ).mean.ae, Core Y J x → ∀ w, Near Y ε x w → ∀ γ ∈ leafLattice P, (γ * w).1 ∈ Z → z.2⁻¹ * (γ * w).2 ∈ T ∩ level n J →
        ∃ p, ball u ≤ (f p x).lattice) ∧
      ∀ᶠ x in (deep Y.toric (Function.update (fun _ => ρ) j (2 * ρ))).mean.ae, Core Y J x → ∀ w, Near Y ε x w →
        (∀ γ ∈ leafLattice P, (γ * w).1 ∈ closure Z → z.2⁻¹ * (γ * w).2 ∉ ↑(level n J) \ T) → ∀ p, (f p x).lattice ≤ ball (2 * (u + v)) := by
  obtain ⟨C, τ, gain, ξ⟩ := h.exists_xi off j
  obtain ⟨δ, ξ, mul, δ0⟩ := (ξ.and (h.near_mul.and self_mem_nhdsWithin)).exists
  obtain ⟨W, mul, op, W1⟩ := eventually_nhds_iff.1 mul
  let T := ⋃ t ∈ torus, (·⁻¹ * t) ⁻¹' W
  refine ⟨T, isOpen_biUnion fun t _ => op.preimage (continuous_inv.mul_const t), fun _ m => mem_biUnion m (by simpa), ?_⟩
  filter_upwards [h.eventually_at, Ioc_mem_nhdsGT δ0] with ε lab εδ
  filter_upwards [h.eventually_forms z.1 z.2] with Z forms o
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop (τ - C)] with ρ ρ1 ρτ
  obtain ⟨_, a, e, e0, ξ⟩ := ξ (2 * ρ)
  replace ξ (t) (m : t ∈ Icc ρ (2 * ρ)) : ∀ᶠ x in (deep Y.toric (Function.update (fun _ => ρ) j t)).mean.ae, Core Y J x → ∀ γ w, Near Y ε x w →
      z.2⁻¹ * (γ * w).2 ∈ T → ∀ᶠ i in 𝒰, ‖xi a (z.2⁻¹ • γ.2 • (Y.pt x i).2)‖₊ ∈ Icc (pw ((t - τ + C) / e)) (pw ((t - τ - C) / e)) :=
    (ξ _ (le_update_iff.2 ⟨show 0 ≤ t by linarith [m.1], fun _ _ => zero_le_one.trans ρ1.le⟩) (by simp [m.2, ρ1.trans_le m.1])).mono fun x ξ core γ w k m => by
      obtain ⟨t, m, u⟩ := mem_iUnion₂.1 m
      simpa [mul_smul] using ξ _ (mul _ u core (k.mono εδ.2)) t m
  obtain ⟨N, N0, big⟩ := ((eventually_ne_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_div_const Leaf.ell_gt_zero).eventually_gt_atTop
    (max ((ρ - τ + C) / e) ((2 * ρ - τ - C) / e)))).exists
  rw [max_lt_iff] at big
  obtain ⟨f, int, val⟩ := forms o N0 (ξ := fun x => xi a (z.2⁻¹ • x))
    (fun Y => by simpa only [xi, Shtuka.sl_smul, Shtuka.mono_smul] using! analytic_xi (a · * z.2⁻¹.1) Y) fun _ => xi_le ..
  refine ⟨(ρ - τ + C) / e, div_nonneg (by linarith) e0.le, (τ - 3 * C) / 2 / e, div_pos (by linarith) e0, N, f, int, ?_, ?_⟩
  · have := ξ ρ ⟨le_rfl, by linarith⟩
    rw [Function.update_eq_self j fun _ => ρ] at this
    filter_upwards [(ray Y.toric ρ).ae_le val, this] with x val ξ core w k γ i m t
    exact (val core _ _ k.1).2 big.1 γ i m (((lab core k).2.and (ξ core γ w k t.1)).mono fun _ h => ⟨by simpa [mul_smul] using h.1.smul t.2, h.2.1⟩)
  filter_upwards [(deep ..).ae_le val, ξ (2 * ρ) ⟨by linarith, le_rfl⟩] with x val ξ core w k o p
  refine ((val core _ _ k.1).1 big.2.le (fun γ i m => ?_) p).trans_eq (congrArg _ (by ring))
  by_cases t : z.2⁻¹ * (γ * w).2 ∈ T
  exacts [(ξ core γ w k t).mono fun _ h _ => h.2, (lab core k).2.mono fun _ a b => (o γ i m ⟨a.mem_level h.big (by simpa [mul_smul] using b), t⟩).elim]

namespace Covering

variable (c : Covering Y k φ)
include c

theorem not_degenerate_near (j : Fin 2) (z : Pos P) : ∃ ε > 0, ∃ N ∈ 𝓝 z, ∀ᶠ ρ : ℝ in atTop, (∃ r : ℕ, ρ = r) →
    (∃ᶠ x in (ray Y.toric ρ).mean.ae, ∃ γ ∈ leafLattice P, ∃ w, Near Y ε x w ∧ γ * w ∈ N) → ¬Degenerate Y.toric φ j := by
  obtain ⟨T, oT, tor, late⟩ := h.exists_forms_lattice_le_ball off j z
  have cpt := ((isCompact_level h.nonempty).diff oT).image (continuous_const_mul z.2)
  obtain ⟨l, m, s, sep⟩ := c.separates (isCompact_singleton (x := z)) ((isCompact_singleton (x := z.1)).prod cpt) (by
    rintro z rfl ⟨_, _⟩ ⟨rfl, t, m, rfl⟩ e; exact m.2 (tor (torus_of_twin h.nonempty m.1 e)))
  obtain ⟨U, u, U', u', fin⟩ := s.not_degenerate (T := Y.toric) (φ := φ) (j := j)
  obtain ⟨ε, ⟨in₁, in₂⟩, late, ε0⟩ := ((sep U u U' u').and (late.and self_mem_nhdsWithin)).exists
  rw [isCompact_singleton.nhdsSet_prod_eq cpt] at in₂
  rw [nhdsSet_singleton] at in₁ in₂
  obtain ⟨Z₀, z₀, late⟩ := eventually_smallSets.1 late
  obtain ⟨Z, ⟨zZ, oZ⟩, sub⟩ := (hasBasis_opens_closure z.1).mem_iff.1 (inter_mem z₀ in₂.curry)
  refine ⟨ε, ε0, _, in₁.and ((oZ.prod ((oT.inter (isOpen_level (J := J))).preimage (continuous_const_mul z.2⁻¹))).mem_nhds
    ⟨zZ, tor ⟨1, by simp⟩, by simp⟩), ?_⟩
  obtain ⟨r₀, near⟩ := eventually_atTop.1 (h.eventually_near ε0)
  filter_upwards [eventually_all.2 fun k => eventually_ge_atTop (r₀ k), eventually_gt_atTop 0, late Z (fun _ m => (sub (subset_closure m)).1) oZ]
    with ρ big ρ0 ⟨a, a0, b, b0, N, f, int, lo, hi⟩ ⟨r, nat⟩ often
  have good (t : ℕ) : c.good ∈ (deep Y.toric (Function.update (fun _ => ρ) j (t * ρ))).mean.ae := by
    simpa only [nat, Function.apply_update fun _ (t : ℕ) => (t : ℝ), Nat.cast_mul] using c.ae (Function.update (fun _ => r) j (t * r))
  obtain ⟨p, hit⟩ : ∃ p, ∃ᶠ x in (ray Y.toric ρ).mean.ae, φ x ∈ U ∧ ball a ≤ (f p x).lattice := frequently_exists.1 <| often.mp <| by
    filter_upwards [lo, near _ big, show c.good ∈ (ray Y.toric ρ).mean.ae from nat ▸ c.ae fun _ => r] with x lo core g ⟨γ, i, w, k, u, m, t⟩
    exact (lo core.1 w k γ i m t).imp fun _ => .intro ((c.shift i g).2 ▸ u _ (k.shift γ) (c.shift i g).1)
  refine fin (r := fun _ => ρ) ρ0 a0 b0 (Fin.forall_fin_two.2 ⟨by dsimp; positivity, by dsimp; positivity⟩) (int p).1 (fun t m => ?_)
    (by simpa only [Function.update_eq_self j fun _ => ρ] using hit) ?_
  · filter_upwards [(deep ..).ae_le (int p).lattice_le, ord_deep Y (r := Function.update (fun _ => ρ) j t)
      (le_update_iff.2 ⟨show 0 ≤ t by rcases m with rfl | rfl | rfl <;> positivity, fun _ _ => ρ0.le⟩)] with x l o
    simpa only [poles, Filling.Divisor.std_apply, Forms.weight, map_sum, Finsupp.linearCombination_single, o, ite_true, smul_zero, Finset.sum_const_zero, neg_zero] using l
  filter_upwards [hi, near _ (le_update_iff.2 ⟨(big j).trans (by linarith), fun k _ => big k⟩), good 2] with x hi ⟨core, w, k⟩ g o
  exact hi core w k (fun γ i m t => o ((c.shift i g).2 ▸ (sub m).2.self_of_nhdsSet _ ⟨_, t, mul_inv_cancel_left ..⟩ _ (k.shift γ) (c.shift i g).1)) p

theorem not_degenerate (j : Fin 2) : ¬Degenerate Y.toric φ j := by
  choose ε p N m e using c.not_degenerate_near h off j
  obtain ⟨Q, q, co⟩ := h.lattice.cocompact
  obtain ⟨t, -, cover⟩ := q.elim_nhds_subcover N fun z _ => m z
  obtain ⟨δ, l, δ0⟩ := (((eventually_all_finset t).2 fun z _ => eventually_mem_set.2 (Ioc_mem_nhdsGT (p z))).and self_mem_nhdsWithin).exists
  obtain ⟨r, near⟩ := eventually_atTop.1 (h.eventually_near δ0)
  obtain ⟨ρ, e, d⟩ := (tendsto_natCast_atTop_atTop.eventually (((eventually_all_finset t).2 fun z _ => e z).and
    (eventually_all.2 fun k => eventually_ge_atTop (r k)))).exists
  intro D
  obtain ⟨x, ⟨-, w, k⟩, o⟩ := ((near _ d).and ((eventually_all_finset t).2 fun z m => not_frequently.1 (e z m ⟨ρ, rfl⟩ · D))).exists
  obtain ⟨γ, q⟩ := co w
  obtain ⟨z, m, u⟩ := mem_iUnion₂.1 (cover q)
  exact o z m ⟨γ, γ.2, w, k.mono (l z m).2, u⟩

end Covering

end SteinbergForms.Cover.Points
