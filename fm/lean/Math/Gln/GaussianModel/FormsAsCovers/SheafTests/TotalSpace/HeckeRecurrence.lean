import Gln.GaussianModel.FormsAsCovers.SheafTests.TotalSpace.SpecialFibre
import Gln.GaussianModel.FormsAsCovers.Period.Shtukas

namespace FormsAsCovers.Tests.Box
open Grand Global NumberField Filter Space FormsAsCovers.Tests.Cusp Real Sheaves Hecke
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph band step)
open FormsAsCovers.Period (total total_lift)

variable {n N : ℕ} {P : Type} [Divisors P] {Ω : Set P} [HasField n] (G : Good n N) {x : P → Pair n} {Z Z' : P → ℝ}

variable (Ω x Z Z') in
structure Over : Prop where
  div : Z ∈ (total P).Div
  div' : Z' ∈ (total P).Div
  nonneg : 0 ≤ Z
  nonneg' : 0 ≤ Z'
  eq : Z ∘ Subtype.val = G.Z Ω fun p => (x p).chain
  eq' : Z' ∘ Subtype.val = G.Z' Ω fun p => (x p).chain
  inside {p : P} : 0 < Z p → p ∈ Ω

namespace Over
variable {G} (o : Over Ω G x Z Z')
include o

theorem special : (Z ⊓ Z') ∘ Subtype.val = G.S Ω fun p => (x p).chain := congr($(o.eq) ⊓ $(o.eq'))

theorem flatOn {u : P → ℝ} (f : (space Ω).FlatOn {p | 0 < G.S Ω (fun p => (x p).chain) p} (u ∘ Subtype.val)) : (total P).FlatOn {p | 0 < (Z ⊓ Z') p} u := by
  obtain ⟨⟨_, ⟨v, a, rfl⟩, e⟩, _, ⟨w, b, rfl⟩, e'⟩ := o.special ▸ f
  exact ⟨⟨v, a, fun p s => @e ⟨p, o.inside (lt_inf_iff.1 s).1⟩ s⟩, w, b, fun p s => @e' ⟨p, o.inside (lt_inf_iff.1 s).1⟩ s⟩

variable [IsPrincipalIdealRing (𝓞 (Fld n))] (h : Places Ω (fun p => (x p).chain) fun p => graph (x p).det)
include h

theorem legs : Legs (total P) Z Z' := ⟨o.div, o.div', o.nonneg, o.nonneg',
  o.flatOn (o.eq ▸ ⟨⟨_, (G.flat h).1.1, fun _ _ => rfl⟩, _, (G.flat h).1.2, fun _ _ => rfl⟩), o.flatOn (o.eq' ▸ G.flatOn h)⟩

variable [NeZero n] [FormsAsCovers.Graph.IsGauss (Fld n)] [Subsingleton (InfinitePlace (Fld n))] (dets : Graph.IsChains fun p => (x p).det)
  [NeZero N] (K : Charts Ω (fun p => (x p).chain) (fun p => graph (x p).det) N) {σ : ℝ}
include dets

local notation "𝐒" => Good.S Ω (fun p => Pair.chain (x p)) G

omit [NeZero N] in
theorem exists_linked (σ) : ∃ B ∈ (total P).Div, 0 ≤ B ∧ B ∘ Subtype.val = G.linked Ω x σ ∧ (total P).FlatOn {p | 0 < (Z ⊓ Z') p} B := by
  obtain ⟨B, d, e⟩ := total_lift _ (G.linked_div h dets σ)
  replace e : (B ⊔ 0) ∘ Subtype.val = G.linked Ω x σ := congr($e ⊔ 0).trans (sup_eq_left.2 (G.linked_nonneg σ))
  obtain ⟨u, v, a, c, b⟩ := dets.flatOn_finite_band contDiff_link (hasCompactSupport_link (σ := σ) G.le_step)
  have fin {p} (s : 0 < 𝐒 p) := let ⟨_, k⟩ := (G.progression h s).support; Graph.isFinite_of_graph (x p).det_fixed ((k _).2 ⟨0, rfl⟩)
  exact ⟨_, sup_div d (zero_mem _), le_sup_right, e,
    o.flatOn (e ▸ ⟨⟨_, ⟨u, a, rfl⟩, fun _ s => (b _ (fin s)).1⟩, _, ⟨v, c, rfl⟩, fun _ s => neg_eq_iff_eq_neg.2 (b _ (fin s)).2⟩)⟩

theorem recurrence {f : Lattices n N → ℝ} (w : IsWeight f) (s : ∀ {z}, f z ≠ 0 → |spot z - σ| ≤ 1 / 4) :
    ∀ᶠ T in (total P).rich ×ˢ (space Ω).rich, ∀ ⦃ρ a χ⦄, Local Subtype.val T.1 T.2 (Z ⊓ Z') ρ → T.2.HasAngles 𝐒 → T.2.IsTest (T.2.LiesOn 𝐒) a χ →
      ∀ M, G.combination K T.2 f χ (ρ (T.1.cone Z' (T.1.cone Z M))) = 0 := by
  choose B dB pB eB fB using fun j : Fin (frank n + 1) => o.exists_linked h dets (σ + j * step G.v)
  obtain ⟨dZ, dZ', pZ, pZ', -⟩ := id o
  obtain ⟨C, pC, eq⟩ : ∃ C : ℝ, 1 ≤ C ∧ ∀ j p, C * Z' p < Z p → B j p = Z' p := ((eventually_ge_atTop 1).and <| eventually_all.2 fun j : Fin (frank n + 1) =>
    (eventually_ge_atTop (exp (σ + j * step G.v - step G.v / 2))⁻¹).mono fun C l p lt => by
      replace lt := (inv_mul_lt_iff₀ (exp_pos _)).1 ((mul_le_mul_of_nonneg_right l (pZ' p)).trans_lt lt)
      lift p to Ω using o.inside (pos_of_mul_pos_right ((pZ' p).trans_lt lt) (exp_nonneg _))
      have := G.linked_eq h (σ := σ + j * step G.v) (p := p)
      rw [← eB, ← o.eq, ← o.eq'] at this
      exact this lt).exists
  have inf := eventually_all.2 fun j => (Set.toFinite {B j, Z'}).eventually_all.2 fun V v => (Set.toFinite {Z ⊓ C • Z', Z - Z ⊓ C • Z'}).eventually_all.2 fun D d =>
    eventually_div (Y := total P) (u := V ⊓ D) (by have := dB j; obtain rfl | rfl := v <;> obtain rfl | rfl := d <;> divisor)
  have l := o.legs h
  filter_upwards [(Good.decompose (G.fibre h) K w s fun j : Fin (frank n + 1) => G.linked_div h dets (σ + j * step G.v)).prod_inr _, l.flats.prod_inl _,
    (eventually_div (inf_div dZ (Submodule.smul_mem _ C dZ'))).prod_inl _, (eventually_all.2 fun j => Flat.eventually (inf_div dZ dZ') (dB j) (fB j)).prod_inl _,
    (eventually_all.2 fun j => eventually_div (sup_div (dB j) dZ')).prod_inl _, (eventually_div (inf_div dZ dZ')).prod_inl _, inf.prod_inl _]
  rintro ⟨T, T'⟩ dec ⟨z, z'⟩ dD fl sup dS inf ρ a χ loc an t M
  have m : T.Meet (Z ⊓ Z') Z Z' := .of 1 ⟨z.div, pZ⟩ ⟨z'.div, pZ'⟩ dS zero_le_one (by simp)
  let F := T.doubleCones (Z ⊓ Z') M
  refine abs_nonpos_iff.1 (le_of_forall_gt fun η p => ?_)
  obtain ⟨ε, p, lt⟩ := exists_pos_mul_lt p (T'.mass (ρ (F.cone Z Z')))
  obtain ⟨δ, δ', ⟨_, t₁⟩, t₂, s₁, s₂, b⟩ := dec an a χ t ε p
  obtain ⟨_, -, comp⟩ := loc.isTest
  replace s₂ (j) := s₂ j j (G.linked_under h (σ + j * step G.v))
  simp only [← eB] at s₂
  rw [← o.special] at t₁ t₂ s₁ s₂ b
  rw [← o.eq] at s₁ s₂
  rw [← o.eq'] at s₁
  have e (j) : δ' j (ρ _) = 0 := F.eq_zero_of_linked (comp (t₂ j).choose_spec) rfl pZ pZ' (pB j) z z' (fl j) pC dD (sup j) (inf j) (eq j) (loc.slight ⟨z.div, pZ⟩ (s₂ j))
  have e' : δ (ρ _) = 0 := F.eq_zero (comp t₁) (loc.slight ⟨z'.div, pZ'⟩ s₁) z' m m
  replace b := b _ (loc.liesOn (F.liesOn m) (F.liesOn m))
  simp only [e, e', Finset.sum_const_zero, add_zero, sub_zero, mul_comm ε] at b
  exact b.trans_lt lt

open Polynomial in
theorem recurs {φ α} (t : IsTame N φ) (hα : RamanujanBound.Statement.HasSatake G.v φ α) {ψ : ℝ → ℂ} (l : LocallyLipschitz ψ) (s : ψ.support ⊆ Metric.closedBall σ (1 / 4)) :
    ∃ g : ℝ[X], g ≠ 0 ∧ ∀ᶠ T in (total P).rich ×ˢ (space Ω).rich, ∀ ⦃ρ a χ⦄, Local Subtype.val T.1 T.2 (Z ⊓ Z') ρ → T.2.HasAngles 𝐒 →
      T.2.IsTest (T.2.LiesOn 𝐒) a χ → ∀ M (j : ℤ), ∑ e ∈ g.support,
        g.coeff e * K.net.test T.2 (weight N φ fun s => ψ (s + (j + e : ℤ) * step G.v)) 𝐒 χ (ρ (T.1.cone Z' (T.1.cone Z M))) = 0 := by
  let f (a : ℂ) (j : ℤ) := weight N φ fun s => a * ψ (s + j * step G.v)
  have near {a j u} (z : a * ψ (u + (j : ℤ) * step G.v) ≠ 0) : |u - (σ - j * step G.v)| ≤ 1 / 4 := by
    rw [sub_sub_eq_add_sub]; exact s (right_ne_zero_of_mul z)
  have w (a j) : IsWeight (f a j) := t.isWeight ((show ContDiff ℝ 1 fun z : ℂ => a * z by fun_prop).locallyLipschitz.comp (l.comp (LocallyLipschitz.id.add (.const _))))
    (.of_support_subset_isCompact (isCompact_closedBall (σ - j * step G.v) (1 / 4)) fun _ => near)
  have sp (a j) {z} (k : f a j z ≠ 0) : |spot z - (σ - j * step G.v)| ≤ 1 / 4 := near (a := a) fun z => k (by simp only [f, weight, z]; simp)
  let v (e : Fin (frank n + 1)) := RamanujanBound.heckeValue G.v.asIdeal.absNorm α e
  have moves (a) (j : ℤ) (e : Fin (frank n + 1)) : hecke G.v e (f a (j + frank n)) = f (a * v e) (j + (e.rev : ℕ)) := by
    simp only [f, hecke_weight G.not_mem t hα, Fin.val_rev, Nat.add_sub_add_right, Nat.cast_sub e.is_le, Graph.step, v]
    congr 1; ext u; push_cast; ring_nf
  let q : ℂ[X] := ∑ e : Fin (frank n + 1), monomial e.rev (G.coeff e * v e)
  have ne : q ≠ 0 := fun z => by
    have := congr(coeff $z (0 : Fin (frank n + 1)).rev)
    simp only [q, finsetSum_coeff, coeff_monomial, Fin.val_inj, Fin.rev_inj] at this
    simp [v, Good.coeff, RamanujanBound.heckeValue, RamanujanBound.esym] at this
  obtain ⟨g, ne, r, e⟩ := exists_dvd_map_of_isAlgebraic (R := ℝ) ne
  obtain ⟨_, _, b⟩ := K.net_bounded
  have lin (a : ℂ) (j : ℤ) : ∀ᶠ T in (space Ω).rich, ∀ ⦃c χ M⦄, T.IsTest (T.LiesOn 𝐒) c χ → T.LiesOn 𝐒 M →
      K.net.test T (f a j) 𝐒 χ M = (a * ⟨K.net.test T (f 1 j) 𝐒 χ M, -K.net.test T (f .I j) 𝐒 χ M⟩).re := by
    obtain ⟨_, adm⟩ := (G.fibre h).admits K (σ - j * step G.v)
    have r (a) := (w a j).rapid K (Z := {z | |spot z - (σ - j * step G.v)| ≤ 1 / 4}) fun _ => sp a j
    filter_upwards [K.net.linear b adm (G.fibre h).convexOn (r 1) (r .I) a.re a.im] with T e c χ M k m
    convert e c χ k M m using 2
    · ext z; simp [f, weight]; ring
    · simp
  refine ⟨g, ne, ?_⟩
  have all (a : ℂ) := (eventually_countable_forall.2 fun j => o.recurrence h dets K (w a j) (sp a j)).and
    ((eventually_countable_forall.2 fun j : _ × ℤ => lin (a * v j.1) j.2).prod_inr (total P).rich)
  filter_upwards [all 1, all .I, (o.legs h).liesOn.prod_inl _] with T one two on ρ a χ loc an test M j
  replace on := o.special ▸ loc.liesOn (on M) (on M)
  have h₁ (j : ℤ) := one.1 (j + frank n) loc an test M
  have h₂ (j : ℤ) := two.1 (j + frank n) loc an test M
  generalize ρ _ = M at on h₁ h₂ ⊢
  obtain ⟨u, hu⟩ : ∃ u : ℤ → ℂ, ∀ j, ⟨K.net.test T.2 (f 1 j) 𝐒 χ M, -K.net.test T.2 (f .I j) 𝐒 χ M⟩ = u j := ⟨_, fun _ => rfl⟩
  simp only [Good.combination, moves, fun e j => one.2 (e, j) test on, fun e j => two.2 (e, j) test on, hu] at h₁ h₂
  let A : Module.End ℂ (ℤ → ℂ) := LinearMap.funLeft ℂ ℂ (· + 1)
  have pow (k : ℕ) (u j) : (A ^ k) u j = u (j + k) := by
    induction k generalizing u with
    | zero => simp
    | succ k ih => rw [pow_succ, Module.End.mul_apply, ih]; simp [A, add_assoc]
  have zero : aeval A q u = 0 := funext fun j => by
    have : aeval A q u j = ∑ e : Fin (frank n + 1), G.coeff e * (v e * u (j + (e.rev : ℕ))) := by
      simp only [q, map_sum, LinearMap.sum_apply, Finset.sum_apply, aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, Pi.smul_apply, pow, smul_eq_mul, mul_assoc]
    rw [this]
    apply Complex.ext
    · simpa only [Complex.re_sum, Complex.re_ofReal_mul, one_mul, Pi.zero_apply, Complex.zero_re] using h₁ j
    · simpa only [Complex.im_sum, Complex.im_ofReal_mul, mul_assoc, Complex.I_mul_re, mul_neg, Finset.sum_neg_distrib, neg_eq_zero, Pi.zero_apply, Complex.zero_im] using h₂ j
  have : aeval A (g.map (algebraMap ℝ ℂ)) u = 0 := by rw [e, mul_comm, map_mul, Module.End.mul_apply, zero, map_zero]
  rw [aeval_def, eval₂_map, eval₂_eq_sum] at this
  simpa [Polynomial.sum, pow, ← hu, f] using congr(($this j).re)

end Over
end FormsAsCovers.Tests.Box
