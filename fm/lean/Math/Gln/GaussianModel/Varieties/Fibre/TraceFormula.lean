import Gln.GaussianModel.Varieties.WeilCohomology.Main
import Gln.GaussianModel.Varieties.PointCounts.FrobeniusFixedPoints

noncomputable section

namespace GaussianVarieties.Fibre
open Filter CategoryTheory Weil Weil.Super Setting Ground GaussianFoundations.Integers

instance instFactPrimeValNat_gaussianModel_2 (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

variable [Ground]

theorem cyc_real (X : Factor) (z : Z) {m} (σ : Equiv.Perm (Fin m)) : letI x := Young.cyc (fun n => H.str ((acts.act (W := obj X) z).toLinearMap ^ n)) σ; x.re = x := by
  have (n : ℕ) : starRingEnd ℂ (H.str ((acts.act (W := obj X) z).toLinearMap ^ n)) = H.str ((acts.act (W := obj X) z).toLinearMap ^ n) :=
    conj_trace (H.conj.comp H.par.toLinearMap) (Function.bijective_iff_has_inverse.2 ⟨H.conj, fun _ => by simp [H.conj_conj], fun _ => by simp [H.par_conj, H.conj_conj]⟩) fun x => by
      have := Function.Commute.iterate_left (f := acts.act (W := obj X) z) (g := fun x => H.conj (H.par x)) (acts.act_conj z) n x
      simp [Module.End.coe_pow, this, H.par_conj]
  exact Complex.conj_eq_iff_re.1 (by simp only [Young.map_cyc, this])

theorem onH_eq {z : Z} {q : ℝ} (e : modulus z = q) (h : germs.IsSymmetry (gal z) q (actOp z)) (c) (W : Obj) : (symmetry h c).onH (X := W) = acts.act z := by subst e; rfl

set_option maxHeartbeats 500000 in
theorem trace_formula (X : Factor) {m : ℕ} (pos : 0 < m) (c : Equiv.Perm (Fin m) → ℝ) {b : (PrimePlace L × Z) × ℕ → ℝ}
    (h : ∀ (W : Obj) (x y : Fin m → (W ⟶ obj X)) (ℓ : Module.Dual ℂ ((super germs).A W)),
      (fun q => ℓ (immanant (H.kernel (acts.act (W := obj X) (q.1.2 ^ q.2)).toLinearMap).even c x y)) =O[Ground.frobenius ×ˢ 𝓟 (.Ioi 0)] b) :
    (fun q => ∑ σ, c σ • (((twisted (K := AlgebraicClosure (ZMod q.1.1.1)) (P := X) (q.1.1.1.1 ^ q.2) σ).ncard : ℂ) -
      Young.cyc (fun n => H.str ((acts.act (W := obj X) (q.1.2 ^ q.2)).toLinearMap ^ n)) σ)) =o[Ground.frobenius ×ˢ 𝓟 (.Ioi 0)] b := .of_bound fun ε l => by_contra fun bad => by
  classical
  have := NeZero.of_pos pos
  obtain ⟨S⟩ := nonempty_scalars X m
  obtain ⟨s, count, spans⟩ := Generic.exists_special (P := X) (m := m) germs ((curve.blocks false).var S.A) ((X.power m).var S.A)
  let B := Module.finBasis ℂ (Module.Dual ℂ ((super germs).A (Generic.square X m)))
  choose C bound using fun i => (h _ (CartesianMonoidalCategory.snd .. ≫ proj X ·) (CartesianMonoidalCategory.fst .. ≫ proj X ·) (B i)).bound
  have : Countable Qbar := Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qbar).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨T, all⟩ := exists_seq_tendsto (atTop : Filter (Finset Qbar))
  have large {P : ℕ → Prop} (h : ∀ᶠ p in atTop, P p) : ∀ᶠ x in Ground.frobenius, P x.1.1 :=
    Integral.ae_frobenius (P := fun p _ => P p) (((Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).eventually h).mono (by simp +contextual))
  have order := Integral.ae_frobenius <| .of_forall fun p => (Pascal.ae_vanishes p).mp <|
    (Integral.ae_order (x := fun i => (p.1 ^ τ.N i : ℕ)) (by simpa using RankTwoForms.Planes.Adm.pow p.1 (n := τ.N) ⟨1, by simp⟩)).mono fun _ => Function.comp
  obtain ⟨x, hx, ⟨f⟩⟩ := Integral.exists_finite_family S.A S.pos count fun t => ((not_eventually.1 bad).and_eventually <| (eventually_all.2 bound).and <|
    (((congruent_frobenius (T t)).and (order.and (mem_inf_of_right (mem_principal_self _)))).and (large ((eventually_ge_atTop t).and (eventually_residue S.A S.pos)))).prod_mk (mem_principal_self _)).filter_mono (prod_mono le_rfl le_top)
  obtain ⟨t, small⟩ := ((trace_of_finite ((curve.blocks false).var S.A) (f.good (((X.power m).var S.A).prod ((X.power m).var S.A)) Sum.isLeft Generic.moving S.suits)
    (fun _ => acts.const _) (c ·⁻¹) S.general (spans _ _ (Integral.subset_tame s)) Nat.hyperfilter_le_atTop (p := (x · |>.1.1.1)) (j := (x · |>.2)) (β := (b <| x ·))
    ((tendsto_atTop_mono (hx · |>.2.2.1.2.1) tendsto_id).mono_left Nat.hyperfilter_le_atTop)
    (fun s fin => ((all.mono_left Nat.hyperfilter_le_atTop).eventually_ge_atTop fin.toFinset).mono fun t sub => by
      obtain ⟨-, -, ⟨⟨⟨O, acts, raise⟩, order, eq, -⟩, -, field⟩, pos⟩ := hx t
      exact isFinite_place _ _ _ (ne_of_gt pos) (Nat.cast_injective (R := ℝ) (by rw [← f.modulus, map_pow, eq, Nat.cast_pow])) (field _) order acts fun a m => (raise a (sub (fin.mem_toFinset.2 m)) _).2) fun ℓ => by
      rw [← B.sum_repr ℓ]
      simp only [LinearMap.sum_apply]
      exact .fun_sum fun i _ => .const_mul_left (.of_bound (C i) (.of_forall fun t => by simpa only [inv_inv, onH_eq (f.modulus t)] using! (hx t).2.1 i)) _).bound l).exists
  simp only [onH_eq (f.modulus t)] at small
  refine (hx t).1 (le_of_eq_of_le ?_ small)
  rw [← Complex.norm_real]; push_cast
  refine congrArg _ (Fintype.sum_equiv (.inv _) _ _ fun σ => ?_)
  have count := Count.ncard_twisted (X := X) (K := AlgebraicClosure (ZMod (x t).1.1.1)) (m := m) (x t).1.1.1 (ne_of_gt (hx t).2.2.2)
  exact congr(c σ * ($((count σ).trans (.trans (by simp [Young.cyc_eq]) (count σ⁻¹).symm)) - $(Eq.trans (by simp [Young.cyc_eq]) (cyc_real X ((x t).1.2 ^ (x t).2) σ⁻¹).symm)))

end GaussianVarieties.Fibre
