import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions
import Gln.Reciprocity.LocalLanglands.FunctionalEquations.PeriodicDivisors

open NumberField Filter Complex
open scoped Classical
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction LocalLanglandsCorrespondence
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob satI SphI twI)

namespace Div
def dd {k : Fld} [NumberField k] (A : Isob k) (b : AutomorphicTensorProduct.Pl k → Multiset (ℂ × ℕ)) (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : ℤ :=
  ((NN A v s : ℤ) - NN A v (s - 1)) - ((segmentPointCount (RamanujanSelberg.q v) (b v) s : ℤ) - segmentPointCount (RamanujanSelberg.q v) (b v) (s - 1))

theorem per_dd_of_q_eq_prime_pow (seg : St_seg) (chars : St_chars) (br : St_bridge) (loc : St_local) (K : CompatibilityPrerequisites) {k : Fld} [NumberField k] {A : Isob k} (hA : AutomorphicTensorProduct.Unit A)
    {b : AutomorphicTensorProduct.Pl k → Multiset (ℂ × ℕ)} (hb : ∀ v, ∀ y ∈ b v, ‖y.1‖ = 1) (v : AutomorphicTensorProduct.Pl k) {p f : ℕ} (hp : p.Prime) (hf : 0 < f) (e : RamanujanSelberg.q v = p ^ f) :
    Per p (dd A b v) :=
  periodic_difference_sub_difference hp ((((loc chars br K k).2 A hA).2 v).2.2.2.1 p f hp hf e)
    ((seg _ _ (e ▸ one_lt_pow₀ (by exact_mod_cast hp.one_lt) hf.ne') (hb v)).2.2.1 p f hp hf e)

theorem q_pow {k : Fld} [NumberField k] {v : AutomorphicTensorProduct.Pl k} {p f : ℕ} (e : Ideal.absNorm v.asIdeal = p ^ f) : RamanujanSelberg.q v = p ^ f := by
  rw [RamanujanSelberg.q, e]; push_cast; rfl

theorem one_lt_q {k : Fld} [NumberField k] (v : AutomorphicTensorProduct.Pl k) : 1 < RamanujanSelberg.q v := by
  obtain ⟨p, f, hp, hf, e, -⟩ := place v
  exact q_pow e ▸ one_lt_pow₀ (by exact_mod_cast hp.one_lt) hf.ne'

theorem q_pt (x : Pt) : x.q = Ideal.absNorm x.v.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← x.ov]; rfl

theorem nu_fin (x : Pt) {p f : ℕ} (hp : p.Prime) (e : Ideal.absNorm x.v.asIdeal = p ^ f) (r : ℚ) :
    IsOfFinOrder (nu x (2 * Real.pi * I / Real.log p * r)) := by
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨r.den, r.pos, ?_⟩
  ext a
  rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, WeilDeligneTheory.E.coe_normQuasicharacter, q_pt, e, root hp]
  rfl

theorem shift (x : Pt) (h : ∀ z, chQ x (nu x z) = WeilDeligneTheory.triv x.W * nrm x.k x.P z) {θ : GQ → ℂ} {z : ℂ}
    (hθ : ∀ g ∈ x.W, θ g = (({(RamanujanSelberg.q x.v : ℂ) ^ (-z)} : Multiset ℂ).map (· ^ (-deg x.k x.P g))).sum) (s : ℂ) :
    θ * chQ x (nu x s) = chQ x (nu x (s + z)) := by
  funext g
  rw [h, h]
  by_cases m : g ∈ x.W
  · have q0 : (x.q : ℂ) ≠ 0 := by
      rw [q_pt]; exact norm_ne x.v
    have hq : (RamanujanSelberg.q x.v : ℂ) = (x.q : ℂ) := by rw [q_pt, RamanujanSelberg.q]; simp
    simp only [Pi.mul_apply, hθ g m, Multiset.map_singleton, Multiset.sum_singleton, hq, nrm, mul_add]
    rw [cpow_add _ _ q0, ← cpow_int_mul]
    push_cast
    rw [neg_mul_neg]
    ring
  · simp [WeilDeligneTheory.triv, subgroupExtendByZero₃, m]
end Div
open LocalLanglandsTheory.Div

theorem s_div : St_div := by
  intro seg sep gam arch chars br loc K cmp k _ A b μ T C η Λ hA ht hE
  obtain ⟨d, B, hd, hB⟩ := gam.1 μ
  obtain ⟨d', B', hd', hB'⟩ := gam.1 (shifts A)
  obtain ⟨-, e0, -, hre, -⟩ := (arch gam K k).2 A
  obtain ⟨cof, L⟩ := (loc chars br K k).2 A hA
  choose pr f hp hf hq hm using fun v : AutomorphicTensorProduct.Pl k => LocalLanglandsTheory.Div.place v
  have C0 : (C : ℂ) ≠ 0 := by exact_mod_cast hE.1.2.1.ne'
  have η0 : η ≠ 0 := fun c => by simpa [c] using hE.1.2.2.1
  have key : ∀ S : Finset (AutomorphicTensorProduct.Pl k), (∀ v ∉ S, localEpsilonFactor A v = 1 ∧ SphI A v) →
      (fun s => d' s - d s) = 0 ∧ ∀ p s, ∑ v ∈ S.filter (fun v => pr v = p), dd A b v s = 0 := fun S hS => by
    refine LocalLanglandsTheory.Div.split sep S pr (dd A b) _ (max B B') (fun v => ⟨hp v, per_dd_of_q_eq_prime_pow seg chars br loc K hA hE.2.2.1 v (hp v) (hf v) (q_pow (hq v))⟩)
      (fun s m => ?_) fun s => ?_
    · by_cases c : d s = 0
      · exact (hB' s fun c' => m (by simp [c, c'])).trans (le_max_right _ _)
      · exact (hB s c).trans (le_max_left _ _)
    · have l := div_mul (div_mul (div_unit (f := fun s => η * (C : ℂ) ^ (1 / 2 - s))
          ((Differentiable.const_cpow (by fun_prop) (Or.inl C0)).const_mul η)
          fun s => mul_ne_zero η0 fun c => C0 ((cpow_eq_zero_iff _ _).1 c).1) hd)
        (div_prod S fun v => (seg _ _ (one_lt_q v) (hE.2.2.1 v)).1)
      have r := div_mul (div_mul (div_unit (f := fun _ => epsInf A) (by fun_prop) fun _ => e0) hd') (div_prod S fun v => (L v).2.1)
      have := div_eq l r (cmp k A b μ T C η Λ hA ht hE S hS).order s
      simp only [dd]
      rw [Finset.sum_sub_distrib]
      linarith
  have cof' : {v | ¬ (localEpsilonFactor A v = 1 ∧ SphI A v)}.Finite := cof
  refine ⟨?_, fun p S pp hS s => ?_⟩
  · have h := (key cof'.toFinset fun v hv => by simpa using hv).1
    have e : d' = d := funext fun s => sub_eq_zero.1 (congrFun h s)
    exact gam.2.1 μ _ d hE.1.1 (hre ht) hd (e ▸ hd')
  · have h := (key (S ∪ cof'.toFinset) fun v hv => by
      by_contra c
      exact hv (Finset.mem_union_right _ (cof'.mem_toFinset.2 c))).2 p s
    have e : (S ∪ cof'.toFinset).filter (fun v => pr v = p) = S := by
      ext v
      rw [Finset.mem_filter, ← hm v p pp, ← hS, Finset.mem_union]
      tauto
    rw [e] at h
    exact h

theorem deligneSerreDivisorComparison_holds : DeligneSerreDivisorComparison := by
  intro seg sep chars br loc K div F hF k _ A i s hA
  have L := hF k
  obtain ⟨c1, -, c3, c4⟩ := chars K
  obtain ⟨b, μ, T, C, η, Λ, hE, hb⟩ := L.eqn A hA
  obtain ⟨p, -, hp, -, -, hm⟩ := LocalLanglandsTheory.Div.place (K := k) (F.pt k i).v
  obtain ⟨S, hS⟩ := LocalLanglandsTheory.Div.places (K := k) hp
  have pw : ∀ v ∈ S, ∃ f, 0 < f ∧ Ideal.absNorm v.asIdeal = p ^ f := fun v hv => by
    obtain ⟨l, f, -, hf, e, h⟩ := LocalLanglandsTheory.Div.place v
    exact ⟨f, hf, (h p hp).1 ((hS v).1 hv) ▸ e⟩
  have z := sep.2.1 p _ S (dd A b) hp (fun v hv => let ⟨f, hf, e⟩ := pw v hv; per_dd_of_q_eq_prime_pow seg chars br loc K hA hE.2.2.1 v hp hf (q_pow e))
    (fun r t => by
      obtain ⟨ξ, hξ, -, hl⟩ := c3 k S (fun w => nu _ (2 * Real.pi * I / Real.log p * r w))
        fun w hw => let ⟨f, _, e⟩ := pw w hw; ⟨nu_cont _, nu_fin (ptV k w) hp e _⟩
      obtain ⟨u1, u2, -, wt, -, hv⟩ := c1 k ξ A hξ hA
      obtain ⟨b', μ', T', C', η', Λ', hE', hb'⟩ := L.eqn _ u2
      rw [← (div k _ b' μ' T' C' η' Λ' u2 (L.temperedAtInfinity _ u2) hE').2 p S hp hS t]
      refine Finset.sum_congr rfl fun v m => ?_
      have n : ∀ y, NN (twI ξ A) v y = NN A v (y + 2 * Real.pi * I / Real.log p * r v) := fun y => by
        rw [NN, (hv v).1, hl v m, twistDualCount_map_twist_nu, NN]
      have g : ∀ y, segmentPointCount (RamanujanSelberg.q v) (b' v) y = segmentPointCount (RamanujanSelberg.q v) (b v) (y + 2 * Real.pi * I / Real.log p * r v) := fun y => by
        obtain ⟨h1, h2⟩ := (hv v).2.2.2.2 _ (hl v m)
        obtain ⟨j, hj⟩ := F.onto _ (ptV k v).max
        obtain rfl : (F.pt k j).v = v := IsDedekindDomain.HeightOneSpectrum.ext (by
          rw [← (F.pt k j).ov]; exact (congrArg (Ideal.under (𝓞 k)) hj).trans (ptV k v).ov)
        rw [← hb j _ _ rfl, ← hb' j _ _ rfl, (L.ten A _ hA u1).2 _ j u2 wt, mul_assoc,
          LocalLanglandsTheory.Div.shift (F.pt k j) (c4 _).2 (fun g hg => by rw [L.sph _ j u1 h1 g hg, h2]; rfl)]
      simp only [dd, n, g, add_sub_right_comm])
    (F.pt k i).v ((hS _).2 ((hm p hp).2 rfl))
  obtain ⟨B, hB⟩ := (((loc chars br K k).2 A hA).2 (F.pt k i).v).2.2.1
  obtain ⟨B', hB'⟩ := (seg _ _ (one_lt_q (k := k) (F.pt k i).v) (hE.2.2.1 (F.pt k i).v)).2.1
  have w := sep.2.2 (fun y => (NN A (F.pt k i).v y : ℤ) - segmentPointCount (RamanujanSelberg.q (F := k) (F.pt k i).v) (b (F.pt k i).v) y) (max B B')
    (fun y => by have := congrFun z y; simp only [dd, Pi.zero_apply] at this; linarith)
    (fun y m => by
      by_cases c : NN A (F.pt k i).v y = 0
      · exact (hB' y fun c' => m (by simp [c, c'])).trans (le_max_right _ _)
      · exact (hB y c).trans (le_max_left _ _))
  rw [hb i _ _ rfl]
  exact_mod_cast sub_eq_zero.1 (congrFun w s)

end LocalLanglandsTheory
