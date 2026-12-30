import Gln.Reciprocity.LocalLanglands.EulerFactors.InertiaInvariants

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory.InertiaInvariants₂
open WeilDeligneTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)

def Counts (x : Pt) (μ : (GQ → ℂ) → ℕ) : Prop := ∃ Ok : (GQ → ℂ) → Prop,
  (∀ (a : BoundedIrreducibleWeilCharacter x.k x.P) z, Ok (a.1 * nrm x.k x.P z) ∧
    μ (a.1 * nrm x.k x.P z) = if IsUnramifiedIrreducible a ∧ (x.q : ℂ) ^ z = a.1 (Phi x.k x.P) then 1 else 0) ∧
  ∀ {α : Type} (f : α → GQ → ℂ), (∀ c, Ok (f c)) → ∀ M : Multiset α, Ok (M.map f).sum ∧ μ (M.map f).sum = (M.map fun c => μ (f c)).sum

theorem fac (sg : St_seg) {x : Pt} {μ} (hμ : Counts x μ) (φ : Par x) (b : Multiset (ℂ × ℕ)) (h0 : ∀ a ∈ φ, a.2 = 0) (hb : ∀ y ∈ b, ‖y.1‖ = 1)
    (h : ∀ s, μ (chP x φ * (WeilDeligneTheory.triv x.W * nrm x.k x.P s)) = segmentPointCount x.q b s) (s : ℂ) :
    euler x.q b s = ParameterLFactorInv φ s ∧ conj (euler x.q b (conj s)) = ParameterLFactorInv (dualP φ) s := by
  obtain ⟨Ok, one, sum⟩ := hμ
  have e : b = (φ.filter fun a => IsUnramifiedIrreducible a.1.1).map fun a => (a.1.1.1 (Phi x.k x.P), a.1.2) := by
    refine (sg x.q b q_gt hb).2.2.2.1 _ (fun y hy => ?_) (funext fun s => ?_)
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
      exact (Multiset.mem_filter.1 ha).2.norm weil x
    have e1 : chP x φ * (WeilDeligneTheory.triv x.W * nrm x.k x.P s) = (φ.map fun a => ((Finset.range (a.1.2 + 1)).val.map fun i : ℕ =>
        a.1.1.1 * nrm x.k x.P (-((i : ℂ) - (a.1.2 : ℂ) / 2) + s)).sum).sum := by
      rw [chP, ← Multiset.sum_map_mul_right]
      refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
      rw [mul_triv, WeilDeligneTheory.seg, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← nrm_add weil, h0 a ha]
      congr 2
      push_cast; ring
    rw [← h, e1, segmentPointCount, Multiset.map_map, sum_filter]
    refine (sum _ (fun a => ?_) φ).2.trans (congrArg _ (Multiset.map_congr rfl fun a _ => ?_))
    · refine (sum _ (fun i => ?_) _).1
      exact (one _ _).1
    refine (sum _ (fun i => ?_) _).2.trans ?_
    · exact (one _ _).1
    simp only [fun z => (one a.1.1 z).2, pow_iff, neg_neg, Function.comp]
    by_cases u : IsUnramifiedIrreducible a.1.1
    · simp only [u, true_and, if_true]
      exact (Finset.card_filter _ _).symm
    · simp [u]
  rw [e, euler, euler, Multiset.map_map, Multiset.map_map, prod_filter, prod_filter, map_multiset_prod, Multiset.map_map,
    ParameterLFactorInv, ParameterLFactorInv, dualP, Multiset.map_map]
  refine ⟨congrArg _ (Multiset.map_congr rfl fun a ha => ?_), congrArg _ (Multiset.map_congr rfl fun a ha => ?_)⟩
  · simp [locOf, h0 a ha]
  · have d := E.unr_dual a.1
    show _ = if IsUnramifiedIrreducible ((locOf x).dual a.1).1 then
      1 - ((locOf x).dual a.1).1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + (-a.2 : ℝ) + (a.1.2 : ℂ) / 2)) else 1
    by_cases u : IsUnramifiedIrreducible a.1.1
    · rw [if_pos (d.1.2 u), d.2 u, h0 a ha, inv_eq_conj (u.norm weil x)]
      have : (x.q : ℂ) ^ (-(s + (a.1.2 : ℂ) / 2)) = conj ((x.q : ℂ) ^ (-(conj s + (a.1.2 : ℂ) / 2))) := by
        have := cpow_conj (x.q : ℂ) (-(conj s + (a.1.2 : ℂ) / 2)) (by rw [natCast_arg]; exact Real.pi_pos.ne)
        simpa only [map_neg, map_add, map_div₀, conj_conj, map_natCast, map_ofNat] using this
      simp only [Function.comp, if_pos u, map_sub, map_mul, map_one, ofReal_natCast, neg_zero, ofReal_zero, add_zero, this]
    · rw [if_neg fun h => u (d.1.1 h)]
      simp [u]

theorem factor (ci : St_circle) (sg : St_seg) {D : Datum} (W : WeilFacts D) {k : Fld} [NumberField k] {ε : k →+* Qb} {v : RamanujanSelberg.Pl k} (hq : 1 < RamanujanSelberg.q v)
    (br : ∀ p x (hP : (D.prime p x).IsMaximal) σ m, D.Weil ε v p x σ m ↔ v = (ptP k inferInstance _ hP).v ∧ σ ∈ WW k (D.prime p x) ∧ deg k (D.prime p x) σ = m)
    {n} {ρ : D.Z → LocalLanglandsTheory.Mat n} {b} (hρ : D.IsRep ε ρ) (hb : D.Factor ε ρ v b) :
    (∀ a : Multiset ℂ, 0 ∉ a → D.Unr ε ρ v a → b = a.map fun z => (z, 0)) ∧
    ∀ p x (hP : (D.prime p x).IsMaximal) (M : Multiset (BoundedIrreducibleWeilCharacter k (D.prime p x) × ℤ)), v = (ptP k inferInstance _ hP).v →
      (∀ σ ∈ WW k (D.prime p x), ∀ c t, Diag c t → (ρ (D.loc p x σ c)).trace = (M.map fun a => a.1.1 σ * t ^ a.2).sum) →
      ∀ μ, Counts (ptP k inferInstance _ hP) μ → ∀ s, μ ((M.map fun a => a.1.1 * nrm k (D.prime p x) ((a.2 : ℂ) / 2)).sum *
        (WeilDeligneTheory.triv (WW k (D.prime p x)) * nrm k (D.prime p x) s)) = segmentPointCount (RamanujanSelberg.q v) b s := by
  have key : ∀ p x (hP : (D.prime p x).IsMaximal), v = (ptP k inferInstance _ hP).v → ∀ (ι : Type) [Finite ι] (N₀ : ι → Fld),
      (∀ i, FiniteDimensional ℚ (N₀ i)) → ∃ (N : Fld) (T : Type) (_ : Fintype T) (r : T → GQ), (Gal N).Normal ∧ (∀ i, Gal N ≤ Gal (N₀ i)) ∧
        Reps (LocalInertiaGroup k (D.prime p x)) (Gal N) r ∧ ∀ (j : ℕ) (t : ℂ), ‖t‖ = 1 → ∃ σ ∈ WW k (D.prime p x), ∃ c, Diag c t ∧
          deg k (D.prime p x) σ = -(j + 1 : ℕ) ∧ ∀ z : ℂ, ∑ τ, (ρ (D.loc p x (σ * r τ) c)).trace = Fintype.card T * z →
            z = (b.map fun y => y.1 ^ (j + 1) * ∑ i ∈ Finset.range (y.2 + 1), t ^ i * conj t ^ (y.2 - i)).sum := by
    intro p x hP hv ι _ N₀ h0
    obtain ⟨N₁, a1, a2⟩ := W.smooth k ε n ρ p x hρ
    obtain ⟨N, hN, hn, hle⟩ := exists_big (fun i : Option ι => i.elim N₁ N₀) (by rintro (_ | a); exacts [a1, h0 _])
    have := gal_fi hN
    obtain ⟨T, _, r, hr⟩ := exists_reps (LocalInertiaGroup k (D.prime p x)) (Gal N) inferInstance
    refine ⟨N, T, inferInstance, r, hn, fun i => hle (some i), hr, fun j t ht => ?_⟩
    obtain ⟨c, hc⟩ := (ci.1 t).1 ht
    have ph := weil.phi (ptP k inferInstance _ hP)
    have hm : Phi k (D.prime p x) ^ ((j + 1 : ℕ) : ℤ) ∈ WW k (D.prime p x) := zpow_mem ph.1 _
    have hd : deg k (D.prime p x) (Phi k (D.prime p x) ^ ((j + 1 : ℕ) : ℤ)) = -(j + 1 : ℕ) :=
      (weil_deg_zpow₃ weil (ptP k inferInstance _ hP) ph.1 _).trans (by rw [ph.2.1]; ring)
    refine ⟨_, hm, c, hc, hd, fun z hz => mean W hρ hb (fun τ => ?_) (fun u hu hu' => a2 u ⟨0, 0, rfl, fun y => ?_⟩ (hle none hu'))
      hr ((br p x hP _ _).2 ⟨hv, hm, hd⟩) hc hz⟩
    · rw [br p x hP]
      exact ⟨fun h => ⟨hv, (weil.le (ptP k inferInstance _ hP)).1 h, (weil.ker (ptP k inferInstance _ hP) τ ((weil.le (ptP k inferInstance _ hP)).1 h)).1.2 h⟩,
        fun h => (weil.ker (ptP k inferInstance _ hP) τ h.2.1).1.1 h.2.2⟩
    · simp only [pow_zero, pow_one]
      exact hu.1 y
  refine ⟨fun a ha hu => ?_, fun p x hP M hv hM μ hμ s => ?_⟩
  · obtain ⟨p, x, σ₀, h₀⟩ := W.ex k ε v 0
    have hP := (W.max p x).1
    have hv := ((br p x hP _ _).1 h₀).1
    obtain ⟨N, T, _, r, -, -, hr, h⟩ := key p x hP hv Empty Empty.elim fun i => i.elim
    have := ((sg _ b hq hb.1).2.2.2.2 (a.map fun z => (z, 0)) (fun y hy => ?_) fun j t ht => ?_).2 fun y hy => ?_
    · rw [this, Multiset.map_map]; rfl
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
      exact fun e => ha (e ▸ hz)
    · obtain ⟨σ, hσ, c, hc, hd, h⟩ := h j t ht
      refine h _ ?_
      have : ∀ τ, (ρ (D.loc p x (σ * r τ) c)).trace = (a.map (· ^ (j + 1))).sum := fun τ => by
        have m := (weil.le (ptP k inferInstance _ hP)).1 (hr.mem τ)
        refine hu p x _ (j + 1) c ((br p x hP _ _).2 ⟨hv, mul_mem hσ m, ?_⟩)
        refine (weil.mul (ptP k inferInstance _ hP) σ hσ _ m).trans ?_
        rw [(weil.ker (ptP k inferInstance _ hP) _ m).1.2 (hr.mem τ), add_zero]
        exact hd
      simp [this]
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
      rfl
  · have hq' : RamanujanSelberg.q v = (ptP k inferInstance _ hP).q := by
      rw [hv]; exact congrArg (Nat.cast : ℕ → ℝ) (weil.phi (ptP k inferInstance _ hP)).2.2.2.symm
    obtain ⟨Ok, one, sum⟩ := hμ
    choose N₀ k1 k2 using fun a : BoundedIrreducibleWeilCharacter (ptP k inferInstance _ hP).k (ptP k inferInstance _ hP).P => a.avg weil
    obtain ⟨N, T, _, r, hn, hle, hr, h⟩ := key p x hP hv M.toFinset (fun a => N₀ a.1.1) fun a => k1 _
    have := ((sg _ b hq hb.1).2.2.2.2 ((M.filter fun a => IsUnramifiedIrreducible a.1).map fun a => (a.1.1 (Phi k (D.prime p x)), a.2))
      (fun y hy => ?_) fun j t ht => ?_).1 s
    · have e1 : (M.map fun a => a.1.1 * nrm k (D.prime p x) ((a.2 : ℂ) / 2)).sum * (WeilDeligneTheory.triv (WW k (D.prime p x)) * nrm k (D.prime p x) s) =
          (M.map fun a => a.1.1 * nrm k (D.prime p x) ((a.2 : ℂ) / 2 + s)).sum := by
        rw [← Multiset.sum_map_mul_right]
        refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
        exact (mul_triv (x := ptP k inferInstance _ hP) a.1 _ _).trans (congrArg _ (nrm_add weil (ptP k inferInstance _ hP) _ _).symm)
      rw [this, e1, hq']
      refine (sum _ (fun a => ?_) M).2.trans ?_
      · exact (one a.1 _).1
      rw [Multiset.filter_map, Multiset.card_map, Multiset.filter_filter, ← Multiset.countP_eq_card_filter]
      clear this e1 h hle hM
      induction M using Multiset.induction_on with
      | empty => simp
      | cons a M ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.countP_cons, add_comm]
        congr 1
        refine (one a.1 _).2.trans (if_congr ?_ rfl rfl)
        rw [pow_iff, ← neg_div]
        exact and_comm
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
      exact norm_ne_zero_iff.1 ((IsUnramifiedIrreducible.norm weil (ptP k inferInstance _ hP) (Multiset.mem_filter.1 ha).2).trans_ne one_ne_zero)
    · obtain ⟨σ, hσ, c, hc, hd, h⟩ := h j t ht
      refine h _ ?_
      have : ∀ τ, (ρ (D.loc p x (σ * r τ) c)).trace = (M.map fun a => a.1.1 (σ * r τ) * t ^ a.2).sum := fun τ =>
        hM _ (mul_mem hσ ((weil.le (ptP k inferInstance _ hP)).1 (hr.mem τ))) c t hc
      simp only [this]
      rw [← Multiset.sum_map_sum, Multiset.map_map, sum_filter, ← Multiset.sum_map_mul_left]
      refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
      rw [← Finset.sum_mul, (k2 a.1 N hn (hle ⟨a, Multiset.mem_toFinset.2 ha⟩)).2 T r hr σ hσ]
      by_cases u : IsUnramifiedIrreducible a.1
      · have e := IsUnramifiedIrreducible.val weil (ptP k inferInstance _ hP) u hσ
        rw [show deg (ptP k inferInstance _ hP).k (ptP k inferInstance _ hP).P σ = _ from hd, neg_neg, zpow_natCast] at e
        rw [if_pos u, if_pos u, e, mul_assoc]; rfl
      · simp [u]

end LocalLanglandsTheory.InertiaInvariants₂
