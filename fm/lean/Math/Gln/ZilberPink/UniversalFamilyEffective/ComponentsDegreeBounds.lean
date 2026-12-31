import Gln.ZilberPink.UniversalFamilyEffective.Words
import Gln.ZilberPink.SiegelEffective.UniformBounds.ConeIdealTree

set_option autoImplicit false
noncomputable section
namespace UniversalFamilyEffective.A
open SiegelZilberPink MvPolynomial SiegelEffective SiegelEffective.U.ConeIdealTreeStatement

section
variable {K : Type} [Field K] [Algebra K ℂ] {σ : Type} [Fintype σ]
theorem scale {P : MvPolynomial σ K} {k : ℕ} (h : P.IsHomogeneous k) (t : ℂ) (x : σ → ℂ) :
    aeval (t • x) P = t ^ k * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = k := by
    rw [← h (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]; ring
theorem mem_pow {S : Set ℂ} {x : σ → ℂ} (hx : ∀ i, x i ∈ S) {P : MvPolynomial σ K} {e : ℕ} (h : P.totalDegree ≤ e) :
    aeval x P ∈ Submodule.span K (insert 1 S) ^ e := by
  have h1 : (1 : ℂ) ∈ Submodule.span K (insert 1 S) := Submodule.subset_span (.inl rfl)
  rw [aeval_def, eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h2 : ∑ i, d i ≤ e := by
    have := (le_totalDegree hd).trans h
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h2
  clear h h2
  rw [pow_add, ← mul_one (∏ i, _), ← Finset.prod_pow_eq_pow_sum]
  refine Submodule.mul_mem_mul ?_ (by simpa using Submodule.pow_mem_pow _ h1 n)
  classical
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => simpa using Submodule.one_le.1 le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.subset_span (.inr (hx a))) _) ih
theorem cons_eval {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) (y : ℂ) (x : Fin n → ℂ) :
    aeval (Fin.cons y x : Fin (n + 1) → ℂ) P = (finSuccEquiv K n P).eval₂ (aeval x : MvPolynomial (Fin n) K →ₐ[K] ℂ) y := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]
theorem coeff_deg {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) (k : ℕ) :
    ((finSuccEquiv K n P).coeff k).totalDegree ≤ P.totalDegree := by
  by_cases h : (finSuccEquiv K n P).coeff k = 0
  · simp [h]
  · exact (Nat.le_add_right _ k).trans (totalDegree_coeff_finSuccEquiv_add_le P k h)
end

theorem lift {σ : Type} (K : Subfield ℂ) {P : MvPolynomial σ ℂ} {k : ℕ} (h : ∀ m, P.coeff m ∈ K) (hk : P.IsHomogeneous k) :
    ∃ P' : MvPolynomial σ K, P'.IsHomogeneous k ∧ (P' = 0 → P = 0) ∧ ∀ x : σ → ℂ, aeval x P' = eval x P := by
  classical
  have e : map (algebraMap K ℂ) (∑ m ∈ P.support, monomial m (⟨P.coeff m, h m⟩ : K)) = P := by
    rw [map_sum]; conv_rhs => rw [P.as_sum]
    exact Finset.sum_congr rfl fun m _ => map_monomial _ _ _
  refine ⟨_, IsHomogeneous.of_map (algebraMap K ℂ).injective (e.symm ▸ hk), fun h0 => by rw [← e, h0, map_zero], fun x => ?_⟩
  rw [aeval_def, ← eval_map, e]


variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}
def kk (n : ℕ) : ℕ := 2 ^ ((n + 5) * (n + 1)) * (n + 1) ^ 2
theorem thirtyTwo_mul_sq_le_kk (n : ℕ) : 32 * (n + 1) ^ 2 ≤ kk n :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (show 5 ≤ _ by nlinarith))
omit [Fintype κ] in
theorem DegF.mono {w ω ω' : ℕ} {W : Set A} (h : DegF θ w ω W) (l : ω ≤ ω') : DegF θ w ω' W := fun c =>
  let ⟨P, a, ⟨⟨k, b, d⟩, e⟩, f⟩ := h c; ⟨P, a, ⟨⟨k, b.trans l, d⟩, e⟩, f⟩
omit [Fintype κ] in
theorem cut_mono {ω ω' : ℕ} {W : Set A} (h : IsCutOutByForms Y θ Set.univ ω W) (l : ω ≤ ω') : IsCutOutByForms Y θ Set.univ ω' W :=
  let ⟨𝒢, a, b⟩ := h; ⟨𝒢, fun P hP => let ⟨⟨k, c, d⟩, e⟩ := a P hP; ⟨⟨k, c.trans l, d⟩, e⟩, b⟩
omit [Fintype κ] in
theorem cut_inter {ω : ℕ} {W W' : Set A} (h : IsCutOutByForms Y θ Set.univ ω W) (h' : IsCutOutByForms Y θ Set.univ ω W') :
    IsCutOutByForms Y θ Set.univ ω (W ∩ W') := by
  obtain ⟨𝒢, a, rfl⟩ := h
  obtain ⟨𝒢', b, rfl⟩ := h'
  exact ⟨𝒢 ∪ 𝒢', fun P hP => hP.elim (a P) (b P), Set.ext fun τ =>
    ⟨fun h => ⟨h.1.1, fun P hP => hP.elim (h.1.2 P) (h.2.2 P)⟩,
      fun h => ⟨⟨h.1, fun P hP => h.2 P (.inl hP)⟩, h.1, fun P hP => h.2 P (.inr hP)⟩⟩⟩

theorem aeval_eq_zero_of_isHomogeneous (fx : SiegelBackgroundResults) (mo : F.Model Y θ 𝒯) {W : Set A} (hW : F.Subvariety Y (F.fm θ) W) {ω : ℕ}
    (hω : Fintype.card κ + 2 ≤ ω) (hd : DegF θ (F.dim Y (F.fm θ) W) ω W) {y : κ → ℂ} (y0 : y ≠ 0)
    (h : ∀ P, Form Set.univ (ω ^ kk (Fintype.card κ)) P → (∀ τ ∈ W, eval (θ τ) P = 0) → aeval y P = 0)
    {f : MvPolynomial κ ℂ} {d : ℕ} (hf : f.IsHomogeneous d) (f1 : ∀ τ ∈ W, eval (θ τ) f = 0) : aeval y f = 0 := by
  classical
  obtain ⟨τ₀, h₀⟩ := hW.2.1
  have sub : W ⊆ Y := by obtain ⟨T, -, e⟩ := hW.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (mo.ne τ₀ (sub h₀))
  obtain ⟨pr, hz, -⟩ := ((fx.fK2 _ _ _ _ _ mo).2 c₀).1 W hW ⟨τ₀, h₀, hc⟩
  have dm' : F.dim Y (F.fm θ) W = _ := (fx.fKR _ _ _ _ _ mo).2 W c₀ hW ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, a2, -⟩ := fx.fK1 _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 dm'.le
  rw [← dm'] at a2
  have mem : ∀ P, (∀ τ ∈ W, θ τ c₀ ≠ 0 → aeval (F.rat θ c₀ τ) P = 0) → P ∈ F.aff θ c₀ W :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  have f0 := mem_aff hf c₀ f1
  generalize F.aff θ c₀ W = 𝔭 at pr hz hj mem f0
  generalize F.dim Y (F.fm θ) W = w at j hj a2 hd
  have ev : ∀ P, aeval (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) P = 0 ↔ P ∈ 𝔭 := fun P => by
    rw [← comp_aeval_apply, aeval_X_left_apply]; exact Ideal.Quotient.eq_zero_iff_mem
  refine by_contra fun fy => ?_
  let e : Fin (w + 2) ≃ Option (Option (Fin w)) := (_root_.finSuccEquiv _).trans (_root_.finSuccEquiv w).optionCongr
  obtain ⟨n, n1, f', b1, b2, b3⟩ := SiegelEffective.X.cut_alg (k := ℂ) (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) (fun o => o.elim c₀ j)
    (Ideal.Quotient.eq.2 (mem _ fun τ _ a => by simp [F.rat, a]))
    (fun P a => hj P ((ev _).1 (by rw [aeval_rename]; exact a))) (b := ω) (by omega)
    (fun a => by
      obtain ⟨P, p2, ⟨⟨m, m1, m2⟩, -⟩, p4⟩ := hd fun i => (e i).elim a fun o => o.elim c₀ j
      refine ⟨m, m1, rename e P,
        (map_ne_zero_iff _ (rename_injective _ e.injective)).2 p2, m2.rename_isHomogeneous, ?_⟩
      have := (ev _).2 (mem (rename (fun i => (e i).elim a fun o => o.elim c₀ j) P) fun τ a1 _ => by
        have := SiegelEffective.X.hom_scale m2 (θ τ c₀)⁻¹ (θ τ ∘ fun i => (e i).elim a fun o => o.elim c₀ j)
        rw [show aeval (θ τ ∘ _) P = 0 from p4 τ a1, mul_zero] at this
        rw [aeval_rename, ← this]; congr 2; ext i; exact div_eq_inv_mul _ _)
      rw [aeval_rename] at this ⊢
      exact this) y0 hf ((ev f).2 f0) fy

  refine b3 (h f' ⟨⟨n, n1.trans ?_, b1⟩, fun _ => trivial⟩ fun τ hτ => (hz.ge hτ).2 f' ((ev f').1 b2) n b1)
  have k := thirtyTwo_mul_sq_le_kk (Fintype.card κ)
  generalize Fintype.card κ = N at *
  have h5 : (w + 1 + 1) * ((w + 1 + 1) * 1) * (N * ω) + 1 ≤ ω ^ 5 :=
    calc _ ≤ ω * (ω * 1) * (ω * ω) + 1 := by gcongr <;> omega
      _ ≤ ω ^ 4 * 2 := by have := Nat.pow_pos (n := 4) (show 0 < ω by omega); nlinarith
      _ ≤ ω ^ 4 * ω := by gcongr; omega
  calc _ ≤ ω * (ω ^ N * (ω ^ 5) ^ (N + 1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left h5 _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (by omega))))
    _ = ω ^ (6 * (N + 1)) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem cutOut_of_degree_bound (fx : SiegelBackgroundResults) (mo : F.Model Y θ 𝒯) {W : Set A} (hW : F.Subvariety Y (F.fm θ) W) {ω : ℕ}
    (hω : Fintype.card κ + 2 ≤ ω) (hd : DegF θ (F.dim Y (F.fm θ) W) ω W) : IsCutOutByForms Y θ Set.univ (ω ^ kk (Fintype.card κ)) W := by
  obtain ⟨T, t1, t2⟩ := hW.1
  refine ⟨{P | Form Set.univ (ω ^ kk (Fintype.card κ)) P ∧ ∀ τ ∈ W, eval (θ τ) P = 0}, fun P h => h.1,
    Set.Subset.antisymm (fun τ h => ⟨(t2.le h).1, fun P p => p.2 τ h⟩) fun τ h => t2.ge ⟨h.1, fun f hf => ?_⟩⟩
  obtain ⟨k, P, a, -, rfl⟩ := t1 hf
  exact aeval_eq_zero_of_isHomogeneous fx mo hW hω hd (mo.ne τ h.1) (fun Q b c => h.2 Q ⟨b, c⟩) a fun σ s => (t2.le s).2 _ hf

theorem equations_of_degree_bound (fx : SiegelBackgroundResults) (mo : F.Model Y θ 𝒯) (hW : F.Subvariety Y (F.fm θ) Y) {ω : ℕ} (hω : Fintype.card κ + 2 ≤ ω)
    (hd : DegF θ (F.dim Y (F.fm θ) Y) ω Y) : HasConeEquationsOfDegreeLe Y θ 𝒯 (ω ^ kk (Fintype.card κ)) := fun c₀ => by
  refine ⟨insert (X c₀ - 1) {P | Form Set.univ (ω ^ kk (Fintype.card κ)) P ∧ ∀ τ ∈ Y, eval (θ τ) P = 0}, ?_,
    fun T hT x a b => ?_⟩
  · rintro f (rfl | ⟨⟨⟨k, k1, k2⟩, -⟩, h⟩)
    · refine ⟨(totalDegree_sub _ _).trans (by simpa using Nat.one_le_pow (kk (Fintype.card κ)) ω (by omega)), ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩
      simp [F.rat, hτ.2]
    · exact ⟨k2.totalDegree_le.trans k1, mem_aff k2 c₀ h⟩
  · have x1 : x c₀ = 1 := by simpa [sub_eq_zero] using a _ (.inl rfl)
    have x0 : x ≠ 0 := fun h => by simp [h] at x1
    obtain ⟨τ, hτ, s, -, rfl⟩ := mo.image x x0 ⟨T, hT, b⟩ fun k P p1 p2 =>
      aeval_eq_zero_of_isHomogeneous fx mo hW hω hd x0 (fun Q b c => a Q (.inr ⟨b, c⟩)) p1 p2
    have h0 : θ τ c₀ ≠ 0 := fun h => by simp [h] at x1
    refine ⟨τ, hτ, h0, _root_.funext fun c => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul] at x1 ⊢
    rw [F.rat, div_eq_iff h0]; linear_combination (-θ τ c) * x1

abbrev IsSubvarietyComponent (Y : Set A) (θ : A → κ → ℂ) (V W : Set A) : Prop := Maximal (fun W => F.Subvariety Y (F.fm θ) W ∧ W ⊆ V) W

theorem compF (fx : SiegelBackgroundResults) (hM : F.Model Y θ 𝒯) {b δ : ℕ} (hE : HasConeEquationsOfDegreeLe Y θ 𝒯 b) (hb : b + 1 ≤ δ) (hn : Fintype.card κ + 2 ≤ δ)
    {V : Set A} (hV : IsCutOutByForms Y θ Set.univ δ V) : {W | IsSubvarietyComponent Y θ V W}.ncard ≤ δ ^ kk (Fintype.card κ) ∧
      ∀ W, IsSubvarietyComponent Y θ V W → DegF θ (F.dim Y (F.fm θ) W) (δ ^ kk (Fintype.card κ)) W := by
  obtain ⟨𝒢, g1, hV⟩ := hV
  have e := Fintype.equivFin κ
  generalize Fintype.card κ = n at e hn ⊢
  have sY : ∀ W, IsSubvarietyComponent Y θ V W → W ⊆ Y := fun W h τ t => (hV.le (h.1.2 t)).1
  choose! q q1 q2 q3 using fun W (h : IsSubvarietyComponent Y θ V W) => cone fx hM e h.1.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ d → 1 ≤ d → (∀ W, IsSubvarietyComponent Y θ V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ d ∧ (∀ F ∈ Fs, ModularEffective.IsNonzeroPolynomialOn ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) d
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | IsSubvarietyComponent Y θ V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 a4 =>
    ⟨{G}, (Finset.card_singleton G).trans_le a3, fun F hF => by
      rw [Finset.mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, Finset.subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, Finset.mem_singleton_self G, a4 W h l⟩⟩
  obtain ⟨-, t2, t3⟩ := ModularEffective.tree_holds (ModularEffective.fork_holds ModularEffective.rel_holds ModularEffective.lift_holds) n δ ⊤ (fun x => x)
    (q '' {W | IsSubvarietyComponent Y θ V W}) (by omega) (by omega) monotone_id (fun _ => le_rfl) (Set.forall_mem_image.2 q1)
    fun d p hd hp hR => by
      by_cases ex : ∃ W, IsSubvarietyComponent Y θ V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (Finset.notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W, h, l⟩ := ex
      obtain ⟨τ, hτ⟩ := h.1.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, -⟩ := node fx hM hE (show b + 1 ≤ d by omega) e hp hR hτ (sY _ h hτ) l.le (q3 _ h)
      · exact one G a1 a2 (by omega) fun W h l => a3 _ W (sY W h) (q2 W h) (q3 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · have c1 : W ⊆ V' := sub_of v1.1 h.1.1.1 fun Q k a b => (q3 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        have c2 : V' ⊆ W := h.2 ⟨v1, fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => by
          obtain ⟨⟨k, -, k2⟩, -⟩ := g1 P a
          exact (v2 P k k2).1 (c P a) σ s⟩⟩ c1
        exact absurd (le_of (q2 W h) (q3 W h) (c1.antisymm c2 ▸ v2)) l.not_ge
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, k1, k2⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (k2.totalDegree_le.trans (by omega)))
          (by omega) fun W h _ => (q3 W h P k k2).2 fun σ s => (hV.le (h.1.2 s)).2 P a
  have eq : ∀ {W W' r}, F.Subvariety Y (F.fm θ) W → F.Subvariety Y (F.fm θ) W' → Has θ e r W → Has θ e r W' → W = W' :=
    fun a b c d => (sub_of b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (sub_of a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | IsSubvarietyComponent Y θ V W} := fun W h W' h' z => eq h.1.1 h'.1.1 (q3 W h) (z ▸ q3 W' h')
  have u : ((fun e => e ^ 2 ^ (n + 5))^[n + 1] δ) ^ (n + 1) ^ 2 = δ ^ kk n := by
    rw [pow_iterate, ← pow_mul, ← pow_mul, kk]
  have u2 : δ ≤ δ ^ kk n := Nat.le_self_pow (by unfold kk; positivity) _
  refine ⟨(inj.ncard_image.ge.trans t2).trans u.le, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := node fx hM hE (hb.trans u2) e (q1 W h) (ModularEffective.R.degSt_mono
    ((Nat.le_self_pow (by positivity) _).trans u.le) (t3 _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (q3 W h)
  · exact absurd (a3 _ W (sY W h) (q2 W h) (q3 W h) le_rfl) a1
  · obtain rfl := eq h.1.1 v1 (q3 W h) v2
    intro c
    obtain ⟨e', P, p1, p2, ⟨⟨k, k1, k2⟩, p3⟩, p4⟩ := v3 c
    exact ⟨P, p2, ⟨⟨k, k1.trans (Nat.cast_le.1 p1), k2⟩, p3⟩, p4⟩

end UniversalFamilyEffective.A
