import Gln.ZilberPink.SiegelEffective.UniformBounds.FibrePowerStatements
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.SpecialDimensionCount
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.AlgebraicElements

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.U.KEY
open SiegelZilberPink Matrix MvPolynomial SpecialDimensionCount
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j M : ℕ}

theorem scale {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hm]
  ring

theorem ev_aeval {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := eval₂Hom_bind₁ _ _ _ _

theorem subset_of_closed₂ {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (h : F.Closed X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1

theorem dim_le (f : SiegelBackgroundResults) (lv : IsAdmissibleLevel₃ g M) {W : Set (Pt g)} (hW : Sub M W) {K : Set ℂ} {w : ℕ} {ω : ℝ}
    (h : DegSt K M w ω W) : dm M W ≤ w := by
  have md := f.firstAuxiliaryFact g M _ lv.1
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (md.ne τ (subset_of_closed₂ hW.1 hτ))
  have e : dm M W = _ := (f.fKR _ _ _ _ _ md).2 W c₀ hW ⟨τ, hτ, h0⟩
  by_contra k
  obtain ⟨i, hi⟩ := ((f.fK1 _ _ (((f.fK2 _ _ _ _ _ md).2 c₀).1 W hW ⟨τ, hτ, h0⟩).1).1 (w + 1)).1 (by omega)
  obtain ⟨-, P, -, P0, ⟨⟨n, -, hn⟩, -⟩, z⟩ := h (Fin.cons c₀ i)
  have ev : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → eval (fun a => x a.succ / x 0)
      (aeval (Fin.cons 1 X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) = (x 0)⁻¹ ^ n * eval x P := fun x x0 => by
    rw [ev_aeval, ← scale hn]
    congr 2
    funext a
    refine Fin.cases ?_ (fun a => ?_) a
    · simp [x0]
    · simp [div_eq_inv_mul]
  have Q0 := hi (aeval (Fin.cons 1 X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) (by
    rw [F.aff, mem_vanishingIdeal_iff]
    rintro _ ⟨σ, ⟨a, b⟩, rfl⟩
    rw [aeval_eq_eval, eval_rename]
    exact (ev (thetaNull₂ M σ ∘ Fin.cons c₀ i) b).trans (by rw [z σ a, mul_zero]))
  refine mul_ne_zero (X_ne_zero (0 : Fin (w + 2))) P0 (MvPolynomial.funext fun x => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
  intro x0
  have := ev x x0
  rw [Q0, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (inv_ne_zero x0))

theorem coeff_rename_mem_baseCoefficientSet {σ τ : Type} (c : σ → τ) {P : MvPolynomial σ ℂ} (h : ∀ m, P.coeff m ∈ BaseCoefficientSet) (m) :
    (rename c P).coeff m ∈ BaseCoefficientSet := by
  choose q hq using h
  have : P = MvPolynomial.map (Rat.castHom ℂ) (∑ m ∈ P.support, monomial m (q m)) := by simp [map_monomial, hq]
  rw [this, ← map_rename, coeff_map]
  exact ⟨_, rfl⟩

theorem upd {α : Type} {V : Set α} {τ : Fin j → α} (h : ∀ i, τ i ∈ V) (i : Fin j) {x : α} (hx : x ∈ V) (l : Fin j) :
    Function.update τ i x l ∈ V := by
  rw [Function.update_apply]
  split_ifs
  exacts [hx, h l]

theorem slc (blk : FibrePowerBlockStatement) {P : MvPolynomial (LevelCharacteristic (j * g) M) ℂ} {k : ℕ} (hP : P.IsHomogeneous k) {τ : Fin j → Pt g}
    (h : ∀ i, τ i ∈ siegel g) (i : Fin j) : ∃ Q : MvPolynomial (LevelCharacteristic g M) ℂ, Q.IsHomogeneous k ∧
      ∀ x ∈ siegel g, eval (thetaNull₂ M x) Q = eval (thetaNull₂ M (bl (Function.update τ i x))) P := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, thetaNull₂ M (τ l) (c ∘ Sum.map (sl l) (sl l))) *
    X (c ∘ Sum.map (sl i) (sl i))) P, by
      simpa only [one_mul] using hP.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x hx => ?_⟩
  rw [ev_aeval]
  congr 2
  funext c
  rw [((blk g j).1 _ (upd h i hx)).2, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, map_mul,
    eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])

theorem both {V : Set (Pt g)} (hV : Sub M V) {P Q : MvPolynomial (LevelCharacteristic g M) ℂ} {k l : ℕ} (hP : P.IsHomogeneous k)
    (hQ : Q.IsHomogeneous l) {a b : Pt g} (ha : a ∈ V) (hb : b ∈ V) (pa : eval (thetaNull₂ M a) P ≠ 0)
    (qb : eval (thetaNull₂ M b) Q ≠ 0) : ∃ x ∈ V, eval (thetaNull₂ M x) P ≠ 0 ∧ eval (thetaNull₂ M x) Q ≠ 0 := by
  have cl : ∀ {P : MvPolynomial (LevelCharacteristic g M) ℂ} {k : ℕ}, P.IsHomogeneous k →
      Closed (thForms M) {τ ∈ siegel g | eval (thetaNull₂ M τ) P = 0} := fun {P k} h =>
    ⟨{fun τ => eval (thetaNull₂ M τ) P}, Set.singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  by_contra hn
  rcases hV.2.2 _ _ (cl hP) (cl hQ) (fun x hx => by
    by_cases e : eval (thetaNull₂ M x) P = 0
    · exact Or.inl ⟨subset_of_closed₂ hV.1 hx, e⟩
    · exact Or.inr ⟨subset_of_closed₂ hV.1 hx, by_contra fun e' => hn ⟨x, hx, e, e'⟩⟩) with h | h
  exacts [pa (h ha).2, qb (h hb).2]

def NonzeroOnFibrePower (V : Set (Pt g)) (P : MvPolynomial (LevelCharacteristic (j * g) M) ℂ) : Prop :=
  ∃ τ : Fin j → Pt g, (∀ i, τ i ∈ V) ∧ eval (thetaNull₂ M (bl τ)) P ≠ 0

theorem NonzeroOnFibrePower.mul (blk : FibrePowerBlockStatement) {V : Set (Pt g)} (hV : Sub M V) {P Q : MvPolynomial (LevelCharacteristic (j * g) M) ℂ} {k l : ℕ}
    (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) (p : NonzeroOnFibrePower V P) (q : NonzeroOnFibrePower V Q) : NonzeroOnFibrePower V (P * Q) := by
  have key : ∀ s : Finset (Fin j), ∃ a b : Fin j → Pt g, (∀ i, a i ∈ V) ∧ (∀ i, b i ∈ V) ∧
      eval (thetaNull₂ M (bl a)) P ≠ 0 ∧ eval (thetaNull₂ M (bl b)) Q ≠ 0 ∧ ∀ i ∈ s, a i = b i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, b1, b2⟩ := q
      exact ⟨a, b, a1, b1, a2, b2, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, b, a1, b1, a2, b2, e⟩ := ih
      obtain ⟨P', p1, p2⟩ := slc blk hP (fun i => subset_of_closed₂ hV.1 (a1 i)) i
      obtain ⟨Q', q1, q2⟩ := slc blk hQ (fun i => subset_of_closed₂ hV.1 (b1 i)) i
      obtain ⟨x, hx, x1, x2⟩ := both hV p1 q1 (a1 i) (b1 i)
        (by rwa [p2 _ (subset_of_closed₂ hV.1 (a1 i)), Function.update_eq_self])
        (by rwa [q2 _ (subset_of_closed₂ hV.1 (b1 i)), Function.update_eq_self])
      refine ⟨_, _, upd a1 i hx, upd b1 i hx, p2 x (subset_of_closed₂ hV.1 hx) ▸ x1, q2 x (subset_of_closed₂ hV.1 hx) ▸ x2, fun l hl => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, b, a1, -, a2, b2, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact ⟨a, a1, by rw [map_mul]; exact mul_ne_zero a2 b2⟩

theorem prod_ex (blk : FibrePowerBlockStatement) {V : Set (Pt g)} (hV : Sub M V) (D : ℕ) (t : Finset (Set (Pt (j * g))))
    (h : ∀ W ∈ t, ∃ P, Form Set.univ D P ∧ NonzeroOnFibrePower V P ∧ ∀ T ∈ W, eval (thetaNull₂ M T) P = 0) :
    ∃ (Θ : MvPolynomial (LevelCharacteristic (j * g) M) ℂ) (k : ℕ), k ≤ t.card * D ∧ Θ.IsHomogeneous k ∧ NonzeroOnFibrePower V Θ ∧
      ∀ W ∈ t, ∀ T ∈ W, eval (thetaNull₂ M T) Θ = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hV.2.1
    exact ⟨1, 0, Nat.zero_le _, isHomogeneous_one _ _, ⟨fun _ => x, fun _ => hx, by simp⟩, by simp⟩
  | insert W t hW ih =>
    obtain ⟨Θ, k, a1, a2, a3, a4⟩ := ih fun W' m => h W' (Finset.mem_insert_of_mem m)
    obtain ⟨P, ⟨⟨l, b1, b2⟩, -⟩, b3, b4⟩ := h W (Finset.mem_insert_self _ _)
    refine ⟨Θ * P, k + l, by rw [Finset.card_insert_of_notMem hW, add_mul, one_mul]; omega, a2.mul b2,
      a3.mul blk hV a2 b2 b3, fun W' m T hT => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.1 m with rfl | m
    · rw [b4 T hT, mul_zero]
    · rw [a4 W' m T hT, zero_mul]

theorem pink_fibrePower_implication (blk : FibrePowerBlockStatement) {V : Set (Pt g)} (hV : Sub M V) {Θ : MvPolynomial (LevelCharacteristic (j * g) M) ℂ} {k D : ℕ} (hk : k ≤ D)
    (hΘ : Θ.IsHomogeneous k) (nz : NonzeroOnFibrePower V Θ) (z : ∀ W : Fin j → Set (Pt g), (∀ i, Sub M (W i) ∧ W i ⊆ V ∧
      df M (W i) < df M V) → ∀ τ : Fin j → Pt g, (∀ i, τ i ∈ W i) → eval (thetaNull₂ M (bl τ)) Θ = 0) : PinkSmallerDefectVanishing M D V := by
  by_contra hn
  have key : ∀ s : Finset (Fin j), ∃ a : Fin j → Pt g, (∀ i, a i ∈ V) ∧ eval (thetaNull₂ M (bl a)) Θ ≠ 0 ∧
      ∀ i ∈ s, ∃ W, (Sub M W ∧ W ⊆ V ∧ df M W < df M V) ∧ a i ∈ W := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := nz
      exact ⟨a, a1, a2, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, q1, q2⟩ := slc blk hΘ (fun i => subset_of_closed₂ hV.1 (a1 i)) i
      by_contra hc
      refine hn ⟨Q, ⟨⟨k, hk, q1⟩, fun _ => trivial⟩, ⟨a i, a1 i, by
        rwa [q2 _ (subset_of_closed₂ hV.1 (a1 i)), Function.update_eq_self]⟩, fun W w1 w2 w3 x hx => by_contra fun x0 =>
          hc ⟨_, upd a1 i (w2 hx), q2 x (subset_of_closed₂ hV.1 (w2 hx)) ▸ x0, fun l hl => ?_⟩⟩
      rw [Function.update_apply]
      split_ifs with h
      exacts [⟨W, ⟨w1, w2, w3⟩, hx⟩, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  choose W w1 w2 using fun i => e i (Finset.mem_univ i)
  exact a2 (z W w1 a w2)

theorem opt_ex (f : SiegelBackgroundResults) (lv : IsAdmissibleLevel₃ g M) {Z P : Set (Pt g)} {b : ℕ} (hb : ∀ W, Sub M W → W ⊆ Z → dm M W ≤ b)
    (hP : Sub M P) (s : P ⊆ Z) : ∃ W, Opt M Z W ∧ P ⊆ W ∧ df M W ≤ df M P := by
  have n1 := (f.fN1 _ _ _ (f.fKR _ _ _ _ _ (f.firstAuxiliaryFact g M _ lv.1)).1).2.2.2.2
  have bd : BddAbove {n | ∃ W, (Sub M W ∧ W ⊆ Z ∧ P ⊆ W ∧ df M W ≤ df M P) ∧ dm M W = n} :=
    ⟨b, by rintro _ ⟨W, w, rfl⟩; exact hb W w.1 w.2.1⟩
  obtain ⟨W, w, e⟩ := Nat.sSup_mem (by exact ⟨_, P, ⟨hP, s, subset_rfl, le_rfl⟩, rfl⟩) bd
  refine ⟨W, ⟨w.1, w.2.1, fun W' a b c => lt_of_not_ge fun d => ?_⟩, w.2.2⟩
  have h1 : dm M W < dm M W' := (n1 W w.1).2 W' a b
  have h2 := le_csSup bd ⟨W', ⟨a, c, w.2.2.1.trans b.1, d.trans w.2.2.2⟩, rfl⟩
  omega

theorem df_gen (f : SiegelBackgroundResults) (lv : IsAdmissibleLevel₃ g M) {K : Subfield ℂ} (hK : IsAlgClosed K) {p : Pt g} (hp : p ∈ siegel g) :
    Sub M (F.loc (siegel g) (thetaNull₂ M) K p) ∧ F.loc (siegel g) (thetaNull₂ M) K p ⊆ spA M p ∧
      ∀ W, p ∈ W → W ⊆ F.loc (siegel g) (thetaNull₂ M) K p → df M W = sd p - dm M W := by
  have md := f.firstAuxiliaryFact g M _ lv.1
  have sp := f.fTS g M _ lv.1 lv.2
  obtain ⟨a, b⟩ := (f.fP3 _ _ _ _ _ _ _ _ _ md sp).2.1 K hK p hp
  refine ⟨((f.fP2 _ _ _ _ _ md).2 (sp.sub _ sp.top).2 K hK p hp).1, a, fun W x y => ?_⟩
  rw [← ((f.secondAuxiliaryFact g M _ lv.1).2.2 p hp).2.1]
  exact b W x y

theorem df_low (f : SiegelBackgroundResults) (lv : IsAdmissibleLevel₃ g M) {W : Set (Pt g)} (hW : Sub M W) {p : Pt g} (hp : p ∈ W) :
    (sd p : ℤ) - dm M W ≤ df M W := by
  have md := f.firstAuxiliaryFact g M _ lv.1
  obtain ⟨a, b, -⟩ := (f.secondAuxiliaryFact g M _ lv.1).2.2 p (subset_of_closed₂ hW.1 hp)
  obtain ⟨S, s1, s2, s3⟩ := Nat.sInf_mem (s := {n | ∃ S, Special (stab g M) S ∧ W ⊆ S ∧ dim (thForms M) S = n})
    ⟨_, _, (f.fTS g M _ lv.1 lv.2).top, subset_of_closed₂ hW.1, rfl⟩
  have : dm M (spA M p) ≤ dm M S := (f.fN1 _ _ _ (f.fKR _ _ _ _ _ md).1).2.2.2.1 _ _ (a.2 ⟨s1, s2 hp⟩)
  rw [df, defect, ← s3, ← b]
  exact sub_le_sub_right (Nat.cast_le.2 this) _

theorem slot (f : SiegelBackgroundResults) (alg : WeaklySpecialAlgebraicity) (lv : IsAdmissibleLevel₃ g M) {V : Set (Pt g)} {𝔩 : Lie g} {τ₀ q : Pt g} (n : Nor 𝔩 τ₀)
    (hV : V ⊆ orb (stab g M) (ws 𝔩 τ₀)) (hq : q ∈ ws 𝔩 τ₀) :
    df M V + dm M V + Module.finrank ℂ ↥(slice 𝔩 q ⊓ slice (mt q) q) ≤ sd q + md 𝔩 τ₀ := by
  obtain ⟨a1, a2, a3⟩ := (f.fL9 g 𝔩 τ₀ n).2.1 q hq
  obtain ⟨𝔥, b1, b2, -, b3⟩ := (f.specialDomainsAdmissible₂ g q).2.2.1 𝔩 a1
  obtain ⟨c1, c2, -⟩ := (f.specialDomainsAdmissible₂ g q).2.1 𝔥 b1
  rw [a2, c2] at b2
  have := Nat.sInf_le (s := {n | ∃ S, Special (stab g M) S ∧ V ⊆ S ∧ dim (thForms M) S = n})
    ⟨_, ((f.secondAuxiliaryFact g M _ lv.1).1 _).2 ⟨𝔥, q, b1, rfl⟩, fun x hx =>
      let ⟨γ, u, y, v, w⟩ := hV hx; ⟨γ, u, y, b2 v, w⟩, ((alg g M _ lv.1).1 𝔥 q c1).2⟩
  rw [df, defect, sub_add_cancel]
  omega

theorem key_of (f : SiegelBackgroundResults) (alg : WeaklySpecialAlgebraicity) : FibrePowerKeyImplication := by
  intro blk up low gen cut g j M μ δ ω R V lv lv' hR hM hω hj hV few deg
  classical
  obtain ⟨K, K1, K2⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K := by
    haveI := AlgebraicElementsCountable.countable_closure_finset ∅
    exact ⟨_, AlgebraicElementsCountable.countable_algebraicClosure (Subfield.closure ((∅ : Finset ℂ) : Set ℂ)),
      AlgebraicElementsCountable.isAlgClosed_algebraicClosure _⟩
  have sV := subset_of_closed₂ hV.1
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = {T ∈ siegel (j * g) | ∀ P ∈ {P : MvPolynomial (LevelCharacteristic (j * g) M) ℂ | Form BaseCoefficientSet δ P ∧
    ∀ T ∈ bl '' {τ : Fin j → Pt g | ∀ i, τ i ∈ V}, eval (thetaNull₂ M T) P = 0}, eval (thetaNull₂ M T) P = 0} := ⟨_, rfl⟩
  obtain ⟨o1, o2, o3⟩ := few Z ⟨_, fun P h => h.1, hZ⟩
  have dZ : ∀ W, Sub M W → W ⊆ Z → dm M W ≤ μ + j * dm M V := fun W a b => dim_le f lv' a (K := BaseCoefficientSet) (ω := δ) fun c => by
    obtain ⟨e, P, e1, P0, ⟨⟨n, n1, n2⟩, cf⟩, z⟩ := deg c
    refine ⟨e, P, e1, P0, ⟨⟨n, n1, n2⟩, cf⟩, fun T hT => ?_⟩
    rw [← eval_rename]
    exact (hZ.subset (b hT)).2 _ ⟨⟨⟨n, n1.trans (Nat.cast_le.1 e1), n2.rename_isHomogeneous⟩, coeff_rename_mem_baseCoefficientSet c cf⟩,
      fun T' h => by rw [eval_rename]; exact z T' h⟩
  obtain ⟨x, hx⟩ := hV.2.1
  have ex : ∃ k, ∃ 𝔩 τ, Nor 𝔩 τ ∧ V ⊆ orb (stab g M) (ws 𝔩 τ) ∧ md 𝔩 τ = k := by
    obtain ⟨-, -, 𝔰, a, b, -⟩ := (f.specialDomainsAdmissible₂ g x).2.2.2 (sV hx)
    obtain ⟨c1, c2, -⟩ := (f.specialDomainsAdmissible₂ g x).2.1 𝔰 a
    exact ⟨_, 𝔰, x, c1, fun y hy => ⟨1, one_mem _, y, c2 ▸ b ▸ sV hy, (act_one_eq f.fL2 y).symm⟩, rfl⟩
  obtain ⟨𝔩, τ₀, n, hl, ek⟩ := Nat.find_spec ex
  obtain ⟨p₀, g1, g2, -⟩ := gen g j M (fun _ => V) K lv lv' K1 K2 fun _ => hV
  have lo := low g j M V p₀ _ lv hV (fun i => (g1 i).1) (fun 𝔩' τ a b => Nat.find_min' ex ⟨𝔩', τ, a, b, rfl⟩)
    fun τ h => (df_gen f lv' K2 ((blk g j).1 p₀ fun i => sV (g1 i).1).1).2.1 (g2 τ h)
  rw [← ek] at lo
  obtain ⟨Θ, k, t1, t2, t3, t4⟩ := prod_ex blk hV (E 1 R) (o1.toFinset.filter fun W => bl p₀ ∉ W) fun W m => by
    obtain ⟨m1, m2⟩ := Finset.mem_filter.1 m
    have m3 := o1.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := cut _ M ω R W lv' hR hM hω m3.1 (o3 W m3)
    by_contra hc
    refine m2 (c2.superset ⟨((blk g j).1 p₀ fun i => sV (g1 i).1).1, fun P hP => by_contra fun P0 =>
      hc ⟨P, c1 P hP, ⟨p₀, fun i => (g1 i).1, P0⟩, fun T hT => (c2.subset hT).2 P hP⟩⟩)
  refine pink_fibrePower_implication blk hV (t1.trans ?_) t2 t3 fun W hW τ hτ => ?_
  · have : (o1.toFinset.filter fun W => bl p₀ ∉ W).card ≤ R :=
      (Finset.card_filter_le _ _).trans ((Set.ncard_eq_toFinset_card _ o1 ▸ o2).trans hω)
    exact step (k := 1) hR ((Le.mul (Le.atom (up0 1 this)) (Le.atom le_rfl) : Le 1 _ _).mono)
  obtain ⟨p, h1, h2, h3⟩ := gen g j M W K lv lv' K1 K2 fun i => (hW i).1
  have pV := fun i => (hW i).2.1 (h1 i).1
  have bp := ((blk g j).1 p fun i => sV (pV i)).1
  obtain ⟨d1, -, d2⟩ := df_gen f lv' K2 bp
  obtain ⟨W', w1, w2, w3⟩ := opt_ex f lv' dZ d1 fun T hT => hZ.superset ⟨hT.1, fun P ⟨⟨⟨n, _, n2⟩, cf⟩, z⟩ =>
    hT.2 _ ⟨n, P, n2, fun m => let ⟨q, e⟩ := cf m; e ▸ SubfieldClass.ratCast_mem K q, rfl⟩ (z _ ⟨p, pV, rfl⟩)⟩
  refine t4 W' (Finset.mem_filter.2 ⟨o1.mem_toFinset.2 w1, fun m => ?_⟩) _ (w2 (h2 τ hτ))
  choose γ _ q q1 q2 using fun i => hl (pV i)
  obtain ⟨γ', hγ⟩ := (blk g j).2.2 γ
  have e1 : sd (bl p) = sd (bl q) := by
    rw [funext q2, ← hγ q fun i => (q1 i).1]
    exact sd_act f.fL2 f.lieTransportOfStructure₂ γ' ((blk g j).1 q fun i => (q1 i).1).1
  have u := up g j 𝔩 τ₀ q n q1
  have s1 : ∑ i, (Module.finrank ℂ ↥(slice 𝔩 (q i) ⊓ slice (mt (q i)) (q i)) + (dm M V + 1)) ≤
      ∑ i, (dm M (W i) + md 𝔩 τ₀) := Finset.sum_le_sum fun i _ => by
    have a := slot f alg lv n hl (q1 i)
    have b := (df_gen f lv K2 (sV (pV i))).2.2 _ (h1 i).1 (h1 i).2
    have c := (hW i).2.2
    have d : sd (p i) = sd (q i) := by rw [q2 i]; exact sd_act f.fL2 f.lieTransportOfStructure₂ _ (q1 i).1
    omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at s1
  have a := df_low f lv' w1.1 m
  have b := dZ W' w1.1 w1.2.1
  have c := d2 _ (by exact ⟨bp, fun _ _ h => h⟩) subset_rfl
  omega

end SiegelEffective.U.KEY
