import Gln.GaussianModel.SteinbergRankThree.Labels.Formulas.AnalyticMatrices
import Gln.GaussianModel.SteinbergRankThree.Adic.Rank

noncomputable section

namespace SteinbergRankThree.Jet
open Maass Half Filter Matrix Topology
open Fintype (card)
open scoped Kronecker

variable [Datum] {σ : Scale} {ι κ : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (κ i)]
  {P Q S : Type} [Leaf P] [Leaf Q] [Leaf S] {𝕜 : Coef} {η : ℝ}

section
variable {C : ℕ} {p : ∀ i, Matrix (κ i) (ι i) Cl} {s : ∀ i, Matrix (ι i) (κ i) Cl} {a : ∀ i, Matrix (ι i) (ι i) Cl}
  (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) (l : ∀ᶠ i in σ.𝒰, card (ι i) ≤ C * card (κ i)) (hp : Ordinary p) (hs : Ordinary s)
include n l hp hs

theorem ordRank_conj_le (h : Ordinary a) : (ordRank fun i => p i * a i * s i) ≤ C * ordRank a := by
  obtain ⟨b, -, e, t⟩ := exists_tendsto_ordRank n h
  rw [ordRank_congr_null (b := fun i => p i * b i * s i) (by simpa only [Matrix.mul_sub, Matrix.sub_mul] using (e.mul_left hp.1).mul hs.1)]
  refine ordRank_le_of_rank ?_ fun r k => ?_
  · filter_upwards [n, l] with i _ l using Fintype.card_pos_iff.1 (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le l))
  have : 0 ≤ r := (mul_nonneg C.cast_nonneg (ordRank_nonneg a)).trans k.le
  filter_upwards [n, l, (t.const_mul (C : ℝ)).eventually_le_const k] with i _ l k
  calc _ ≤ ((b i).rank : ℝ) := mod_cast (rank_mul_le_left ..).trans (rank_mul_le_right ..)
    _ = (b i).rank / card (ι i) * card (ι i) := by simp
    _ ≤ (b i).rank / card (ι i) * (C * card (κ i)) := by gcongr; exact mod_cast l
    _ ≤ _ := by rw [← mul_assoc, mul_comm _ (C : ℝ)]; gcongr

theorem ordRank_quotient {a' : ∀ i, Matrix (κ i) (κ i) Cl} (h : Ordinary a) (e : ∀ i, p i * s i = 1) (c : ∀ i, p i * a i = a' i * p i) :
    Ordinary a' ∧ ordRank a' ≤ C * ordRank a ∧ 1 - ordRank a' ≤ C * (1 - ordRank a) := by
  have q : (fun i => p i * a i * s i) = a' := by ext1 i; rw [c, Matrix.mul_assoc, e, mul_one]
  have h' : Ordinary a' := q ▸ (hp.mul h).mul hs
  refine ⟨h', q ▸ ordRank_conj_le n l hp hs h, ?_⟩
  refine ge_of_tendsto (x := 𝓝[<] ordRank a) (((tendsto_id.const_sub 1).const_mul (C : ℝ)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun r k => ?_)
  obtain ⟨b, hb, k⟩ := exists_inverse_of_lt_ordRank h k
  have o : Ordinary fun i => 1 - a i * b i := Ordinary.one.sub (h.mul hb)
  have u : (ordRank fun i => 1 - a i * b i) ≤ 1 - r := ordRank_le_of_rank n fun t m => k.mono fun i k => by
    have := rank_add_rank_le_card_of_mul_eq_zero (A := b i) (B := 1 - a i * b i) (by simp [mul_sub, ← mul_assoc, k.1])
    rify at this; nlinarith [k.2, (card (ι i)).cast_nonneg (α := ℝ)]
  have v := ordRank_add_le (h'.mul ((hp.mul hb).mul hs)) ((hp.mul o).mul hs)
  rw [ordRank_congr (b := fun _ => 1) (.of_forall fun i => by simp [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, c, e]), ordRank_one] at v
  grw [ordRank_conj_le n l hp hs o, u, ordRank_mul_le_left h' ((hp.mul hb).mul hs)] at v
  exact sub_le_iff_le_add'.2 v

end

variable (σ) in
theorem eventually_order_pos (p : 0 < η) : ∀ᶠ i in σ.𝒰, 0 < ⌊η * σ.N i⌋₊ :=
  ((σ.tendsto_cast.const_mul_atTop p).eventually_ge_atTop 1).mono fun _ => Nat.floor_pos.2

variable (P) in
theorem eventually_nonempty (p : 0 < η) (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) : ∀ᶠ i in σ.𝒰, Nonempty (Jet P ⌊η * σ.N i⌋₊ × ι i) := by
  filter_upwards [eventually_order_pos σ p, n] with i p n using nonempty_prod.2 ⟨nonempty_jet p, n⟩

theorem onJets_kronecker {a : P → ∀ i, Matrix (ι i) (ι i) Cl} {b : P → ∀ i, Matrix (κ i) (κ i) Cl} {z} (p : 0 < η)
    (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) (n' : ∀ᶠ i in σ.𝒰, Nonempty (κ i)) (f : IsFnMat a) (g : IsFnMat b) (h : Ordinary (onJets η z a))
    (k : Ordinary (onJets η z b)) : let c := onJets η z fun y i => a y i ⊗ₖ b y i
    Ordinary c ∧ ordRank (onJets η z a) + ordRank (onJets η z b) - 1 ≤ ordRank c ∧
      ordRank c ≤ ordRank (onJets η z a) ∧ ordRank c ≤ ordRank (onJets η z b) := by
  let A := onJets η z fun y i => a y i ⊗ₖ (1 : Matrix (κ i) (κ i) Cl)
  let B := onJets η z fun y i => (1 : Matrix (ι i) (ι i) Cl) ⊗ₖ b y i
  have u : Ordinary A ∧ ordRank A = ordRank (onJets η z a) := by
    let e (i : σ) := (Equiv.prodAssoc (Jet P ⌊η * σ.N i⌋₊) (ι i) (κ i)).symm
    have : A = fun i => (onJets η z a i ⊗ₖ 1).submatrix (e i) (e i) := by
      ext i u v; by_cases c : u.2.2 = v.2.2 <;> simp [A, e, onJets, actOn, Matrix.one_apply, c]
    rw [this, ordRank_reindex e e (h.kronecker .one), ordRank_kronecker (eventually_nonempty P p n) n' h .one]
    exact ⟨(h.kronecker .one).submatrix .., by simp⟩
  have v : Ordinary B ∧ ordRank B = ordRank (onJets η z b) := by
    let e (i : σ) := ((Equiv.refl _).prodCongr (.prodComm ..)).trans (Equiv.prodAssoc (Jet P ⌊η * σ.N i⌋₊) (κ i) (ι i)).symm
    have : B = fun i => (onJets η z b i ⊗ₖ 1).submatrix (e i) (e i) := by
      ext i u v; by_cases c : u.2.1 = v.2.1 <;> simp [B, e, onJets, actOn, Matrix.one_apply, c]
    rw [this, ordRank_reindex e e (k.kronecker .one), ordRank_kronecker (eventually_nonempty P p n') n k .one]
    exact ⟨(k.kronecker .one).submatrix .., by simp⟩
  intro c
  have e : c = fun i => A i * B i := funext fun i => by
    refine Eq.trans ?_ (actOn_jets_mul (o := fun i => ⌊η * σ.N i⌋₊) (f.kronecker IsAnalytic.one.fnMat) (IsAnalytic.one.fnMat.kronecker g))
    simp only [← mul_kronecker_mul, mul_one, one_mul]; rfl
  rw [e, ← u.2, ← v.2]
  exact ⟨u.1.mul v.1, le_ordRank_mul u.1 v.1, ordRank_mul_le_left u.1 v.1, ordRank_mul_le_right u.1⟩

variable {φ : Q → P} {θ : Q → S} {χ : P × S → Q} (hφ : IsFn 𝕜 φ) (hθ : IsFn 𝕜 θ) (hχ : IsFn 𝕜 χ) (inv : ∀ z, χ (φ z, θ z) = z)
include hφ hθ hχ inv

theorem exists_quotient (o : σ → ℕ) [h : IsOrder o] (z : Q) : ∃ (p : ∀ i, Matrix (Jet Q (o i)) (Jet S (o i) × Jet P (o i)) Cl)
    (s : ∀ i, Matrix (Jet S (o i) × Jet P (o i)) (Jet Q (o i)) Cl), Ordinary p ∧ Ordinary s ∧ (∀ i, p i * s i = 1) ∧ ∀ i 𝕜 f, IsFn 𝕜 f →
      p i * (1 : Matrix (Jet S (o i)) (Jet S (o i)) Cl) ⊗ₖ jetMul (o i) (φ z) f = jetMul (o i) z (fun y => f (φ y)) * p i := by
  have : IsOrder fun i => 2 * o i := let ⟨C, h⟩ := h.out; ⟨2 * C, h.mono fun _ h => by rw [mul_assoc]; gcongr⟩
  let up (i) (d : Jet Q (o i)) : Jet Q (2 * o i) := ⟨d.1, by have := d.2; omega⟩
  let join (i) (d : Jet S (o i) × Jet P (o i)) : Jet (P × S) (2 * o i) := ⟨d.2.1.sumElim d.1.1, by
    simpa [Finsupp.degree_eq_sum, two_mul] using add_lt_add d.2.2 d.1.2⟩
  have lt (i) (d : Jet (P × S) (o i)) : ∑ v, d.1 (.inl v) + ∑ v, d.1 (.inr v) < o i := by simpa [Finsupp.degree_eq_sum] using d.2
  let split (i) (d : Jet (P × S) (o i)) : Jet S (o i) × Jet P (o i) :=
    (⟨Finsupp.equivFunOnFinite.symm fun v => d.1 (.inr v), by have := lt i d; simp [Finsupp.degree_eq_sum]; omega⟩,
      ⟨Finsupp.equivFunOnFinite.symm fun v => d.1 (.inl v), by have := lt i d; simp [Finsupp.degree_eq_sum]; omega⟩)
  let p (i) := (jetPull (2 * o i) (fun y => (φ y, θ y)) z).submatrix (up i) (join i)
  refine ⟨p, fun i => (1 : Matrix _ _ Cl).submatrix id (split i) * jetPull (o i) χ (φ z, θ z), (ordinary_jetPull (hφ.prodMk hθ) z).submatrix ..,
    (Ordinary.one.submatrix ..).mul (ordinary_jetPull hχ _), fun i => ?_, fun i _ f a => ?_⟩
  · rw [← Matrix.mul_assoc, ← jetPull_inverse (z := z) (hφ.prodMk hθ) hχ inv]; congr 1
    ext d e
    have : (join i (split i e)).1 = e.1 := by ext (_ | _) <;> rfl
    simp [Matrix.mul_apply, Matrix.one_apply, p, jetPull, this]; rfl
  obtain ⟨k, ⟨c, c'⟩, l⟩ := (((Coef.eventually_has (φ z)).and (Coef.eventually_has (θ z))).and (eventually_ge_atTop 𝕜)).exists
  have g (e) := (isFn_monomialAt c' e).comp (hθ.mono l)
  have q (d e x) : p i d (e, x) = (jetMul (o i) z (fun y => monomialAt (θ z) e.1 (θ y)) * jetPull (o i) φ z) d x := by
    refine Eq.trans ?_ (congrFun (jetMul_mulVec (g e.1) ((isFn_monomialAt c x.1).comp (hφ.mono l))) d).symm
    simp [p, jetPull, jetOf, up, join, monomialAt, Function.comp_def, mul_comm]; rfl
  ext d ⟨e, x⟩
  have r := congrArg (jetMul (o i) z (fun y => monomialAt (θ z) e.1 (θ y)) * ·) (jetPull_mul_jetMul (n := o i) (z := z) hφ a)
  simp only [← Matrix.mul_assoc, jetMul_comm (g _) ((a.mono le_sup_left).comp (hφ.mono le_sup_right))] at r
  conv_rhs at r => rw [Matrix.mul_assoc]
  replace r := congrFun₂ r d x
  rw [Matrix.mul_apply, Matrix.mul_apply] at r ⊢
  simpa [Fintype.sum_prod_type_right, Matrix.one_apply, q] using r

theorem onJets_comp (dim : card (Var P) + card (Var S) = card (Var Q)) {a : P → ∀ i, Matrix (ι i) (ι i) Cl} {z} (p : 0 < η)
    (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) (f : IsFnMat a) (h : Ordinary (onJets η (φ z) a)) : let c := onJets η z fun y => a (φ y)
    Ordinary c ∧ ordRank c ≤ (card (Var Q)).factorial * ordRank (onJets η (φ z) a) ∧
      1 - ordRank c ≤ (card (Var Q)).factorial * (1 - ordRank (onJets η (φ z) a)) := by
  obtain ⟨π, s, hπ, hs, e, c⟩ := exists_quotient hφ hθ hχ inv (fun i => ⌊η * σ.N i⌋₊) z
  let r (i : σ) := Equiv.prodAssoc (Jet S ⌊η * σ.N i⌋₊) (Jet P ⌊η * σ.N i⌋₊) (ι i)
  have pos := eventually_order_pos σ p
  have q : (ordRank fun i => (1 ⊗ₖ onJets η (φ z) a i).submatrix (r i) (r i)) = ordRank (onJets η (φ z) a) := by
    rw [ordRank_reindex r r (Ordinary.one.kronecker h), ordRank_kronecker (pos.mono fun _ => nonempty_jet) (eventually_nonempty P p n) .one h]; simp
  rw [← q]
  refine ordRank_quotient ?_ (pos.mono fun i p => ?_) (hπ.kronecker (.one (ι := ι))) (hs.kronecker (.one (ι := ι)))
    ((Ordinary.one.kronecker h).submatrix ..) (fun i => by simp [← mul_kronecker_mul, e]) fun i => ?_
  · filter_upwards [pos, n] with i p n using by simp [nonempty_jet p, n]
  · simp only [Fintype.card_prod, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul card_jet_le card_jet_le).trans ?_)
    rw [← pow_add, add_comm, dim]; exact le_card_jet p
  · obtain ⟨_, f⟩ := f
    exact intertwine_actOn (m := a) (μ := fun i f => (1 : Matrix (Jet S ⌊η * σ.N i⌋₊) _ Cl) ⊗ₖ jetMul ⌊η * σ.N i⌋₊ (φ z) f)
      (ν := fun i => jetMul ⌊η * σ.N i⌋₊ z) (a := fun y => a (φ y)) fun u v => c i _ _ (f i u v)

end SteinbergRankThree.Jet
