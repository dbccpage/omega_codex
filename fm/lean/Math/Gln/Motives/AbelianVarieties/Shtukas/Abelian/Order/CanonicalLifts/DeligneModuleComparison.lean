import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.Models
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.Rounding
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.Casimir
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Rational

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Order.Lifts
open Matrix Filter WeilPolynomialFrames

variable {ℓ : ℕ} [Fact ℓ.Prime] {g g' h : ℕ} {c₀ : ℝ} {e e' : Qbar →+* ℂ} {T T₁ : GL (HomologyBasisIndex g) ℤ_[ℓ]} {T' T₁' : GL (HomologyBasisIndex g') ℤ_[ℓ]}

theorem pad {K κ α β : Type} [Fintype K] [Fintype κ] [Zero α] [Zero β] (le : Fintype.card K ≤ Fintype.card κ)
    (P : α → β → Prop) (a : K → α) (b : K → β) (z : P 0 0) (H : ∀ k, P (a k) (b k)) :
    ∃ (a' : κ → α) (b' : κ → β), (∀ k, P (a' k) (b' k)) ∧
      ∀ {N : Type} [AddCommMonoid N] (φ : α → β → N), φ 0 0 = 0 → ∑ k, φ (a' k) (b' k) = ∑ k, φ (a k) (b k) := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le le
  refine ⟨Function.extend j a 0, Function.extend j b 0, fun k => ?_, fun φ z => (Fintype.sum_of_injective j j.injective _ _
    (fun k hk => ?_) fun k => by simp only [j.injective.extend_apply]).symm⟩
  · by_cases hk : ∃ i, j i = k
    · obtain ⟨i, rfl⟩ := hk; simpa only [j.injective.extend_apply] using H i
    · rwa [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]
  · rwa [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]

def Based (X : Family ℓ g) (x : Fin X.m → Qbar) (e : Qbar →+* ℂ) (A : Pol (HomologyBasisIndex g)) (T : GL (HomologyBasisIndex g) ℤ_[ℓ]) : Prop :=
  ∃ f, Models X (e ∘ x) f A ∧ T.val = X.betti x e * intMat ℤ_[ℓ] f

def tate (T : GL (HomologyBasisIndex g) ℤ_[ℓ]) (T' : GL (HomologyBasisIndex g') ℤ_[ℓ]) (u : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ) : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ_[ℓ] :=
  T'.val * intMat ℤ_[ℓ] u * T⁻¹.val

theorem inv_cancel {ι : Type} (T : GL (HomologyBasisIndex g) ℤ_[ℓ]) (u : Matrix (HomologyBasisIndex g) ι ℤ_[ℓ]) : T⁻¹.val * (T.val * u) = u := by
  rw [← Matrix.mul_assoc, T.inv_mul, Matrix.one_mul]

theorem cancel_inv {ι : Type} (T : GL (HomologyBasisIndex g) ℤ_[ℓ]) (u : Matrix (HomologyBasisIndex g) ι ℤ_[ℓ]) : T.val * (T⁻¹.val * u) = u := inv_cancel T⁻¹ u

section
variable {X : Family ℓ g} {Y : Family ℓ g'} {x : Fin X.m → Qbar} {y : Fin Y.m → Qbar} {A : Pol (HomologyBasisIndex g)} {B : Pol (HomologyBasisIndex g')}

theorem Based.isHomAt {u} : Based X x e A T → Based Y y e B T' → A.Hom B (intMat ℝ u) →
    X.IsHomAt Y x y e ‖A.intMatrixToEuclidean B u‖ (tate T T' u)
  | ⟨_, a, ha⟩, ⟨_, b, hb⟩, k => a.isHomAt b k (by rw [← ha, ← hb, tate, Matrix.mul_assoc, T.inv_mul, Matrix.mul_one])

theorem Based.of_isHomAt {c u} : Based X x e A T → Based Y y e B T' → X.IsHomAt Y x y e c u →
    ∃ u₀, A.Hom B (intMat ℝ u₀) ∧ ‖A.intMatrixToEuclidean B u₀‖ ^ 2 ≤ Fintype.card (HomologyBasisIndex g) * c ^ 2 ∧ intMat ℤ_[ℓ] u₀ = T'⁻¹.val * (u * T.val)
  | ⟨_, a, ha⟩, ⟨_, b, hb⟩, k => (a.of_isHomAt b k).imp fun _ k => ⟨k.1, k.2.1, by rw [ha, k.2.2, ← hb, inv_cancel]⟩

end

variable {M : Moduli ℓ} {hg : 0 < g} {hg' : 0 < g'} {x : (M.theta hg).Pt} {y : (M.theta hg').Pt}

theorem exists_based (x : (M.theta hg).Pt) {v : AlgebraicPrime} (inf : v.p = 0) :
    ∃ A, Based (M.family g) x.1 (Curves.emb v) A ((M.theta hg).betti x v) :=
  (exists_models (M.basic hg) (x.2.map _) (Units.isUnit _)).imp fun _ m => ⟨_, m, Moduli.theta_betti inf⟩

theorem hasMatrix_iff {v u A} : (M.theta hg).HasMatrix (M.theta hg') x y v u A ↔
    intMat ℤ_[ℓ] A = ((M.theta hg').betti y v)⁻¹.val * (u * ((M.theta hg).betti x v).val) :=
  ⟨fun k => by rw [k, inv_cancel], fun k => (cancel_inv _ _).symm.trans (congrArg _ k.symm)⟩

theorem IsPair.covers {A : Pol (HomologyBasisIndex g)} {B : Pol (HomologyBasisIndex g')} {J K : Type} [Fintype J] [Fintype K] {α : J → _} {β} {f : K → _} {f'}
    (P : IsPair α β f f') (a : Based (M.family g) x.1 e A T) (b : Based (M.family g') y.1 e B T')
    (hα : ∀ j, A.Hom A (intMat ℝ (α j))) (unit : ∃ u, ∑ j, (u * α j).trace • β j = 1)
    (hf : ∀ k, A.Hom B (intMat ℝ (f k))) (hf' : ∀ k, B.Hom A (intMat ℝ (f' k))) {v : AlgebraicPrime} (inf : v.p = 0) :
    ∃ (s : K → _) (s' : K → _) (u : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ),
      (∀ k t, (M.theta hg).HasMatrix (M.theta hg') x y v (tate T T' (f k)) t → t = s k) ∧
      (∀ k t, (M.theta hg').HasMatrix (M.theta hg) y x v (tate T' T (f' k)) t → t = s' k) ∧ ∑ k, s k * u * s' k = 1 := by
  obtain ⟨A₁, a₁⟩ := exists_based x inf
  obtain ⟨B₁, b₁⟩ := exists_based y inf
  simp only [hasMatrix_iff]
  generalize (M.theta hg).betti x v = S at a₁
  generalize (M.theta hg').betti y v = S' at b₁
  obtain ⟨u, unit⟩ := unit
  choose s _ _ hs using fun k => a₁.of_isHomAt b₁ (M.rigid _ _ hg hg' x.2 y.2 (a.isHomAt b (hf k)))
  choose s' _ _ hs' using fun k => b₁.of_isHomAt a₁ (M.rigid _ _ hg' hg y.2 x.2 (b.isHomAt a (hf' k)))
  obtain ⟨Γ, rfl⟩ := mul_left_surjective T S
  obtain ⟨Γ', rfl⟩ := mul_left_surjective T' S'
  obtain ⟨u₁, tr⟩ := exists_trace A₁ (Γ⁻¹.val * intMat ℤ_[ℓ] u * Γ.val) fun k hk => by
    obtain ⟨k₀, -, -, eq⟩ := a.of_isHomAt a (M.rigid _ _ hg hg x.2 x.2 (a₁.isHomAt a₁ hk))
    refine ⟨(u * k₀).trace, ?_⟩
    rw [int_trace, int_mul, eq, mul_assoc, mul_assoc, trace_mul_comm]
    simp only [tate, _root_.mul_inv_rev, Units.val_mul, mul_assoc, inv_cancel, Units.inv_mul, mul_one]
  have key := P.sum (Γ.val * intMat ℤ_[ℓ] u₁ * Γ⁻¹.val)
  have tr (j) : (Γ.val * intMat ℤ_[ℓ] u₁ * Γ⁻¹.val * intMat ℤ_[ℓ] (α j)).trace = (u * α j).trace := by
    obtain ⟨k, hk, -, eq⟩ := a₁.of_isHomAt a₁ (M.rigid _ _ hg hg x.2 x.2 (a.isHomAt a (hα j)))
    have := tr k hk
    simp only [eq, tate, _root_.mul_inv_rev, Units.val_mul, mul_assoc, inv_cancel, cancel_inv] at this
    rw [mul_assoc, mul_assoc, trace_mul_comm]
    simp only [mul_assoc, this, trace_mul_comm Γ⁻¹.val, Units.mul_inv, mul_one, int_trace, int_mul]
  simp only [tr, ← int_smul', ← int_sum, unit, int_one] at key
  refine ⟨s, s', u₁, fun k t eq => int_inj (eq.trans (hs k).symm), fun k t eq => int_inj (eq.trans (hs' k).symm),
    int_inj (R := ℤ_[ℓ]) ?_⟩
  simpa only [int_sum, int_mul, int_one, hs, hs', tate, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc, inv_cancel,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_one, Units.inv_mul] using congrArg (Γ'⁻¹.val * · * Γ'.val) key

def Lin (F ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) (F' ψ' : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g') ℤ) (T : GL (HomologyBasisIndex g) ℤ_[ℓ]) (T' : GL (HomologyBasisIndex g') ℤ_[ℓ])
    (u : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ_[ℓ]) (c : ℝ) : Prop :=
  ∃ u₀, F' * u₀ = u₀ * F ∧ |(nsq ψ ψ' u₀ : ℝ)| ≤ c ^ 2 ∧ u = tate T T' u₀

variable {w : Weil h c₀} {A : DeligneModule g w.p w.P w.j} {D : DeligneModule g' w.p w.P w.j}

theorem abs_nsq_eq_norm_sq {u : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ} (lin : D.F * u = u * A.F) : |(nsq A.ψ D.ψ u : ℝ)| = ‖(pol A).intMatrixToEuclidean (pol D) u‖ ^ 2 :=
  (congrArg abs (hom lin).nsq).trans (abs_sq _)

theorem lin_tate {u c} (k : D.F * u = u * A.F ∧ ‖(pol A).intMatrixToEuclidean (pol D) u‖ ≤ c) : Lin A.F A.ψ D.F D.ψ T T' (tate T T' u) c :=
  ⟨u, k.1, by grw [abs_nsq_eq_norm_sq k.1, k.2], rfl⟩

theorem isHom_conj {c u} (σ : GalQ) (k : (M.family g).IsHomAt (M.family g') x.1 y.1 e c u) :
    (M.family g).IsHomAt (M.family g') (σ ∘ x.1) (σ ∘ y.1) e c
      (((M.rational hg').gal σ y).val * u * ((M.rational hg).gal σ x)⁻¹.val) :=
  (M.rigid _ _ hg hg' x.2 y.2 k).gal (M.basic hg) (M.basic hg') x.2 y.2

theorem lin_conj {σ : GalQ} {r K : ℝ} {a b s s' f} (ba : Based (M.family g) x.1 e (pol A) T)
    (bd : Based (M.family g') y.1 e (pol D) T') (hf : D.F * f = f * A.F ∧ ‖(pol A).intMatrixToEuclidean (pol D) f‖ ≤ r)
    (ha : (M.family g).IsHomAt (M.family g) (σ ∘ x.1) x.1 e r a) (hb : (M.family g').IsHomAt (M.family g') y.1 (σ ∘ y.1) e r b)
    (ea : a * (((M.rational hg).gal σ x).val * T.val) = T.val * s) (eb : b * T'.val = ((M.rational hg').gal σ y).val * T'.val * s')
    (cs : Commute (intMat ℤ_[ℓ] A.F) s) (cs' : Commute (intMat ℤ_[ℓ] D.F) s') (le : Fintype.card (HomologyBasisIndex g) * (r * r * r) ^ 2 ≤ K ^ 2) :
    Lin A.F A.ψ D.F D.ψ T T' (((M.rational hg').gal σ y)⁻¹.val * (b * tate T T' f * a) * ((M.rational hg).gal σ x).val) K := by
  have k := (M.rigid _ (e.comp ↑σ⁻¹) hg hg' (x.2.gal σ) (y.2.gal σ) ((hb.mul ((ba.isHomAt bd (hom hf.1)).mono hf.2)).mul ha)).gal
    (M.basic hg) (M.basic hg') (x.2.gal σ) (y.2.gal σ)
  have c {m} (z : Fin m → Qbar) : ⇑σ⁻¹ ∘ σ ∘ z = z := funext fun _ => σ.symm_apply_apply _
  rw [c, c, inv_inv] at k
  obtain ⟨u, -, n, eq⟩ := ba.of_isHomAt bd (u := ((M.rational hg').gal σ y)⁻¹.val * (b * tate T T' f * a) * ((M.rational hg).gal σ x).val) k
  have lin : D.F * u = u * A.F := int_inj (R := ℤ_[ℓ]) (by
    have : intMat ℤ_[ℓ] u = s' * (intMat ℤ_[ℓ] f * s) := by
      simp only [eq, tate, Matrix.mul_assoc, ea, inv_cancel]
      rw [← Matrix.mul_assoc b, eb]
      simp only [Matrix.mul_assoc, inv_cancel]
    rw [int_mul, int_mul, this, ← Matrix.mul_assoc, cs', Matrix.mul_assoc, ← Matrix.mul_assoc (intMat _ D.F), ← int_mul, hf.1, int_mul]
    simp only [Matrix.mul_assoc, cs.eq])
  refine ⟨u, lin, (abs_nsq_eq_norm_sq lin).trans_le (n.trans le), ?_⟩
  rw [show tate T T' u = _ * _ * _ from rfl, eq, cancel_inv, Matrix.mul_assoc _ T.val, T.mul_inv, Matrix.mul_one]

variable {κ : Type} [Fintype κ] {v : AlgebraicPrime} {f : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} {f' : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g') ℤ} {r : ℝ}

theorem padded_factors {σ} (L : (M.family g).IsLift A v.abs e x.1 f) (hT : T.val = (M.family g).betti x.1 e * intMat ℤ_[ℓ] f)
    (card : Fintype.card ((HomologyBasisIndex g × HomologyBasisIndex g) × HomologyBasisIndex g × HomologyBasisIndex g) ≤ Fintype.card κ) (r0 : 0 ≤ r)
    (le : factorBound (Fintype.card (HomologyBasisIndex g)) w.p ≤ r) (plain : Plain w.P σ) :
    ∃ a a' : κ → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ], ∑ k, a' k * a k = 1 ∧ ∑ k, a k * a' k = 1 ∧ ∀ k,
      ((M.family g).IsHomAt (M.family g) x.1 (σ ∘ x.1) e r (a k) ∧
        ∃ s, Commute (intMat ℤ_[ℓ] A.F) s ∧ a k * T.val = ((M.rational hg).gal σ x).val * T.val * s) ∧
      (M.family g).IsHomAt (M.family g) (σ ∘ x.1) x.1 e r (a' k) ∧
        ∃ s, Commute (intMat ℤ_[ℓ] A.F) s ∧ a' k * (((M.rational hg).gal σ x).val * T.val) = T.val * s := by
  obtain ⟨a, a', s, s', -, one, one', H⟩ := exists_factors hg (M.basic hg) w.prime.pos L plain
  obtain ⟨b, b', P, sum⟩ := pad card (fun a a' => ((M.family g).IsHomAt (M.family g) x.1 (σ ∘ x.1) e r a ∧
        ∃ s, Commute (intMat ℤ_[ℓ] A.F) s ∧ a * T.val = ((M.rational hg).gal σ x).val * T.val * s) ∧
      (M.family g).IsHomAt (M.family g) (σ ∘ x.1) x.1 e r a' ∧
        ∃ s, Commute (intMat ℤ_[ℓ] A.F) s ∧ a' * (((M.rational hg).gal σ x).val * T.val) = T.val * s) a a'
    ⟨⟨Family.IsHomAt.zero.mono r0, 0, by simp⟩, Family.IsHomAt.zero.mono r0, 0, by simp⟩ fun k => by
      obtain ⟨i, i', h1, e1, h2, e2⟩ := H k
      exact hT ▸ ⟨⟨h2.mono le, _, i'.commute rfl, e2⟩, h1.mono le, _, i.commute rfl, e1⟩
  exact ⟨b, b', (sum (fun a a' => a' * a) (mul_zero _)).trans one, (sum (· * ·) (mul_zero _)).trans one', P⟩

variable (M hg hg' κ A D) in
def Relates (C K : ℝ) : Prop := ∀ ⦃e⦄ ⦃v : AlgebraicPrime⦄ ⦃x : (M.theta hg).Pt⦄ ⦃y : (M.theta hg').Pt⦄ ⦃f f'⦄ ⦃T : GL (HomologyBasisIndex g) ℤ_[ℓ]⦄
  ⦃T' : GL (HomologyBasisIndex g') ℤ_[ℓ]⦄ ⦃G : Subgroup GalQ⦄, (M.family g).IsLift A v.abs e x.1 f → (M.family g').IsLift D v.abs e y.1 f' →
  T.val = (M.family g).betti x.1 e * intMat ℤ_[ℓ] f → T'.val = (M.family g').betti y.1 e * intMat ℤ_[ℓ] f' →
  v.p.Prime → M.p₁ hg ≤ v.p → M.p₁ hg' ≤ v.p → (∀ σ ∈ G, Plain w.P σ) →
  Gluing.Related κ (M.rational hg) (M.rational hg') v G x y (Lin A.F A.ψ D.F D.ψ T T') (Lin D.F D.ψ A.F A.ψ T' T) C K

theorem good_conj (σ : GalQ) (prime : v.p.Prime) (le : M.p₁ hg ≤ v.p) (int : ∀ i, v.abs (x.1 i) ≤ 1) :
    (M.theta hg).Good ((M.rational hg).conj σ x) (σ • v) := Moduli.theta_good.2 ⟨prime, le, fun i => by simpa using int i⟩

theorem relates {J : Type} [Fintype J] {α : J → _} {β} {C K : ℝ} (cas : IsCasimirElement A.F D.F α β)
    (c1 : Fintype.card (HomologyBasisIndex g × HomologyBasisIndex g') ≤ Fintype.card κ) (c2 : Fintype.card ((HomologyBasisIndex g × HomologyBasisIndex g) × HomologyBasisIndex g × HomologyBasisIndex g) ≤ Fintype.card κ)
    (c3 : Fintype.card ((HomologyBasisIndex g' × HomologyBasisIndex g') × HomologyBasisIndex g' × HomologyBasisIndex g') ≤ Fintype.card κ) (r0 : 0 ≤ r)
    (b1 : ∀ k, ‖(pol A).intMatrixToEuclidean (pol D) (gens α β k)‖ ≤ r) (b2 : ∀ k, ‖(pol D).intMatrixToEuclidean (pol A) (gens β α k)‖ ≤ r)
    (b3 : factorBound (Fintype.card (HomologyBasisIndex g)) w.p ≤ r) (b4 : factorBound (Fintype.card (HomologyBasisIndex g')) w.p ≤ r) (k1 : r ≤ K)
    (k2 : Fintype.card (HomologyBasisIndex g) * (r * r * r) ^ 2 ≤ K ^ 2) (k3 : Fintype.card (HomologyBasisIndex g') * (r * r * r) ^ 2 ≤ K ^ 2)
    (split : ∀ (f : κ → Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ) (s : κ → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g') ℤ), (∀ k, D.F * f k = f k * A.F) →
      ∑ k, f k * s k = 1 → Splits A D κ C K) : Relates M hg hg' A D κ C K := by
  intro e v x y f₀ f₀' T T' G LA LD hT hT' prime l1 l2 plain
  have ba : Based _ _ _ _ T := ⟨_, models_lift LA, hT⟩
  have bd : Based _ _ _ _ T' := ⟨_, models_lift LD, hT'⟩
  obtain ⟨π, hπ, id⟩ := (pol D).exists_retraction (pol A)
  obtain ⟨π', hπ', id'⟩ := (pol A).exists_retraction (pol D)
  obtain ⟨f, t, hf, sum⟩ := pad c1 (fun f t => (D.F * f = f * A.F ∧ ‖(pol A).intMatrixToEuclidean (pol D) f‖ ≤ r) ∧ (pol D).Hom (pol A) (intMat ℝ t))
    (gens α β) (fun k => π (single k.1 k.2 1)) (by simp [r0, Pol.Hom]) fun k => ⟨⟨cas.lin _, b1 k⟩, hπ _⟩
  obtain ⟨f', t', hf', sum'⟩ := pad (κ := κ) (by rwa [Fintype.card_prod, mul_comm, ← Fintype.card_prod])
    (fun f t => (A.F * f = f * D.F ∧ ‖(pol D).intMatrixToEuclidean (pol A) f‖ ≤ r) ∧ (pol A).Hom (pol D) (intMat ℝ t))
    (gens β α) (fun k => π' (single k.1 k.2 1)) (by simp [r0, Pol.Hom]) fun k => ⟨⟨cas.lin' _, b2 k⟩, hπ' _⟩
  have P : IsPair α β f t := fun a b c d =>
    (sum (fun f t => f c b * t a d) rfl).trans (isPair α β π (fun _ => id _ (hom (cas.lin' _))) a b c d)
  have P' : IsPair β α f' t' := fun a b c d =>
    (sum' (fun f t => f c b * t a d) rfl).trans (isPair β α π' (fun _ => id' _ (hom (cas.lin _))) a b c d)
  refine ⟨fun k => tate T T' (f k), fun k => tate T' T (f' k), ⟨fun k => ⟨?_, ?_⟩, fun inf has => ?_, fun inf has => ?_⟩,
    fun k => ⟨lin_tate ⟨(hf k).1.1, (hf k).1.2.trans k1⟩, lin_tate ⟨(hf' k).1.1, (hf' k).1.2.trans k1⟩⟩,
    fun σ hσ => ⟨good_conj σ prime l1 LA.integral, good_conj σ prime l2 LD.integral, ?_, ?_⟩⟩
  · exact Moduli.theta_isHom ((ba.isHomAt bd (hom (hf k).1.1)).mono ((hf k).1.2.trans k1))
  · exact Moduli.theta_isHom ((bd.isHomAt ba (hom (hf' k).1.1)).mono ((hf' k).1.2.trans k1))
  · obtain ⟨s, s', u, eq, -, one⟩ := P.covers ba bd (fun j => hom (cas.comm j)) cas.unit (fun k => hom (hf k).1.1) (fun k => (hf k).2) inf
    exact ⟨fun k => u * s' k, by simpa only [eq _ _ (has _), Matrix.mul_assoc] using one⟩
  · obtain ⟨s, s', u, -, eq, one⟩ := P'.symm.covers ba bd (fun j => hom (cas.comm j)) cas.unit (fun k => (hf' k).2)
      (fun k => hom (hf' k).1.1) inf
    exact ⟨fun k => s k * u, by simpa only [eq _ _ (has _)] using one⟩
  · obtain ⟨a, a', one, -, ha⟩ := padded_factors LA hT c2 r0 b3 (plain σ hσ)
    obtain ⟨b, b', -, one', hb⟩ := padded_factors LD hT' c3 r0 b4 (plain σ hσ)
    refine ⟨a, a', b', b, one, one', fun k => ⟨Moduli.theta_isHom ((ha k).1.1.mono k1), Moduli.theta_isHom ((ha k).2.1.mono k1),
      Moduli.theta_isHom ((hb k).2.1.mono k1), Moduli.theta_isHom ((hb k).1.1.mono k1)⟩, fun j k l => ?_⟩
    obtain ⟨⟨h1, s1, c1, e1⟩, h2, s2, c2, e2⟩ := ha l
    obtain ⟨⟨h3, s3, c3, e3⟩, h4, s4, c4, e4⟩ := hb j
    exact ⟨lin_conj ba bd (hf k).1 h2 h3 e2 e3 c2 c3 k2, lin_conj bd ba (hf' k).1 h4 h1 e4 e1 c4 c1 k3⟩
  · obtain ⟨u, unit⟩ := cas.unit
    obtain ⟨m, a, b, pos, le, sum, H⟩ := split f (fun k => u * t k) (fun k => (hf k).1.1) (by
      simp only [← Matrix.mul_assoc]; exact (P.sum u).trans unit)
    refine ⟨m, fun k => ((M.rational hg').gal σ y).val * tate T T' (a k) * ((M.rational hg).gal σ x)⁻¹.val,
      fun k => ((M.rational hg).gal σ x).val * tate T' T (b k) * ((M.rational hg').gal σ y)⁻¹.val, pos, le, ?_, fun k =>
      ⟨Moduli.theta_isHom (isHom_conj σ ((ba.isHomAt bd (hom (H k).1.1)).mono (H k).1.2)),
        Moduli.theta_isHom (isHom_conj σ ((bd.isHomAt ba (hom (H k).2.1)).mono (H k).2.2)), ?_⟩⟩
    · rw [← nsmul_one] at sum ⊢
      simpa only [tate, int_sum, int_mul, int_nsmul, int_one, Matrix.mul_assoc, inv_cancel, cancel_inv, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Units.mul_inv] using
        congrArg (fun z => ((M.rational hg').gal σ y).val * tate T' T' z * ((M.rational hg').gal σ y)⁻¹.val) sum
    · simp only [Matrix.mul_assoc, inv_cancel, Units.inv_mul, Matrix.mul_one]
      exact ⟨lin_tate (H k).1, lin_tate (H k).2⟩

variable {I : Index}

theorem exists_bound {α : Type} [Fintype α] {r : α → I → ℝ} (m : ∀ k, I.Moderate (r k)) :
    ∃ K, I.Moderate K ∧ ∀ i, 1 ≤ K i ∧ ∀ k, r k i ≤ K i :=
  ⟨_, (Index.Moderate.const 1).add (.sum (s := .univ) fun k _ => (m k).abs), fun i => ⟨le_add_of_nonneg_right (by positivity), fun k =>
    le_add_of_nonneg_of_le zero_le_one ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |r k i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)))⟩⟩

theorem modM_gens {J : Type} [Fintype J] {α : J → I → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} {β : J → I → Matrix (HomologyBasisIndex g') (HomologyBasisIndex g') ℤ}
    (a : ∀ j, HasModerateEntries (α j)) (b : ∀ j, HasModerateEntries (β j)) (k) : HasModerateEntries fun i => gens (α · i) (β · i) k := fun s t => by
  simp only [gens_apply, Int.cast_sum, Int.cast_mul]
  exact .sum fun j _ => (a j _ _).mul (b j _ _)

theorem seq_frames (H : Frames h c₀) {w : I → Weil h c₀} (m : I.Moderate fun i => (w i).p) : Seq fun i => H.D (w i) :=
  ⟨m, (H.moderate m).1, (H.moderate m).2.2.1⟩

variable (M hg') in
theorem Seq.relates (H : Frames h c₀) (hg : 0 < 8 * h) {w : I → Weil h c₀} {D : ∀ i, DeligneModule g' (w i).p (w i).P (w i).j}
    (d : Seq D) : ∃ n C K, I.Moderate K ∧ ∀ i, Relates M hg hg' (H.D (w i)) (D i) (Fin n) C (K i) := by
  have a := seq_frames H d.p
  let V (i) := adj (D i).ψ (D i).ψ (D i).F
  have mV : HasModerateEntries V := modM_mul (modM_mul d.inv (modM_transpose d.F)) d.ψ
  have c (i) := cas H (V := V i) (D i).root (int_inj (R := ℝ) (by
    rw [adj_linear rfl, int_mul, ← pol_ψ, Pol.int_adj, adj_F, ← nsmul_one (A := Matrix _ _ ℤ), int_nsmul, int_one, Nat.cast_smul_eq_nsmul]))
  have mα (j) : HasModerateEntries fun i => ca (w i) (H.D (w i)).F (H.V (w i)) j :=
    modM_smul (m := fun i => cond j.1 1 (-1) * (w i).P.coeff (h + j.2.1 + 1))
      (((Index.Moderate.const _).mul (d.coeff _)).congr (.of_forall fun _ => (Int.cast_mul _ _).symm))
      (modM_pow (A := fun i => cond j.1 (H.D (w i)).F (H.V (w i))) (by cases j.1; exacts [(H.moderate d.p).2.1, a.F]) _)
  have mβ (j : Ind h) : HasModerateEntries fun i => cb (D i).F (V i) j := modM_pow (by cases j.1; exacts [mV, d.F]) _
  obtain ⟨r₁, m1, b1⟩ := exists_bound fun k : HomologyBasisIndex (8 * h) × HomologyBasisIndex g' => a.norm d
    (f := fun i => gens (ca (w i) (H.D (w i)).F (H.V (w i))) (cb (D i).F (V i)) k)
    (modM_gens mα mβ k) (.of_forall fun i => (c i).lin _)
  obtain ⟨r₂, m2, b2⟩ := exists_bound fun k : HomologyBasisIndex g' × HomologyBasisIndex (8 * h) => d.norm a
    (f := fun i => gens (cb (D i).F (V i)) (ca (w i) (H.D (w i)).F (H.V (w i))) k)
    (modM_gens mβ mα k) (.of_forall fun i => (c i).lin' _)
  have max {a b : I → ℝ} : I.Moderate a → I.Moderate b → I.Moderate fun i => max (a i) (b i) :=
    fun ⟨s, a⟩ ⟨t, b⟩ => ⟨_, (a.mono (le_max_left s t)).max (b.mono (le_max_right s t))⟩
  have ex {a : I → ℝ} (m : I.Moderate a) : ∃ r, I.Moderate r ∧ ∀ i, a i ≤ r i := ⟨a, m, fun _ => le_rfl⟩
  obtain ⟨r, m, b⟩ := ex (max (max m1 m2) (max (moderate_factorBound (Fintype.card (HomologyBasisIndex (8 * h))) d.p)
    (moderate_factorBound (Fintype.card (HomologyBasisIndex g')) d.p)))
  obtain ⟨n, c1, c2, c3⟩ := ((eventually_ge_atTop (Fintype.card (HomologyBasisIndex (8 * h) × HomologyBasisIndex g'))).and
    ((eventually_ge_atTop (Fintype.card ((HomologyBasisIndex (8 * h) × HomologyBasisIndex (8 * h)) × HomologyBasisIndex (8 * h) × HomologyBasisIndex (8 * h)))).and
      (eventually_ge_atTop (Fintype.card ((HomologyBasisIndex g' × HomologyBasisIndex g') × HomologyBasisIndex g' × HomologyBasisIndex g'))))).exists
  rw [← Fintype.card_fin n] at c1 c2 c3
  obtain ⟨C, K₀, -, m0, split⟩ := a.splits d (Fin n)
  obtain ⟨K, mK, k⟩ := ex (max (max m m0) (max (.mul (.const (Fintype.card (HomologyBasisIndex (8 * h)))) (((m.mul m).mul m).pow 2))
    (.mul (.const (Fintype.card (HomologyBasisIndex g'))) (((m.mul m).mul m).pow 2))))
  simp only [max_le_iff] at b k
  refine ⟨n, C, K, mK, fun i => ?_⟩
  have r1 := (b1 i).1.trans (b i).1.1
  have KK := le_self_pow₀ (r1.trans (k i).1.1) two_ne_zero
  refine Lifts.relates (c i) c1 c2 c3 (zero_le_one.trans r1) (fun j => ((b1 i).2 j).trans (b i).1.1)
    (fun j => ((b2 i).2 j).trans (b i).1.2) (b i).2.1 (b i).2.2 (k i).1.1 ((k i).2.1.trans KK) ((k i).2.2.trans KK) fun f s x y => ?_
  obtain ⟨m, f, f', pos, le, rest⟩ := split i f s x y
  exact ⟨m, f, f', pos, le.trans (k i).1.2, rest⟩

theorem eventually_relates (M : Moduli ℓ) (H : Frames h c₀) (hg : 0 < 8 * h) (hg' : 0 < g') {w : I → Weil h c₀}
    {F ψ : I → Matrix (HomologyBasisIndex g') (HomologyBasisIndex g') ℤ} (mp : I.Moderate fun i => (w i).p) (mF : HasModerateEntries F) (mψ : HasModerateEntries ψ)
    (ex : ∀ᶠ i in I.𝒰, ∃ D : DeligneModule g' (w i).p (w i).P (w i).j, D.F = F i ∧ D.ψ = ψ i) :
    (∃ n C K, I.Moderate K ∧ ∀ᶠ i in I.𝒰, ∃ D, (D.F = F i ∧ D.ψ = ψ i) ∧ Relates M hg hg' (H.D (w i)) D (Fin n) C (K i)) ∧
    (∀ f : I → Matrix (HomologyBasisIndex g') (HomologyBasisIndex (8 * h)) ℤ, (∀ᶠ i in I.𝒰, F i * f i = f i * (H.D (w i)).F) →
      I.Moderate (fun i => nsq (H.D (w i)).ψ (ψ i) (f i)) → HasModerateEntries f) ∧
    ∀ f : I → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex g') ℤ, (∀ᶠ i in I.𝒰, (H.D (w i)).F * f i = f i * F i) →
      I.Moderate (fun i => nsq (ψ i) (H.D (w i)).ψ (f i)) → HasModerateEntries f := by
  classical
  obtain ⟨r, id, all⟩ : ∃ r : I → I, (∀ᶠ i in I.𝒰, r i = i) ∧
      ∀ i, ∃ D : DeligneModule g' (w (r i)).p (w (r i)).P (w (r i)).j, D.F = F (r i) ∧ D.ψ = ψ (r i) := by
    obtain ⟨S, mem, H⟩ := ex.exists_mem
    obtain ⟨i₀, h₀⟩ := nonempty_of_mem mem
    exact ⟨fun i => if i ∈ S then i else i₀, mem_of_superset mem fun i k => if_pos k, fun i => H _ (by dsimp only; split_ifs <;> assumption)⟩
  choose D hD using all
  have d : Seq (w := fun i => w (r i)) D := ⟨mp.congr (id.mono fun i e => by rw [e]),
    fun a b => (mF a b).congr (id.mono fun i e => by simp only [hD, e]), fun a b => (mψ a b).congr (id.mono fun i e => by simp only [hD, e])⟩
  have a := seq_frames H d.p
  have le {s t : ℝ} (e : t = s ^ 2) : s ≤ t + 1 := by nlinarith
  obtain ⟨n, C, K, m, rel⟩ := d.relates M hg' H hg
  refine ⟨⟨n, C, K, m, id.mono fun i e => ?_⟩, fun f lin m => a.modM d (m.abs.add (.const 1)) ?_,
    fun f lin m => d.modM a (m.abs.add (.const 1)) ?_⟩
  · exact (congrArg (fun j => ∃ D, (D.F = F j ∧ D.ψ = ψ j) ∧ Relates M hg hg' (H.D (w j)) D (Fin n) C (K i)) e).mp ⟨D i, hD i, rel i⟩
  all_goals
    filter_upwards [id, lin] with i e lin
    have e1 := congrArg (fun j => (H.D (w j)).F) e
    have e2 := congrArg (fun j => (H.D (w j)).ψ) e
    exact (and_iff_left_of_imp fun lin => le (.trans (by simp only [hD, e, e2]) (abs_nsq_eq_norm_sq lin))).2 (by simpa only [hD, e, e1] using lin)

end ShtukaTheory.Abelian.Order.Lifts
