import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.GaloisModel
import Mathlib
section
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace IntegralModelStableLattice
open AutomorphyLiftingStatement CharactersWithLocalConditions
variable {p : ℕ} [Fact p.Prime] {κ δ : Type} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]

theorem mem_Ol_iff_norm_le_one₂ (x : Ql p) : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm,
    NNReal.coe_one]

theorem norm_p_lt : ‖(p : Ql p)‖ < 1 := by
  have h := PadicAlgCl.valuation_coe (p := p) (p : Ql p)
  rw [← h, PadicAlgCl.valuation_p]
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  push_cast
  rw [div_lt_one (by linarith)]
  exact hp

theorem pow_mem (x : Ql p) : ∃ c : ℕ, (p : Ql p) ^ c * x ∈ Ol p := by
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (‖x‖ + 1) by positivity) (norm_p_lt (p := p))
  refine ⟨c, (mem_Ol_iff_norm_le_one₂ _).2 ?_⟩
  rw [norm_mul, norm_pow]
  have h1 : 0 ≤ ‖(p : Ql p)‖ ^ c := by positivity
  rw [lt_div_iff₀ (by positivity)] at hc
  nlinarith [norm_nonneg x]

theorem pow_mem' {x : Ql p} {c d : ℕ} (h : (p : Ql p) ^ c * x ∈ Ol p) (hd : c ≤ d) : (p : Ql p) ^ d * x ∈ Ol p := by
  have hp : (p : Ql p) ∈ Ol p := natCast_mem (Ol p) p
  rw [← Nat.add_sub_cancel' hd, pow_add, mul_comm ((p : Ql p) ^ c), mul_assoc]
  exact mul_mem (_root_.pow_mem hp _) h

def liftQ {α β : Type} (M : Matrix α β (Ol p)) : Matrix α β (Ql p) := M.map (algebraMap (Ol p) (Ql p))

theorem liftQ_mul {α β γ : Type} [Fintype β] (M : Matrix α β (Ol p)) (N : Matrix β γ (Ol p)) :
    liftQ (M * N) = liftQ M * liftQ N := Matrix.map_mul

theorem liftQ_one : liftQ (1 : Matrix κ κ (Ol p)) = 1 := Matrix.map_one _ (map_zero _) (map_one _)

theorem liftQ_inj {α β : Type} : Function.Injective (liftQ : Matrix α β (Ol p) → Matrix α β (Ql p)) :=
  Matrix.map_injective fun x y h => Subtype.ext h

def columnSpanLattice₂ (A : Matrix κ δ (Ql p)) : Submodule (Ol p) (κ → Ql p) :=
  Submodule.span (Ol p) (Set.range fun k a => A a k)

theorem torsion_columnSpanLattice_eq_bot (A : Matrix κ δ (Ql p)) : Submodule.torsion (Ol p) (columnSpanLattice₂ A) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
  have h0 : ((a : Ol p) : Ql p) ≠ 0 := fun h => nonZeroDivisors.ne_zero a.2 (Subtype.ext h)
  have h1 : ((a : Ol p) : Ql p) • (x : κ → Ql p) = 0 := by
    have := congrArg Subtype.val ha
    rw [Submonoid.smul_def, Submodule.coe_smul, Submodule.coe_zero] at this
    exact this
  rw [Submodule.mem_bot]
  exact Subtype.ext ((smul_eq_zero.1 h1).resolve_left h0)

theorem free_columnSpanLattice (A : Matrix κ δ (Ql p)) : Module.Free (Ol p) (columnSpanLattice₂ A) := by
  have : Module.Finite (Ol p) (columnSpanLattice₂ A) := Module.Finite.span_of_finite _ (Set.finite_range _)
  have : Module.Flat (Ol p) (columnSpanLattice₂ A) := (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).2 (torsion_columnSpanLattice_eq_bot A)
  exact Module.free_of_flat_of_isLocalRing

theorem col_mem {ι : Type} (A : Matrix κ δ (Ql p)) (b : Module.Basis ι (Ol p) (columnSpanLattice₂ A)) (x : columnSpanLattice₂ A) :
    (x : κ → Ql p) ∈ Submodule.span (Ql p) (Set.range fun i => (b i : κ → Ql p)) := by
  classical
  have hx := congrArg Subtype.val (b.linearCombination_repr x)
  rw [← hx, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Submodule.coe_smul]
  change ((b.repr x i : Ol p) : Ql p) • (b i : κ → Ql p) ∈ _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem span_top {ι : Type} (A : Matrix κ δ (Ql p)) (B : Matrix δ κ (Ql p)) (hAB : A * B = 1)
    (b : Module.Basis ι (Ol p) (columnSpanLattice₂ A)) : Submodule.span (Ql p) (Set.range fun i => (b i : κ → Ql p)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : y = ∑ k, (B *ᵥ y) k • fun a => A a k := by
    have e : y = A *ᵥ (B *ᵥ y) := by rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
    conv_lhs => rw [e]
    ext a
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hy]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  exact col_mem A b ⟨_, Submodule.subset_span ⟨k, rfl⟩⟩

theorem lin_indep {ι : Type} (A : Matrix κ δ (Ql p)) (b : Module.Basis ι (Ol p) (columnSpanLattice₂ A)) :
    LinearIndependent (Ql p) fun i => (b i : κ → Ql p) := by
  have h : LinearIndependent (Ol p) fun i => (b i : κ → Ql p) :=
    b.linearIndependent.map' (columnSpanLattice₂ A).subtype (Submodule.ker_subtype _)
  exact (LinearIndependent.iff_fractionRing (Ol p) (Ql p)).1 h

theorem fin_basis (A : Matrix κ δ (Ql p)) (B : Matrix δ κ (Ql p)) (hAB : A * B = 1) :
    Nonempty (Module.Basis (Fin (Fintype.card κ)) (Ol p) (columnSpanLattice₂ A)) := by
  have := free_columnSpanLattice A
  have : Module.Finite (Ol p) (columnSpanLattice₂ A) := Module.Finite.span_of_finite _ (Set.finite_range _)
  let b0 := Module.Free.chooseBasis (Ol p) (columnSpanLattice₂ A)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex (Ol p) (columnSpanLattice₂ A)) = Fintype.card κ := by
    let bq := Module.Basis.mk (lin_indep A b0) (span_top A B hAB b0).ge
    simpa using (Module.finrank_eq_card_basis bq).symm
  exact ⟨b0.reindex (Fintype.equivFinOfCardEq hcard)⟩

theorem stab {Γ : Type} [Group Γ] (W : Γ →* Matrix δ δ (Ol p)) (T : Γ →* Matrix κ κ (Ql p)) (A : Matrix κ δ (Ql p)) (g : Γ)
    (hs : A * liftQ (W g) = T g * A) : ∀ x ∈ columnSpanLattice₂ A, T g *ᵥ x ∈ columnSpanLattice₂ A := by
  have : columnSpanLattice₂ A ≤ (columnSpanLattice₂ A).comap (((T g).mulVecLin).restrictScalars (Ol p)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    change T g *ᵥ (fun a => A a k) ∈ columnSpanLattice₂ A
    have e : T g *ᵥ (fun a => A a k) = ∑ m, W g m k • fun a => A a m := by
      ext a
      have := congrFun (congrFun hs a) k
      simp only [Matrix.mul_apply] at this
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, ← this]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [liftQ, Algebra.smul_def, mul_comm]
    rw [e]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  exact fun x hx => this hx

theorem coord {ι : Type} [Fintype ι] (A : Matrix κ δ (Ql p)) (b : Module.Basis ι (Ol p) (columnSpanLattice₂ A)) (y : columnSpanLattice₂ A) :
    (y : κ → Ql p) = (Matrix.of fun a k => (b k : κ → Ql p) a) *ᵥ fun i => ((b.repr y i : Ol p) : Ql p) := by
  have hy := congrArg Subtype.val (b.sum_repr y)
  rw [Submodule.coe_sum] at hy
  ext a
  have ha := congrFun hy a
  rw [Finset.sum_apply] at ha
  rw [← ha]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul]
  change ((b.repr y i : Ol p) : Ql p) • (b i : κ → Ql p) a = _
  rw [smul_eq_mul, mul_comm]

end IntegralModelStableLattice
end NonPolarizableAndCovers.J
end
end
section
open scoped Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace IntegralModelOfSummand
open AutomorphyLiftingStatement CharactersWithLocalConditions NonPolarizableAndCovers.J.IntegralModelStableLattice
variable {p : ℕ} [Fact p.Prime] {κ δ : Type} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]

theorem core {Γ : Type} [Group Γ] (W : Γ →* Matrix δ δ (Ol p)) (T : Γ →* Matrix κ κ (Ql p))
    (P : Matrix κ δ (Ql p)) (S : Matrix δ κ (Ql p)) (hPS : P * S = 1) (hP : ∀ γ, P * liftQ (W γ) = T γ * P) :
    ∃ (V : Γ →* Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) (Ol p)) (X : Matrix (Fin (Fintype.card κ)) δ (Ol p))
      (Bm : Matrix κ (Fin (Fintype.card κ)) (Ql p)) (Bi : Matrix (Fin (Fintype.card κ)) κ (Ql p)),
      Bm * Bi = 1 ∧ Bi * Bm = 1 ∧ Bm * liftQ X = P ∧ (∀ γ, liftQ (V γ) = Bi * T γ * Bm) ∧ ∀ γ, X * W γ = V γ * X := by
  obtain ⟨b⟩ := fin_basis P S hPS
  let Bm : Matrix κ (Fin (Fintype.card κ)) (Ql p) := Matrix.of fun a k => (b k : κ → Ql p) a
  let X : Matrix (Fin (Fintype.card κ)) δ (Ol p) :=
    Matrix.of fun i k => b.repr ⟨fun a => P a k, Submodule.subset_span ⟨k, rfl⟩⟩ i
  have hX : Bm * liftQ X = P := by
    ext a k
    have := congrFun (coord P b ⟨fun a => P a k, Submodule.subset_span ⟨k, rfl⟩⟩) a
    refine Eq.trans ?_ this.symm
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, liftQ, Matrix.map_apply, X, Bm, Matrix.of_apply]
    rfl
  let Bi := liftQ X * S
  have hBB : Bm * Bi = 1 := by rw [← Matrix.mul_assoc, hX, hPS]
  have hBi : Bi * Bm = 1 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivFin κ)).1 hBB
  let Vf : Γ → Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) (Ol p) := fun γ =>
    Matrix.of fun i j => b.repr ⟨T γ *ᵥ (b j : κ → Ql p), stab W T P γ (hP γ) _ (b j).2⟩ i
  have hV : ∀ γ, Bm * liftQ (Vf γ) = T γ * Bm := fun γ => by
    ext a j
    have := congrFun (coord P b ⟨T γ *ᵥ (b j : κ → Ql p), stab W T P γ (hP γ) _ (b j).2⟩) a
    change _ = (T γ *ᵥ (b j : κ → Ql p)) a
    refine Eq.trans ?_ this.symm
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, liftQ, Matrix.map_apply, Vf, Bm, Matrix.of_apply]
    rfl
  have hV' : ∀ γ, liftQ (Vf γ) = Bi * T γ * Bm := fun γ => by
    rw [Matrix.mul_assoc, ← hV, ← Matrix.mul_assoc, hBi, Matrix.one_mul]
  let V : Γ →* Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) (Ol p) :=
    { toFun := Vf
      map_one' := liftQ_inj (by rw [hV', map_one, Matrix.mul_one, hBi, liftQ_one])
      map_mul' := fun x y => liftQ_inj (by
        rw [liftQ_mul, hV', hV', hV', map_mul]
        calc Bi * (T x * T y) * Bm = Bi * T x * (1 : Matrix κ κ (Ql p)) * T y * Bm := by
              rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Bi * T x * (Bm * Bi) * T y * Bm := by rw [hBB]
          _ = _ := by simp only [Matrix.mul_assoc]) }
  refine ⟨V, X, Bm, Bi, hBB, hBi, hX, hV', fun γ => liftQ_inj ?_⟩
  have h1 : Bm * liftQ (X * W γ) = Bm * liftQ (V γ * X) := by
    rw [liftQ_mul, liftQ_mul, ← Matrix.mul_assoc, hX, hP, ← Matrix.mul_assoc]
    change _ = Bm * liftQ (Vf γ) * liftQ X
    rw [hV, Matrix.mul_assoc, hX]
  have h2 := congrArg (Bi * ·) h1
  simp only [← Matrix.mul_assoc, hBi, Matrix.one_mul] at h2
  exact h2

end IntegralModelOfSummand
end NonPolarizableAndCovers.J
end
end
section
noncomputable section
namespace NonPolarizableAndCovers.J
namespace FaceIdealControl
variable {R R₁ R₂ T : Type} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing T]
theorem span_mul_le_p (P : ℕ) (h : R) (V : Ideal R) (e : ℕ) :
    (Ideal.span {(P : R) * h} * V) ^ e ≤ Ideal.span {(P : R) ^ e} := by
  rw [← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono (le_trans Ideal.mul_le_left ?_) e
  exact Ideal.span_singleton_le_span_singleton.2 (dvd_mul_right (P : R) h)
theorem map_span_mul_pow {Fh : Type} [FunLike Fh R T] [RingHomClass Fh R T] (f : Fh) (P : ℕ) (h : R) (V : Ideal R) (N : ℕ) :
    ((Ideal.span {(P : R) * h} * V) ^ N).map f = (Ideal.span {(P : T) * f h} * V.map f) ^ N := by
  rw [Ideal.map_pow, Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_mul, map_natCast]
theorem key_le (z y : T) (W : Ideal T) (N : ℕ) (hxy : y ^ N ∣ z) :
    Ideal.span {z} * W ^ N ≤ (Ideal.span {y} * W) ^ N := by
  rw [mul_pow, Ideal.span_singleton_pow]
  exact Ideal.mul_mono_left (Ideal.span_singleton_le_span_singleton.2 hxy)
theorem face_ideal {Fh F₁ F₂ : Type} [FunLike Fh R T] [RingHomClass Fh R T] [FunLike F₁ R₁ T] [RingHomClass F₁ R₁ T]
    [FunLike F₂ R₂ T] [RingHomClass F₂ R₂ T] (P : ℕ) (f : Fh) (i₁ : F₁) (i₂ : F₂) (h : R) (h₁ : R₁) (h₂ : R₂) (c₀ M : ℕ)
    (hg : i₁ h₁ * i₂ h₂ ∣ (P : T) ^ c₀ * f h ^ M) (V : Ideal R) (V₁ : Ideal R₁) (V₂ : Ideal R₂)
    (hV : V.map f ≤ V₁.map i₁ ⊔ V₂.map i₂) (N₁ N₂ e r : ℕ) :
    (Ideal.span {(P : R) * h} * V) ^ (e + r * ((c₀ + M + 1) * (N₁ + N₂))) ≤ Ideal.span {(P : R) ^ e} *
      ((((Ideal.span {(P : R₁) * h₁} * V₁) ^ N₁).map i₁ ⊔ ((Ideal.span {(P : R₂) * h₂} * V₂) ^ N₂).map i₂).comap f) ^ r := by
  rw [pow_add, pow_mul']
  refine Ideal.mul_mono (span_mul_le_p P h V e) (Ideal.pow_right_mono ?_ r)
  rw [← Ideal.map_le_iff_le_comap, map_span_mul_pow, map_span_mul_pow, map_span_mul_pow]
  set L := c₀ + M + 1
  set x : T := (P : T) * f h
  have hd : ∀ z : T, z ∣ (P : T) ^ c₀ * f h ^ M → (P : T) * z ∣ x ^ L := by
    intro z hz
    have e1 : x ^ L = ((P : T) * ((P : T) ^ c₀ * f h ^ M)) * ((P : T) ^ (L - c₀ - 1) * f h ^ (L - M)) := by
      simp only [x, mul_pow]
      have a1 : L = 1 + c₀ + (L - c₀ - 1) := by omega
      have a2 : L = M + (L - M) := by omega
      conv_lhs => rw [show (P : T) ^ L = (P : T) ^ (1 + c₀ + (L - c₀ - 1)) from by rw [← a1]]
      conv_lhs => rw [show f h ^ L = f h ^ (M + (L - M)) from by rw [← a2]]
      ring
    rw [e1]
    exact Dvd.dvd.mul_right (mul_dvd_mul_left _ hz) _
  have h1 : (P : T) * i₁ h₁ ∣ x ^ L := hd _ ((dvd_mul_right _ _).trans hg)
  have h2 : (P : T) * i₂ h₂ ∣ x ^ L := hd _ ((dvd_mul_left _ _).trans hg)
  calc (Ideal.span {x} * V.map f) ^ (L * (N₁ + N₂))
      ≤ Ideal.span {x ^ (L * (N₁ + N₂))} * (V₁.map i₁ ⊔ V₂.map i₂) ^ (L * (N₁ + N₂)) := by
        rw [mul_pow, Ideal.span_singleton_pow]
        exact Ideal.mul_mono_right (Ideal.pow_right_mono hV _)
    _ ≤ Ideal.span {x ^ (L * (N₁ + N₂))} * (V₁.map i₁ ^ N₁ ⊔ V₂.map i₂ ^ N₂) := by
        refine Ideal.mul_mono_right (le_trans (Ideal.pow_le_pow_right ?_) Ideal.sup_pow_add_le_pow_sup_pow)
        exact Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ _ := by
        rw [Ideal.mul_sup, pow_mul]
        refine sup_le_sup (key_le _ _ _ _ ?_) (key_le _ _ _ _ ?_)
        · exact (pow_dvd_pow_of_dvd h1 N₁).trans (pow_dvd_pow _ (Nat.le_add_right _ _))
        · exact (pow_dvd_pow_of_dvd h2 N₂).trans (pow_dvd_pow _ (Nat.le_add_left _ _))
end FaceIdealControl
end NonPolarizableAndCovers.J
end
end
section
noncomputable section
namespace NonPolarizableAndCovers.J
namespace InteriorIdealPowers
variable {R : Type} [CommRing R]
theorem sup_pow_le (L : ℕ → Ideal R) (N : ℕ) (s : Finset ℕ) :
    (⨆ i ∈ s, L i) ^ (s.card * N + 1) ≤ ⨆ i ∈ s, L i ^ N := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.iSup_insert, Finset.card_insert_of_notMem ha,
      show (s.card + 1) * N + 1 = N + (s.card * N + 1) by ring]
    exact le_trans Ideal.sup_pow_add_le_pow_sup_pow (sup_le_sup le_rfl ih)
theorem int_ideal (P : ℕ) (h : R) (Ann Z : Ideal R) (l N Lc : ℕ) (hl : 0 < l) (hLc : 0 < Lc) (g : ℕ → R)
    (L : ℕ → Ideal R) (hK : ∀ i ∈ Finset.range l, (Ideal.span {(P : R) * g i} * L i) ^ N ≤ Ann)
    (hZ : Z ≤ ⨆ i ∈ Finset.range l, L i) (hd : ∀ i ∈ Finset.range l, (P : R) * g i ∣ ((P : R) * h) ^ Lc) :
    (Ideal.span {(P : R) * h} * Z) ^ (Lc * (l * N + 1)) ≤ Ann := by
  set K := l * N + 1
  set y := (((P : R) * h) ^ Lc) ^ K
  have e1 : (Ideal.span {(P : R) * h} * Z) ^ (Lc * K) ≤ Ideal.span {y} * (⨆ i ∈ Finset.range l, L i) ^ K := by
    rw [mul_pow, Ideal.span_singleton_pow, pow_mul]
    refine Ideal.mul_mono_right (le_trans (Ideal.pow_le_pow_right ?_) (Ideal.pow_right_mono hZ K))
    exact Nat.le_mul_of_pos_left _ hLc
  refine le_trans e1 ?_
  rw [Ideal.span_singleton_mul_le_iff]
  intro z hz
  have hz' := sup_pow_le L N (Finset.range l) (by rwa [Finset.card_range])
  have hT : (⨆ i ∈ Finset.range l, L i ^ N) ≤ Submodule.comap (LinearMap.mulLeft R y) Ann := by
    refine iSup₂_le fun i hi => ?_
    intro w hw
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
    obtain ⟨c, hc⟩ : ((P : R) * g i) ^ N ∣ y :=
      (pow_dvd_pow_of_dvd (hd i hi) N).trans (pow_dvd_pow _ (Nat.le_succ_of_le (Nat.le_mul_of_pos_left N hl)))
    rw [hc, mul_comm _ c, mul_assoc]
    refine Ann.mul_mem_left c (hK i hi ?_)
    rw [mul_pow, Ideal.span_singleton_pow]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hw
  have := hT hz'
  rwa [Submodule.mem_comap, LinearMap.mulLeft_apply] at this
end InteriorIdealPowers
end NonPolarizableAndCovers.J
end
end
