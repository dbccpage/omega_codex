import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.PeriodMatrixBasisChange
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.BlockTriangularMatrices

noncomputable section

open PeriodRingTheory Matrix Filter Topology FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.CMFields.Above

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace Flag

variable {k B : Type} [Field k] [CommRing B] [Algebra k B] {r : ℕ} {S : Submonoid B} {I : Ideal B} {lam : Fin r → ℕ}
  {A : Matrix (Fin r) (Fin r) B}

variable (S) in
def killed : Ideal B where
  carrier := {z | ∃ η ∈ S, η * z = 0}
  zero_mem' := ⟨1, S.one_mem, mul_zero _⟩
  add_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    exact ⟨s * t, S.mul_mem hs ht, by linear_combination t * ha + s * hb⟩
  smul_mem' := by
    rintro c a ⟨s, hs, ha⟩
    exact ⟨s, hs, by rw [smul_eq_mul]; linear_combination c * ha⟩

theorem mem_killed {z : B} : z ∈ killed S ↔ ∃ η ∈ S, η * z = 0 := Iff.rfl

theorem mem_killed_of_mul {η z : B} (mem : η ∈ S) (h : η * z ∈ killed S) : z ∈ killed S := by
  obtain ⟨s, hs, zero⟩ := mem_killed.1 h
  exact mem_killed.2 ⟨s * η, S.mul_mem hs mem, by rw [mul_assoc, zero]⟩

theorem exists_common {n : Type} [Fintype n] {z : n → B} (h : ∀ i, z i ∈ killed S) : ∃ η ∈ S, ∀ i, η * z i = 0 := by
  choose s mem zero using fun i => mem_killed.1 (h i)
  refine ⟨∏ i, s i, S.prod_mem fun i _ => mem i, fun i => ?_⟩
  obtain ⟨c, eq⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
  rw [eq]
  linear_combination c * zero i

variable (A) in
def comb (y : Fin r → k) (a : Fin r) : B := ∑ c, y c • A a c

theorem comb_mul_map (T : Matrix (Fin r) (Fin r) k) (y : Fin r → k) (a : Fin r) :
    comb (A * T.map (algebraMap k B)) y a = comb A (T *ᵥ y) a := by
  simp only [comb, Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec, dotProduct, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Algebra.smul_def, _root_.map_mul]
  ring

theorem comb_mul (C : Matrix (Fin r) (Fin r) B) (y : Fin r → k) (a : Fin r) : comb (C * A) y a = ∑ d, C a d * comb A y d := by
  simp only [comb, Matrix.mul_apply, Finset.smul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => (mul_smul_comm _ _ _).symm

theorem comb_map (f : B →ₗ[k] B) (y : Fin r → k) (a : Fin r) : comb (A.map f) y a = f (comb A y a) := by
  rw [comb, comb, _root_.map_sum]
  exact Finset.sum_congr rfl fun c _ => (f.map_smul (y c) (A a c)).symm

theorem comb_smul (η : B) (y : Fin r → k) (a : Fin r) : comb (η • A) y a = η * comb A y a := by
  rw [comb, comb, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => (mul_smul_comm (y c) η (A a c)).symm

theorem comb_single (a b : Fin r) : comb A (Pi.single b (1 : k)) a = A a b := by
  rw [comb, Finset.sum_eq_single b (fun c _ ne => by rw [Pi.single_eq_of_ne ne, zero_smul]) (fun h => absurd (Finset.mem_univ b) h),
    Pi.single_eq_same, one_smul]

theorem smul_column_eq_zero (η : B) (y : Fin r → k) :
    η • (A * (replicateCol Unit y).map (algebraMap k B)) = 0 ↔ ∀ a, η * comb A y a = 0 := by
  have entry (a : Fin r) (i : Unit) : (η • (A * (replicateCol Unit y).map (algebraMap k B))) a i = η * comb A y a := by
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, comb]
    exact congrArg (η * ·) (Finset.sum_congr rfl fun c _ => by rw [Algebra.smul_def, mul_comm]; rfl)
  exact ⟨fun h a => (entry a ()).symm.trans (congrFun₂ h a ()), fun h => Matrix.ext fun a i => (entry a i).trans (h a)⟩

variable (k I lam A) in
def filtration (n : ℕ) : Submodule k (Fin r → k) where
  carrier := {y | ∀ a, n < lam a → comb A y a ∈ I}
  zero_mem' a _ := by simp [comb]
  add_mem' {y z} hy hz a lt := by
    have : comb A (y + z) a = comb A y a + comb A z a := by simp only [comb, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [this]
    exact I.add_mem (hy a lt) (hz a lt)
  smul_mem' c y hy a lt := by
    have : comb A (c • y) a = algebraMap k B c * comb A y a := by
      simp only [comb, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Algebra.smul_def (A := B), _root_.map_mul, mul_assoc]
    rw [this]
    exact I.mul_mem_left _ (hy a lt)

theorem mem_filtration {n : ℕ} {y : Fin r → k} : y ∈ filtration k I lam A n ↔ ∀ a, n < lam a → comb A y a ∈ I := Iff.rfl

theorem keeps {C : Matrix (Fin r) (Fin r) B} (tri : IsTri lam lam C) {f : B →ₗ[k] B} (hf : ∀ z ∈ I, f z ∈ I)
    {T : Matrix (Fin r) (Fin r) k} (eq : C * A.map f = A * T.map (algebraMap k B)) (n : ℕ) :
    ∀ y ∈ filtration k I lam A n, T *ᵥ y ∈ filtration k I lam A n := fun y hy => mem_filtration.2 fun a lt => by
  rw [← comb_mul_map, ← eq, comb_mul]
  refine I.sum_mem fun d _ => ?_
  rcases lt_or_ge (lam d) (lam a) with low | high
  · rw [tri a d low, zero_mul]
    exact I.zero_mem
  · rw [comb_map]
    exact I.mul_mem_left _ (hf _ (mem_filtration.1 hy d (lt.trans_le high)))

theorem keeps_inv {W : Submodule k (Fin r → k)} {T T' : Matrix (Fin r) (Fin r) k} (one : T' * T = 1) (h : ∀ y ∈ W, T *ᵥ y ∈ W) :
    ∀ y ∈ W, T' *ᵥ y ∈ W := by
  intro y hy
  have back (z : Fin r → k) : T' *ᵥ (T *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, one, Matrix.one_mulVec]
  have inj : Function.Injective (T.mulVecLin.restrict (p := W) (q := W) h) := fun a b eq => Subtype.ext <| by
    have : T *ᵥ a.1 = T *ᵥ b.1 := congrArg Subtype.val eq
    rw [← back a.1, this, back]
  obtain ⟨z, eq⟩ := LinearMap.injective_iff_surjective.1 inj ⟨y, hy⟩
  have : T *ᵥ z.1 = y := congrArg Subtype.val eq
  rw [← this, back]
  exact z.2

theorem exists_adapted (pos : ∀ a, 0 < lam a) (free : ∀ η ∈ S, ∀ y : Fin r → k, (∀ a, η * comb A y a = 0) → y = 0) :
    ∃ (Q : GL (Fin r) k) (μ : Fin r → ℕ), ∃ η ∈ S, IsAdapted (filtration k (killed S) lam A) Q μ ∧
      IsTri lam μ (η • (A * Q.val.map (algebraMap k B))) ∧
      ∀ η' ∈ S, ∀ y : Fin r → k, (∀ a, η' * comb (grade lam μ (η • (A * Q.val.map (algebraMap k B)))) y a = 0) → y = 0 := by
  have mono : Monotone (filtration k (killed S) lam A) := fun m n le y hy =>
    mem_filtration.2 fun a lt => mem_filtration.1 hy a (le.trans_lt lt)
  have top : filtration k (killed S) lam A (Finset.univ.sup lam) = ⊤ := eq_top_iff.2 fun y _ =>
    mem_filtration.2 fun a lt => absurd (Finset.le_sup (f := lam) (Finset.mem_univ a)) (not_le.2 lt)
  have bot : filtration k (killed S) lam A 0 = ⊥ := (Submodule.eq_bot_iff _).2 fun y hy => by
    obtain ⟨η, mem, zero⟩ := exists_common fun a => mem_filtration.1 hy a (pos a)
    exact free η mem y zero
  obtain ⟨Q, μ, ad⟩ := exists_isAdapted mono top
  have iff (i : ℕ) (y : Fin r → k) :
      (∀ a, i < lam a → comb (A * Q.val.map (algebraMap k B)) y a ∈ killed S) ↔ ∀ b, i < μ b → y b = 0 := by
    simp only [comb_mul_map]
    exact ad i y
  refine ⟨Q, μ, ?_⟩
  generalize A * Q.val.map (algebraMap k B) = D at iff ⊢
  obtain ⟨η, mem, zero⟩ := exists_common (S := S) (n := {p : Fin r × Fin r // μ p.2 < lam p.1}) (z := fun p => D p.1.1 p.1.2) fun p => by
    have := (iff (μ p.1.2) (Pi.single p.1.2 1)).2 (fun b lt => Pi.single_eq_of_ne (fun eq => by rw [eq] at lt; exact lt_irrefl _ lt) _) p.1.1 p.2
    rwa [comb_single] at this
  have tri : IsTri lam μ (η • D) := fun a b lt => zero ⟨(a, b), lt⟩
  refine ⟨η, mem, ad, tri, fun η' mem' y hy => funext fun b => ?_⟩
  have level := ad.pos bot b
  have := (iff (μ b - 1) fun c => if μ b = μ c then y c else 0).1 (fun a lt => ?_) b (by omega)
  · rwa [if_pos rfl] at this
  refine mem_killed_of_mul mem ?_
  rw [← comb_smul]
  rcases (show μ b = lam a ∨ μ b < lam a by omega) with eq | high
  · refine mem_killed.2 ⟨η', mem', (congrArg (η' * ·) ?_).trans (hy a)⟩
    refine Finset.sum_congr rfl fun c _ => ?_
    beta_reduce
    rw [grade_apply, eq]
    by_cases same : lam a = μ c
    · rw [if_pos same, if_pos same]
    · rw [if_neg same, if_neg same, zero_smul, smul_zero]
  · refine (killed S).sum_mem fun c _ => ?_
    beta_reduce
    by_cases same : μ b = μ c
    · rw [tri a c (same ▸ high), smul_zero]
      exact (killed S).zero_mem
    · rw [if_neg same, zero_smul]
      exact (killed S).zero_mem

def point (ℓ : ℕ) [Fact ℓ.Prime] : Submonoid (PeriodRing ℓ) where
  carrier := {η | η ∈ constants ℓ ∧ value ℓ η = 1}
  one_mem' := ⟨one_mem _, value_one⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [value_mul a.1 b.1, a.2, b.2, one_mul]⟩

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem der_mem : ∀ z ∈ killed (point ℓ), der ℓ z ∈ killed (point ℓ) := fun z h => by
  obtain ⟨η, mem, zero⟩ := mem_killed.1 h
  refine mem_killed.2 ⟨η, mem, ?_⟩
  have := der_mul η z
  rw [zero, _root_.map_zero, der_constant mem.1, zero_mul, zero_add] at this
  exact this.symm

theorem weil_mem {j : ℕ} {g : GalK ℚ_[ℓ]} (w : IsWeil j g) :
    ∀ z ∈ killed (point ℓ), (weil j g).toLinearMap z ∈ killed (point ℓ) := fun z h => by
  obtain ⟨η, mem, zero⟩ := mem_killed.1 h
  refine mem_killed.2 ⟨η, mem, ?_⟩
  have := _root_.map_mul (weil j g) η z
  rw [zero, _root_.map_zero, w.constant mem.1] at this
  exact this.symm

theorem up_eq {m n : Type} (T : Matrix m n (PadicAlgCl ℓ)) : up T = T.map (algebraMap (PadicAlgCl ℓ) (PeriodRing ℓ)) :=
  Matrix.ext fun a b => up_apply T a b

end Flag

variable {ℓ r : ℕ} [Fact ℓ.Prime] {x : WeilDeligneTheory.Pt} {M : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r}
  {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ} {A : Matrix (Fin r) (Fin r) (PeriodRing ℓ)}

theorem exists_triangular {lam : Fin r → ℕ} (pos : ∀ a, 0 < lam a) (tri : ∀ g, IsTri lam lam (M g)) (h : IsPeriodsOf M V e A) :
    ∃ (Q : GL (Fin r) (PadicAlgCl ℓ)) (μ : Fin r → ℕ) (V' : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r) (A' : Matrix (Fin r) (Fin r) (PeriodRing ℓ)),
      (∀ φ, V'.ρ φ = (Q⁻¹).val * V.ρ φ * Q.val) ∧ V'.N = (Q⁻¹).val * V.N * Q.val ∧ IsPeriodsOf M V' e A' ∧
      IsTri lam μ A' ∧ (∀ φ, IsTri μ μ (V'.ρ φ)) ∧ IsTri μ μ V'.N ∧
      ∀ η ∈ constants ℓ, value ℓ η = 1 → ∀ y : Fin r → PadicAlgCl ℓ, η • (grade lam μ A' * up (replicateCol Unit y)) = 0 → y = 0 := by
  obtain ⟨Q, μ, η, mem, ad, triA, free⟩ := Flag.exists_adapted (k := PadicAlgCl ℓ) (S := Flag.point ℓ) (A := A) pos fun η mem y zero =>
    h.free η mem.1 mem.2 y (by rw [Flag.up_eq]; exact (Flag.smul_column_eq_zero η y).2 zero)
  rw [← Flag.up_eq] at triA free
  obtain ⟨V', hρ, hN, periods⟩ := periods_right h Q
  refine ⟨Q, μ, V', η • (A * up Q.val), hρ, hN, periods_smul periods mem.1 mem.2, triA, fun φ => ?_, ?_, fun η' const val y zero => ?_⟩
  · rw [hρ]
    refine ad.isTri fun i => ?_
    obtain ⟨ψ, g, j, side, lifts, degree⟩ := exists_lift_or h.mem_iff φ
    have eq := h.weil_eq ψ g j lifts degree
    rw [Flag.up_eq, Flag.up_eq] at eq
    have keeps := Flag.keeps ((tri (Periods.restrict e g)).map (_root_.map_zero (algebraMap (PadicAlgCl ℓ) (PeriodRing ℓ)))) (Flag.weil_mem (isWeil_of_along h.mem_iff lifts degree)) eq i
    rcases side with rfl | rfl
    · exact keeps
    · exact Flag.keeps_inv ((_root_.map_mul V.ρ φ φ⁻¹).symm.trans (by rw [mul_inv_cancel, _root_.map_one])) keeps
  · rw [hN]
    have eq := h.der_eq
    rw [Flag.up_eq] at eq
    exact ad.isTri fun i => Flag.keeps isTri_one Flag.der_mem ((Matrix.one_mul _).trans eq) i
  · rw [Flag.up_eq (replicateCol Unit y)] at zero
    exact free η' ⟨const, val⟩ y ((Flag.smul_column_eq_zero η' y).1 zero)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
