import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.AbstractAnnuli
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C.PhiModuleMorphism
noncomputable section
variable {p : ℕ} {F : Type} [NormedField F]

section one
variable (A : AnnulusRings p F)

theorem uniformizerPow_mul (a b : ℤ) : A.pw a * A.pw b = A.pw (a + b) := by
  simp only [AnnulusRings.pw, zpow_add, Units.val_mul, map_mul]

theorem uniformizerPow_zero₂ : A.pw 0 = 1 := by simp [AnnulusRings.pw]

theorem isUnit_uniformizerPow (a : ℤ) : IsUnit (A.pw a) :=
  IsUnit.of_mul_eq_one (A.pw (-a)) (by rw [uniformizerPow_mul]; simp [uniformizerPow_zero₂])

variable {A}

theorem homo_comp {n m l : ℕ} {𝒜 : Matrix (Fin n) (Fin n) A.B1}
    {𝒜' : Matrix (Fin m) (Fin m) A.B1} {𝒜'' : Matrix (Fin l) (Fin l) A.B1}
    {U : Matrix (Fin m) (Fin n) A.B} {V : Matrix (Fin l) (Fin m) A.B}
    (hU : A.Homo 𝒜 𝒜' U) (hV : A.Homo 𝒜' 𝒜'' V) : A.Homo 𝒜 𝒜'' (V * U) := by
  unfold AnnulusRings.Homo at *
  rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, hV, Matrix.mul_assoc, hU,
    Matrix.mul_assoc]

def columnMatrix₅ {R : Type} {n : ℕ} (x : Fin n → R) : Matrix (Fin n) (Fin 1) R :=
  Matrix.of fun i _ => x i

theorem sect_iff {n : ℕ} {𝒜 : Matrix (Fin n) (Fin n) A.B1} {c : ℤ} {x : Fin n → A.B} :
    A.Sect 𝒜 c x ↔ A.Homo (A.line c) 𝒜 (columnMatrix₅ x) := by
  unfold AnnulusRings.Sect AnnulusRings.Homo AnnulusRings.line columnMatrix₅
  constructor
  · intro h
    ext i j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have := congrFun h i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using this
  · intro h
    funext i
    have := congrFun (congrFun h i) 0
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using this

theorem sect_twist {n : ℕ} {𝒜 : Matrix (Fin n) (Fin n) A.B1} {c k : ℤ} {x : Fin n → A.B}
    (h : A.Sect (A.pw (-k) • 𝒜) c x) : A.Sect 𝒜 (c - k) x := by
  unfold AnnulusRings.Sect at *
  rw [Matrix.smul_mulVec] at h
  have h2 := congrArg (fun v => A.pw k • v) h
  simp only [smul_smul, uniformizerPow_mul] at h2
  simpa [uniformizerPow_zero₂, sub_eq_add_neg, add_comm] using h2

end one

section ext
variable {A A' : AnnulusRings p F} {m : ℕ} (X : RootExtensionData A A' m)
include X

theorem frobenius_extension_comm (f : A.B) : A'.fa (X.β f) = X.β1 (A.fa f) := by
  simp [AnnulusRings.fa, X.a2, X.φ]

theorem extension_uniformizerPow (k : ℤ) : X.β1 (A.pw k) = A'.pw (m * k) := by
  have hu : Units.map (X.β : A.B →* A'.B) A.π = A'.π ^ m := by
    ext; simpa using X.π
  have h2 : X.β ((A.π ^ k : A.Bˣ) : A.B) = ((A'.π ^ ((m : ℤ) * k) : A'.Bˣ) : A'.B) := by
    have h3 := congrArg (fun u : A'.Bˣ => (u : A'.B))
      (map_zpow (Units.map (X.β : A.B →* A'.B)) A.π k)
    rw [hu, ← zpow_natCast, ← zpow_mul] at h3
    exact h3
  simp only [AnnulusRings.pw, ← X.a1, h2]

theorem beta_inj : Function.Injective X.β := by
  have hn : ∀ f, ‖X.β f‖ = ‖f‖ := fun f => by
    rw [A'.nm, A.nm, X.a1, X.a2, X.n1, X.n2]
  refine (injective_iff_map_eq_zero X.β).2 fun f hf => ?_
  have := hn f
  rw [hf, norm_zero] at this
  exact norm_eq_zero.1 this.symm

theorem homo_map {n l : ℕ} {𝒜 : Matrix (Fin n) (Fin n) A.B1}
    {𝒜' : Matrix (Fin l) (Fin l) A.B1} {U : Matrix (Fin l) (Fin n) A.B}
    (h : A.Homo 𝒜 𝒜' U) : A'.Homo (𝒜.map X.β1) (𝒜'.map X.β1) (U.map X.β) := by
  unfold AnnulusRings.Homo at *
  have e1 : (U.map X.β).map A'.fa = (U.map A.fa).map X.β1 := by
    ext i j; simp [frobenius_extension_comm X]
  have e2 : (U.map X.β).map A'.a1 = (U.map A.a1).map X.β1 := by
    ext i j; simp [X.a1]
  rw [e1, e2, ← Matrix.map_mul, ← Matrix.map_mul, h]

theorem line_map (k : ℤ) : (A.line k).map X.β1 = A'.line (m * k) := by
  unfold AnnulusRings.line
  ext i j
  by_cases h : i = j
  · subst h; simp [extension_uniformizerPow X, mul_neg]
  · simp [h]

theorem sect_map {n : ℕ} {𝒜 : Matrix (Fin n) (Fin n) A.B1} {c : ℤ} {x : Fin n → A.B}
    (h : A.Sect 𝒜 c x) : A'.Sect (𝒜.map X.β1) (m * c) (fun i => X.β (x i)) := by
  rw [sect_iff] at *
  have := homo_map X h
  rw [line_map X] at this
  exact this

theorem shortExact_baseChange {k n l : ℕ} {𝒦 : Matrix (Fin k) (Fin k) A.B1} {𝒜 : Matrix (Fin n) (Fin n) A.B1}
    {𝒬 : Matrix (Fin l) (Fin l) A.B1} {I : Matrix (Fin n) (Fin k) A.B}
    {Q : Matrix (Fin l) (Fin n) A.B} (h : A.IsShortExactPhiModules 𝒦 𝒜 𝒬 I Q) :
    A'.IsShortExactPhiModules (𝒦.map X.β1) (𝒜.map X.β1) (𝒬.map X.β1) (I.map X.β) (Q.map X.β) := by
  obtain ⟨h1, h2, R, S, a, b, c, d, e⟩ := h
  refine ⟨homo_map X h1, homo_map X h2, R.map X.β, S.map X.β, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, a, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, b, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, c]; ext i j; simp
  · rw [← Matrix.map_mul, d]; ext i j; simp
  · rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), e,
      Matrix.map_one _ (map_zero _) (map_one _)]

end ext
end
end PhiModuleTheory.C.PhiModuleMorphism
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C.ColumnSection
open PhiModuleTheory.C.PhiModuleMorphism
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

omit [Fact p.Prime] [IsUltrametricDist F] [IsAlgClosed F] [CharP F p] in
theorem colm_column_eq_self {R : Type} {n : ℕ} (Z : Matrix (Fin n) (Fin 1) R) :
    columnMatrix₅ (fun i => Z i 0) = Z := by
  ext i j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rfl

omit [Fact p.Prime] [IsUltrametricDist F] [IsAlgClosed F] [CharP F p] in
theorem sect_of_col {A : AnnulusRings p F} {n : ℕ} {𝒜 : Matrix (Fin n) (Fin n) A.B1} {c : ℤ}
    {Z : Matrix (Fin n) (Fin 1) A.B} (h : A.Homo (A.line c) 𝒜 Z) :
    A.Sect 𝒜 c (fun i => Z i 0) := by
  rw [sect_iff, colm_column_eq_self]
  exact h

omit [Fact p.Prime] [IsUltrametricDist F] [IsAlgClosed F] [CharP F p] in
theorem smul_one_map {R S : Type} [CommRing R] [CommRing S] {k : ℕ} (f : R →+* S) (d : R) :
    (d • (1 : Matrix (Fin k) (Fin k) R)).map f = f d • (1 : Matrix (Fin k) (Fin k) S) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem push_sub (hI : T.AnnulusIndexTheory p F) (hO : T.PhiModuleDegreeTheorem p F) (hP : T.PushforwardBaseChangeTheorem p F) (hS : T.PhiModuleRankStatement p F)
    {A A' : AnnulusRings p F} {m' : ℕ} (Y : RootExtensionData A A' m') {n : ℕ} {𝒜 : T.AnnulusSquareMatrix A n}
    (hu : IsUnit 𝒜.det) {c' : ℤ} {x : Fin n → A'.B} (hx : x ≠ 0)
    (hs : A'.Sect (𝒜.map Y.β1) c' x) :
    ∃ (ν : ℕ) (D : ℤ), 0 < ν ∧ ν ≤ n ∧ c' * ν ≤ m' * D ∧
      ∀ (A1 : AnnulusRings p F) (X1 : RootExtensionData A A1 ν), ∃ y, y ≠ 0 ∧ A1.Sect (𝒜.map X1.β1) D y := by
  obtain ⟨U, hU0, hU⟩ := (hP A A' m' Y).hom n 𝒜 c' x hx hs
  have hdet := ((hP A A' m' Y).det c').1
  obtain ⟨ν, 𝒞, S, I, S', I', d, hC, rfl, hS1, hI1, hSS, hd, hII, hνm, hνn⟩ :=
    (hO A).img m' n (A.push m' c') 𝒜 U hdet hu hU
  have hν : 0 < ν := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    apply hU0
    ext i j
    simp [Matrix.mul_apply]
  refine ⟨ν, A.phiModuleDegree 𝒞, hν, hνn, (hP A A' m' Y).quo ν 𝒞 c' S S' hC hS1 hSS, fun A1 X1 => ?_⟩
  haveI := (hI A1).dom
  have hb := (hP A A1 ν X1).bc ν 𝒞 hC
  have ht := (hO A1).twist ν (𝒞.map X1.β1) (-(A.phiModuleDegree 𝒞)) hb.1
  obtain ⟨z, hz0, hz⟩ := hS ν A1 _ hν ht.1 (by rw [ht.2, hb.2]; simp)
  have hz3 : A1.Sect (𝒞.map X1.β1) (A.phiModuleDegree 𝒞) z := by simpa using sect_twist hz
  have h4 := homo_comp (sect_iff.1 hz3) (homo_map X1 hI1)
  refine ⟨fun i => (I.map X1.β * columnMatrix₅ z) i 0, ?_, sect_of_col h4⟩
  intro h0
  have h5 : I.map X1.β * columnMatrix₅ z = 0 := by
    ext i j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact congrFun h0 i
  have h6 : I'.map X1.β * (I.map X1.β * columnMatrix₅ z) = X1.β d • columnMatrix₅ z := by
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, hII, smul_one_map, Matrix.smul_mul, Matrix.one_mul]
  rw [h5, Matrix.mul_zero] at h6
  have hd' : X1.β d ≠ 0 := fun h => hd (beta_inj X1 (by rw [h, map_zero]))
  apply hz0
  funext i
  have h7 := congrFun (congrFun h6 i) 0
  simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, columnMatrix₅, Matrix.of_apply] at h7
  exact (mul_eq_zero.1 h7.symm).resolve_left hd'

theorem top_sect (hB : T.LineSlopesBounded p F) (hP : T.PushforwardBaseChangeTheorem p F) {A A' : AnnulusRings p F} {m : ℕ} (X : RootExtensionData A A' m)
    {n : ℕ} (hn : 0 < n) {𝒜 : T.AnnulusSquareMatrix A n} (hu : IsUnit 𝒜.det) :
    ∃ (c : ℤ) (x : Fin n → A'.B), x ≠ 0 ∧ A'.Sect (𝒜.map X.β1) c x ∧
      ∀ c' x', x' ≠ 0 → A'.Sect (𝒜.map X.β1) c' x' → c' ≤ c := by
  obtain ⟨k, h1, -, h3⟩ := hB A' n (𝒜.map X.β1) ((hP A A' m X).bc n 𝒜 hu).1
  obtain ⟨⟨x, hx, hs⟩, -⟩ := h3 hn
  obtain ⟨c, ⟨y, hy, hc⟩, hm⟩ := Int.exists_greatest_of_bdd
    (P := fun c => ∃ x, x ≠ 0 ∧ A'.Sect (𝒜.map X.β1) c x)
    ⟨k, fun z ⟨y, hy, hz⟩ => h1 z y hy hz⟩ ⟨_, x, hx, hs⟩
  exact ⟨c, y, hy, hc, fun c' x' h1 h2 => hm c' ⟨x', h1, h2⟩⟩

theorem best (hI : T.AnnulusIndexTheory p F) (hB : T.LineSlopesBounded p F) (hO : T.PhiModuleDegreeTheorem p F) (hP : T.PushforwardBaseChangeTheorem p F)
    (hE : T.RootExtensionExists p F) (hS : T.PhiModuleRankStatement p F) {A : AnnulusRings p F} {n : ℕ} (hn : 0 < n) {𝒜 : T.AnnulusSquareMatrix A n}
    (hu : IsUnit 𝒜.det) :
    ∃ (ν0 : ℕ) (A0 : AnnulusRings p F) (X0 : RootExtensionData A A0 ν0) (a : ℤ) (x0 : Fin n → A0.B), 0 < ν0 ∧ x0 ≠ 0 ∧
      A0.Sect (𝒜.map X0.β1) a x0 ∧
      (∀ c x, x ≠ 0 → A0.Sect (𝒜.map X0.β1) c x → c ≤ a) ∧
      ∀ (m' : ℕ) (A' : AnnulusRings p F) (Y : RootExtensionData A A' m') (c' : ℤ) (x : Fin n → A'.B), x ≠ 0 →
        A'.Sect (𝒜.map Y.β1) c' x → c' * ν0 ≤ a * m' := by
  have h0 : ∀ ν : ℕ, 0 < ν → ∃ c : ℤ, ∃ (A' : AnnulusRings p F) (X : RootExtensionData A A' ν) (x : Fin n → A'.B),
      x ≠ 0 ∧ A'.Sect (𝒜.map X.β1) c x ∧
      ∀ c' x', x' ≠ 0 → A'.Sect (𝒜.map X.β1) c' x' → c' ≤ c := by
    intro ν hν
    obtain ⟨A', ⟨X⟩⟩ := hE A ν hν
    obtain ⟨c, x, h1, h2, h3⟩ := top_sect hB hP X hn hu
    exact ⟨c, A', X, x, h1, h2, h3⟩
  choose! c hc using h0
  obtain ⟨ν0, hν0, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 n)
    (fun ν => (c ν : ℚ) / ν) ⟨1, Finset.mem_Icc.2 ⟨le_refl _, hn⟩⟩
  have hν0p : 0 < ν0 := (Finset.mem_Icc.1 hν0).1
  have hcmp : ∀ ν, 0 < ν → ν ≤ n → c ν * ν0 ≤ c ν0 * ν := by
    intro ν h1 h2
    have h3 := hmax ν (Finset.mem_Icc.2 ⟨h1, h2⟩)
    have h4 : (0 : ℚ) < ν := by exact_mod_cast h1
    have h5 : (0 : ℚ) < ν0 := by exact_mod_cast hν0p
    rw [div_le_div_iff₀ h4 h5] at h3
    exact_mod_cast h3
  obtain ⟨A0, X0, x0, h1, h2, h3⟩ := hc ν0 hν0p
  refine ⟨ν0, A0, X0, c ν0, x0, hν0p, h1, h2, h3, ?_⟩
  intro m' A' Y c' x hx hs
  obtain ⟨ν, D, hν, hνn, hle, hex⟩ := push_sub hI hO hP hS Y hu hx hs
  obtain ⟨A1, X1, y1, -, -, hm1⟩ := hc ν hν
  obtain ⟨y, hy, hys⟩ := hex A1 X1
  have hD := hm1 D y hy hys
  have hc2 := hcmp ν hν hνn
  have hνz : (0 : ℤ) < ν := by exact_mod_cast hν
  have hν0z : (0 : ℤ) < ν0 := by exact_mod_cast hν0p
  have hmz : (0 : ℤ) ≤ m' := by positivity
  refine le_of_mul_le_mul_right ?_ hνz
  calc c' * ν0 * ν = (c' * ν) * ν0 := by ring
    _ ≤ (m' * D) * ν0 := mul_le_mul_of_nonneg_right hle hν0z.le
    _ ≤ (m' * c ν) * ν0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hmz) hν0z.le
    _ = m' * (c ν * ν0) := by ring
    _ ≤ m' * (c ν0 * ν) := mul_le_mul_of_nonneg_left hc2 hmz
    _ = c ν0 * m' * ν := by ring

end
end PhiModuleTheory.C.ColumnSection
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C.BlockRankTwo
open PhiModuleTheory.C.PhiModuleMorphism
noncomputable section
variable {p : ℕ} {F : Type} [NormedField F] {A : AnnulusRings p F} {n l : ℕ}

def topRow (𝒜 : Matrix (Fin n) (Fin n) A.B1) (R : Matrix (Fin 1) (Fin n) A.B)
    (T : Matrix (Fin n) (Fin l) A.B) : Matrix (Fin 1) (Fin l) A.B1 :=
  R.map A.a1 * 𝒜 * T.map A.fa

theorem block_eqn {𝒜 : Matrix (Fin n) (Fin n) A.B1} {𝒬 : Matrix (Fin l) (Fin l) A.B1}
    {J : Matrix (Fin n) (Fin 1) A.B} {Q : Matrix (Fin l) (Fin n) A.B}
    {R : Matrix (Fin 1) (Fin n) A.B} {S : Matrix (Fin n) (Fin l) A.B}
    {W : Matrix (Fin l) (Fin l) A.B} {D : Matrix (Fin l) (Fin l) A.B1}
    (hQ : A.Homo 𝒜 𝒬 Q) (hW : A.Homo D 𝒬 W) (hQS : Q * S = 1) (hid : J * R + S * Q = 1) :
    𝒜 * (S * W).map A.fa =
      J.map A.a1 * topRow 𝒜 R (S * W) + (S * W).map A.a1 * D := by
  unfold AnnulusRings.Homo at hQ hW
  have h1 : J.map A.a1 * R.map A.a1 + S.map A.a1 * Q.map A.a1 = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), hid,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : Q.map A.fa * S.map A.fa = 1 := by
    rw [← Matrix.map_mul, hQS, Matrix.map_one _ (map_zero _) (map_one _)]
  have h3 : Q.map A.a1 * 𝒜 * (S * W).map A.fa = W.map A.a1 * D := by
    rw [← hQ, Matrix.map_mul, Matrix.mul_assoc 𝒬, ← Matrix.mul_assoc (Q.map A.fa), h2,
      Matrix.one_mul, hW]
  calc 𝒜 * (S * W).map A.fa = (J.map A.a1 * R.map A.a1 + S.map A.a1 * Q.map A.a1) *
        (𝒜 * (S * W).map A.fa) := by rw [h1, Matrix.one_mul]
    _ = J.map A.a1 * topRow 𝒜 R (S * W) + S.map A.a1 * (Q.map A.a1 * 𝒜 * (S * W).map A.fa) := by
      rw [Matrix.add_mul]
      simp only [topRow, Matrix.mul_assoc]
    _ = _ := by
      rw [h3, Matrix.map_mul (f := A.a1) (L := S) (M := W), Matrix.mul_assoc]

def twoBlock (x y z : A.B1) : Matrix (Fin 2) (Fin 2) A.B1 := !![x, y; 0, z]

def twoCols (J : Matrix (Fin n) (Fin 1) A.B) (T : Matrix (Fin n) (Fin l) A.B) (c : Fin l) :
    Matrix (Fin n) (Fin 2) A.B := Matrix.of fun i j => if j = 0 then J i 0 else T i c

theorem sub_two {𝒜 : Matrix (Fin n) (Fin n) A.B1} {J : Matrix (Fin n) (Fin 1) A.B}
    {T : Matrix (Fin n) (Fin l) A.B}
    {b : Matrix (Fin 1) (Fin l) A.B1} {a : ℤ} {d : Fin l → A.B1}
    (hJ : A.Homo (A.line a) 𝒜 J)
    (hT : 𝒜 * T.map A.fa = J.map A.a1 * b + T.map A.a1 * Matrix.diagonal d) (c : Fin l) :
    A.Homo (twoBlock (A.pw (-a)) (b 0 c) (d c)) 𝒜 (twoCols J T c) := by
  unfold AnnulusRings.Homo at *
  ext i j
  have e0 := congrFun (congrFun hJ i) 0
  have ec := congrFun (congrFun hT i) c
  rw [Matrix.add_apply, Matrix.mul_diagonal] at ec
  simp only [Matrix.mul_apply, Matrix.map_apply, AnnulusRings.line, Fin.sum_univ_one,
    Matrix.diagonal_apply_eq] at e0 ec
  fin_cases j
  · simpa [Matrix.mul_apply, twoCols, twoBlock, Fin.sum_univ_two] using e0
  · simpa [Matrix.mul_apply, twoCols, twoBlock, Fin.sum_univ_two] using ec

theorem left_two {J : Matrix (Fin n) (Fin 1) A.B} {Q : Matrix (Fin l) (Fin n) A.B}
    {R : Matrix (Fin 1) (Fin n) A.B} {S : Matrix (Fin n) (Fin l) A.B}
    {W Wi : Matrix (Fin l) (Fin l) A.B}
    (hRJ : R * J = 1) (hQS : Q * S = 1) (hQJ : Q * J = 0) (hRS : R * S = 0) (hWi : Wi * W = 1)
    (c : Fin l) :
    ∃ L : Matrix (Fin 2) (Fin n) A.B, L * twoCols J (S * W) c = 1 := by
  refine ⟨Matrix.of fun j i => if j = 0 then R 0 i else (Wi * Q) c i, ?_⟩
  have h00 : ∑ t, R 0 t * J t 0 = 1 := by
    have := congrFun (congrFun hRJ 0) 0
    simpa [Matrix.mul_apply] using this
  have h01 : ∑ t, R 0 t * (S * W) t c = 0 := by
    have h : R * (S * W) = 0 := by rw [← Matrix.mul_assoc, hRS, Matrix.zero_mul]
    have := congrFun (congrFun h 0) c
    simpa [Matrix.mul_apply] using this
  have h10 : ∑ t, (Wi * Q) c t * J t 0 = 0 := by
    have h : (Wi * Q) * J = 0 := by rw [Matrix.mul_assoc, hQJ, Matrix.mul_zero]
    have := congrFun (congrFun h c) 0
    simpa [Matrix.mul_apply] using this
  have h11 : ∑ t, (Wi * Q) c t * (S * W) t c = 1 := by
    have h : (Wi * Q) * (S * W) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQS, Matrix.one_mul, hWi]
    have := congrFun (congrFun h c) c
    simpa [Matrix.mul_apply] using this
  generalize S * W = T at h01 h11 ⊢
  generalize Wi * Q = P at h10 h11 ⊢
  ext j j'
  fin_cases j <;> fin_cases j' <;>
    simp [Matrix.mul_apply, twoCols, h00, h01, h10, h11]

end
end PhiModuleTheory.C.BlockRankTwo
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C.RowClearing
open PhiModuleTheory.C.PhiModuleMorphism PhiModuleTheory.C.ColumnSection PhiModuleTheory.C.BlockRankTwo
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p] {A : AnnulusRings p F} {n l : ℕ}

theorem clear_row (hL : T.LineBundleCohomology p F A) {𝒜 : Matrix (Fin n) (Fin n) A.B1}
    {J : Matrix (Fin n) (Fin 1) A.B} {Tm : Matrix (Fin n) (Fin l) A.B}
    {b : Matrix (Fin 1) (Fin l) A.B1} {a : ℤ} {k : Fin l → ℤ}
    (hJ : A.Homo (A.line a) 𝒜 J)
    (hT : 𝒜 * Tm.map A.fa = J.map A.a1 * b +
      Tm.map A.a1 * Matrix.diagonal fun c => A.pw (-k c))
    (hk : ∀ c, k c ≤ a) :
    ∃ t : Matrix (Fin 1) (Fin l) A.B, 𝒜 * (Tm + J * t).map A.fa =
      (Tm + J * t).map A.a1 * Matrix.diagonal fun c => A.pw (-k c) := by
  unfold AnnulusRings.Homo at hJ
  have h0 : ∀ c, ∃ x, A.pw (-(a - k c)) * A.fa x - A.a1 x = -(A.pw (k c) * b 0 c) :=
    fun c => hL.h1 _ (by linarith [hk c]) _
  choose x hx using h0
  have hrow : ∀ c, b 0 c + A.pw (-a) * A.fa (x c) = A.a1 (x c) * A.pw (-k c) := by
    intro c
    have e1 : A.pw (-k c) * A.pw (-(a - k c)) = A.pw (-a) := by
      rw [uniformizerPow_mul]; congr 1; ring
    have e2 : A.pw (-k c) * A.pw (k c) = 1 := by
      rw [uniformizerPow_mul]; simp [uniformizerPow_zero₂]
    linear_combination A.pw (-k c) * hx c - A.fa (x c) * e1 - b 0 c * e2
  refine ⟨Matrix.of fun _ c => x c, ?_⟩
  set t : Matrix (Fin 1) (Fin l) A.B := Matrix.of fun _ c => x c with ht
  have h1 : b + A.line a * t.map A.fa =
      t.map A.a1 * Matrix.diagonal fun c => A.pw (-k c) := by
    ext i c
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [Matrix.add_apply, Matrix.mul_diagonal]
    simpa [AnnulusRings.line, Matrix.diagonal_mul, ht] using hrow c
  rw [Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul,
    Matrix.mul_add, Matrix.add_mul, hT, ← Matrix.mul_assoc, hJ, Matrix.mul_assoc (J.map A.a1),
    Matrix.mul_assoc (J.map A.a1) (t.map A.a1), ← h1, Matrix.mul_add]
  abel

theorem square_up {𝒜 : Matrix (Fin n) (Fin n) A.B1} {J : Matrix (Fin n) (Fin 1) A.B}
    {Tm : Matrix (Fin n) (Fin l) A.B} {a : ℤ} {k : Fin l → ℤ}
    (hJ : A.Homo (A.line a) 𝒜 J)
    (hT : 𝒜 * Tm.map A.fa = Tm.map A.a1 * Matrix.diagonal fun c => A.pw (-k c))
    (e : Fin 1 ⊕ Fin l ≃ Fin n) (V : Matrix (Fin 1 ⊕ Fin l) (Fin n) A.B)
    (hV : V * Matrix.fromCols J Tm = 1) :
    ∃ (kk : Fin n → ℤ) (U : Matrix (Fin n) (Fin n) A.B), IsUnit U.det ∧
      A.Homo (Matrix.diagonal fun i => A.pw (-kk i)) 𝒜 U := by
  unfold AnnulusRings.Homo at hJ
  refine ⟨fun j => Sum.elim (fun _ => a) k (e.symm j),
    (Matrix.fromCols J Tm).submatrix id e.symm, ?_, ?_⟩
  · refine Matrix.isUnit_det_of_left_inverse (B := V.submatrix e.symm id) ?_
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hV, Matrix.submatrix_one_equiv]
  · unfold AnnulusRings.Homo
    ext i j
    rw [Matrix.mul_diagonal]
    obtain ⟨s, rfl⟩ := e.surjective j
    rcases s with u | c
    · obtain rfl : u = 0 := Subsingleton.elim _ _
      have := congrFun (congrFun hJ i) 0
      simpa [Matrix.mul_apply, AnnulusRings.line] using this
    · have := congrFun (congrFun hT i) c
      rw [Matrix.mul_diagonal] at this
      simpa [Matrix.mul_apply] using this

theorem left_all {J : Matrix (Fin n) (Fin 1) A.B} {Q : Matrix (Fin l) (Fin n) A.B}
    {R : Matrix (Fin 1) (Fin n) A.B} {S : Matrix (Fin n) (Fin l) A.B}
    {W Wi : Matrix (Fin l) (Fin l) A.B} (t : Matrix (Fin 1) (Fin l) A.B)
    (hRJ : R * J = 1) (hQS : Q * S = 1) (hQJ : Q * J = 0) (hRS : R * S = 0) (hWi : Wi * W = 1) :
    ∃ V : Matrix (Fin 1 ⊕ Fin l) (Fin n) A.B,
      V * Matrix.fromCols J (S * W + J * t) = 1 := by
  have hPJ : (Wi * Q) * J = 0 := by rw [Matrix.mul_assoc, hQJ, Matrix.mul_zero]
  have hPT : (Wi * Q) * (S * W) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQS, Matrix.one_mul, hWi]
  have hRT : R * (S * W) = 0 := by rw [← Matrix.mul_assoc, hRS, Matrix.zero_mul]
  have h22 : (Wi * Q) * (S * W + J * t) = 1 := by
    rw [Matrix.mul_add, hPT, ← Matrix.mul_assoc, hPJ, Matrix.zero_mul, add_zero]
  have h11 : (R - t * (Wi * Q)) * J = 1 := by
    rw [Matrix.sub_mul, hRJ, Matrix.mul_assoc, hPJ, Matrix.mul_zero, sub_zero]
  have h12 : (R - t * (Wi * Q)) * (S * W + J * t) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc t, h22, Matrix.mul_add, hRT, ← Matrix.mul_assoc, hRJ,
      Matrix.mul_one, Matrix.one_mul, zero_add, sub_self]
  refine ⟨Matrix.fromRows (R - t * (Wi * Q)) (Wi * Q), ?_⟩
  rw [Matrix.fromRows_mul_fromCols, h11, h12, h22, hPJ, Matrix.fromBlocks_one]

end
end PhiModuleTheory.C.RowClearing
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C.BlockDegreeBound
open PhiModuleTheory.C.PhiModuleMorphism PhiModuleTheory.C.ColumnSection PhiModuleTheory.C.BlockRankTwo PhiModuleTheory.C.RowClearing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem lowerIndex_uniformizerPow {A : AnnulusRings p F} (hI : A.HasIndexTheory) (j : ℤ) : A.lo1 (A.pw j) = j := by
  have := (hI.s1.trm 1 j one_ne_zero).1
  simpa [AnnulusRings.trm, AnnulusRings.pw, AnnulusRings.lo1] using this

theorem phiModuleDegree_block {A : AnnulusRings p F} (hI : A.HasIndexTheory) (a k : ℤ) (y : A.B1) :
    IsUnit (twoBlock (A.pw (-a)) y (A.pw (-k))).det ∧
      A.phiModuleDegree (twoBlock (A.pw (-a)) y (A.pw (-k))) = a + k := by
  have hd : (twoBlock (A.pw (-a)) y (A.pw (-k))).det = A.pw (-(a + k)) := by
    rw [twoBlock, Matrix.det_fin_two_of, mul_zero, sub_zero, uniformizerPow_mul]
    congr 1
    ring
  rw [AnnulusRings.phiModuleDegree, hd, lowerIndex_uniformizerPow hI]
  exact ⟨isUnit_uniformizerPow A _, by ring⟩

theorem two_bound (hI : T.AnnulusIndexTheory p F) (hO : T.PhiModuleDegreeTheorem p F) (hP : T.PushforwardBaseChangeTheorem p F) (hE : T.RootExtensionExists p F)
    (hT : T.RootExtensionTrans p F) (hS : T.PhiModuleRankStatement p F) {A A2 : AnnulusRings p F} {m2 n ν0 : ℕ} (Z : RootExtensionData A A2 m2)
    {𝒜 : T.AnnulusSquareMatrix A n} {a a2 kc : ℤ} (hν0 : 0 < ν0) (ha : a2 * ν0 = a * m2)
    (hcl : ∀ (m' : ℕ) (A' : AnnulusRings p F) (Y : RootExtensionData A A' m') (c' : ℤ) (x : Fin n → A'.B), x ≠ 0 →
        A'.Sect (𝒜.map Y.β1) c' x → c' * ν0 ≤ a * m')
    {y : A2.B1} {G : Matrix (Fin n) (Fin 2) A2.B} {L : Matrix (Fin 2) (Fin n) A2.B}
    (hLG : L * G = 1)
    (hG : A2.Homo (twoBlock (A2.pw (-a2)) y (A2.pw (-kc))) (𝒜.map Z.β1) G) : kc ≤ a2 := by
  by_contra hlt
  have hlt' : a2 + 1 ≤ kc := by omega
  obtain ⟨A3, ⟨W2⟩⟩ := hE A2 2 two_pos
  obtain ⟨Z3, -, hZ1, -⟩ := hT A A2 A3 m2 2 Z W2
  have hd := phiModuleDegree_block (hI A2) a2 kc y
  have hb := (hP A2 A3 2 W2).bc 2 _ hd.1
  have ht := (hO A3).twist 2 _ (-(2 * a2 + 1)) hb.1
  obtain ⟨z, hz0, hz⟩ := hS 2 A3 _ two_pos ht.1 (by
    rw [ht.2, hb.2, hd.2]; push_cast; linarith)
  have hz3 : A3.Sect ((twoBlock (A2.pw (-a2)) y (A2.pw (-kc))).map W2.β1) (2 * a2 + 1) z := by
    simpa using sect_twist hz
  have h4 := homo_comp (sect_iff.1 hz3) (homo_map W2 hG)
  have hmm : (𝒜.map Z.β1).map W2.β1 = 𝒜.map Z3.β1 := by
    ext i j; simp [hZ1]
  rw [hmm] at h4
  have hy := hcl (m2 * 2) A3 Z3 (2 * a2 + 1) (fun i => (G.map W2.β * columnMatrix₅ z) i 0) ?_ (sect_of_col h4)
  · have hν : (0 : ℤ) < ν0 := by exact_mod_cast hν0
    push_cast at hy
    nlinarith
  · intro h0
    have h5 : G.map W2.β * columnMatrix₅ z = 0 := by
      ext i j
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact congrFun h0 i
    have h6 : L.map W2.β * (G.map W2.β * columnMatrix₅ z) = columnMatrix₅ z := by
      rw [← Matrix.mul_assoc, ← Matrix.map_mul, hLG,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
    rw [h5, Matrix.mul_zero] at h6
    apply hz0
    funext i
    exact (congrFun (congrFun h6 i) 0).symm

theorem shortExact_replace_line {A : AnnulusRings p F} {n l : ℕ} {𝒞 : T.AnnulusSquareMatrix A 1} {𝒜 : T.AnnulusSquareMatrix A n} {𝒬 : T.AnnulusSquareMatrix A l}
    {J : Matrix (Fin n) (Fin 1) A.B} {Q : Matrix (Fin l) (Fin n) A.B}
    {U : Matrix (Fin 1) (Fin 1) A.B} {a : ℤ} (h : A.IsShortExactPhiModules 𝒞 𝒜 𝒬 J Q) (hU : IsUnit U.det)
    (hh : A.Homo (A.line a) 𝒞 U) : A.IsShortExactPhiModules (A.line a) 𝒜 𝒬 (J * U) Q := by
  obtain ⟨h1, h2, R, S, e1, e2, e3, e4, e5⟩ := h
  have i1 := Matrix.nonsing_inv_mul U hU
  have i2 := Matrix.mul_nonsing_inv U hU
  refine ⟨homo_comp hh h1, h2, U⁻¹ * R, S, ?_, e2, ?_, ?_, e5 ▸ ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, e1, Matrix.one_mul, i1]
  · rw [← Matrix.mul_assoc, e3, Matrix.zero_mul]
  · rw [Matrix.mul_assoc, e4, Matrix.mul_zero]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, i2, Matrix.one_mul]

end
end PhiModuleTheory.C.BlockDegreeBound
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C
open PhiModuleTheory.C.PhiModuleMorphism PhiModuleTheory.C.ColumnSection PhiModuleTheory.C.BlockRankTwo PhiModuleTheory.C.RowClearing PhiModuleTheory.C.BlockDegreeBound
variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem tTn (hI : T.AnnulusIndexTheory p F) (hL : T.LineBundleCohomologyTheorem p F) (hB : T.LineSlopesBounded p F) (hO : T.PhiModuleDegreeTheorem p F)
    (hP : T.PushforwardBaseChangeTheorem p F) (hE : T.RootExtensionExists p F) (hR : T.RootExtensionRefl p F) (hT : T.RootExtensionTrans p F)
    (hS : T.PhiModuleRankStatement p F) : T.TTn p F := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A 𝒜 hu
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨X⟩ := hR A
    exact ⟨1, A, X, Fin.elim0, 1, by simp, by ext i; exact i.elim0⟩
  obtain ⟨ν0, A0, X0, a, x0, hν0, hx0, hs0, hmax, hcl⟩ := best hI hB hO hP hE hS hn hu
  have hu0 := ((hP A A0 ν0 X0).bc n 𝒜 hu).1
  obtain ⟨i0, hi0⟩ : ∃ i, x0 i ≠ 0 := by
    by_contra h
    exact hx0 (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  have hII : (Matrix.of fun _ j => if j = i0 then (1 : A0.B) else 0 :
      Matrix (Fin 1) (Fin n) A0.B) * columnMatrix₅ x0 = x0 i0 • 1 := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [Matrix.mul_apply, columnMatrix₅]
  have hline := (hO A0).line a
  obtain ⟨l, 𝒞', 𝒬, J, V, Q, hC, hQu, hses, hV, -, hVd⟩ :=
    (hO A0).sat 1 n (A0.line a) (𝒜.map X0.β1) (columnMatrix₅ x0) _ (x0 i0) hline.1 hu0
      (sect_iff.1 hs0) hi0 hII
  have hle := ((hO A0).dle 1 (A0.line a) 𝒞' V hline.1 hC hV hVd).1
  rw [hline.2] at hle
  obtain ⟨U1, hU1, hU1h⟩ := (hO A0).one 𝒞' hC
  have hses' := shortExact_replace_line hses hU1 hU1h
  have hge : A0.phiModuleDegree 𝒞' ≤ a := by
    obtain ⟨hJ', -, R, S, e1, -⟩ := hses'
    refine hmax _ (fun i => (J * U1) i 0) ?_ (sect_of_col hJ')
    intro h0
    have h5 : J * U1 = 0 := by
      ext i j
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact congrFun h0 i
    rw [h5, Matrix.mul_zero] at e1
    have h7 := congrFun (congrFun e1 0) 0
    have := (hI A0).dom
    simp at h7
  obtain rfl : A0.phiModuleDegree 𝒞' = a := le_antisymm hge hle
  have hadd := (hO A0).add 1 n l _ _ _ _ _ hline.1 hQu hses'
  obtain ⟨m2, A2, Y, k, W, hWu, hW⟩ := ih l (by omega) A0 𝒬 hQu
  obtain ⟨Z, -, hZ1, -⟩ := hT A A0 A2 ν0 m2 X0 Y
  have hses2 := shortExact_baseChange Y hses'
  rw [line_map Y] at hses2
  have hmm : (𝒜.map X0.β1).map Y.β1 = 𝒜.map Z.β1 := by
    ext i j; simp [hZ1]
  rw [hmm] at hses2
  obtain ⟨hJ2, hQ2, R, S, hRJ, hQS, hQJ, hRS, hid⟩ := hses2
  have heq := PhiModuleTheory.C.BlockRankTwo.block_eqn hQ2 hW hQS hid
  have hWi := Matrix.nonsing_inv_mul W hWu
  have hk : ∀ c, k c ≤ m2 * A0.phiModuleDegree 𝒞' := by
    intro c
    obtain ⟨L, hLG⟩ := left_two hRJ hQS hQJ hRS hWi c
    exact two_bound hI hO hP hE hT hS Z hν0 (by push_cast; ring) hcl hLG (sub_two hJ2 heq c)
  obtain ⟨t, ht⟩ := clear_row (hL A2) hJ2 heq hk
  obtain ⟨V', hV'⟩ := left_all t hRJ hQS hQJ hRS hWi
  obtain ⟨kk, U, hUu, hUh⟩ := square_up hJ2 ht
    (finSumFinEquiv.trans (finCongr hadd.1.symm)) V' hV'
  exact ⟨ν0 * m2, A2, Z, kk, U, hUu, hUh⟩

end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
noncomputable section
variable (p : ℕ) [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

def frob (n : ℤ) (c : F) : F := (frobeniusEquiv F p ^ n : F ≃+* F) c
def amGmConstant (m : ℕ) : ℝ := (m : ℝ) ^ m / ((m : ℝ) + 1) ^ (m + 1)
def normalisedSecondConstant (m : ℕ) : ℝ := ((m : ℝ) + 1 - m / p) * amGmConstant m / (p : ℝ) ^ m

variable {p}
def Bdd (A : AnnulusRings p F) (d : ℕ) (b : ℝ) (y : A.B1) : Prop := ∀ ε : ℝ, 0 < ε → ∃ x : ℤ →₀ F,
  ‖y - A.a1 (A.ds x)‖ < ε ∧ ∀ i : ℤ, ‖x i‖ ≤ Real.exp (b * (p : ℝ) ^ ((i : ℝ) / d))
def Eqv (A : AnnulusRings p F) (d : ℕ) (M : ℝ) (y y' : A.B1) : Prop := ∃ z : A.B,
  y - y' = A.a1 z - A.pw d * A.fa z ∧ ‖A.a1 z‖ ≤ M ∧ (A.ρ ^ p) ^ d * ‖A.a2 z‖ ^ p ≤ M
def IsTeichmullerSeries (A : AnnulusRings p F) (x : F) (f : A.B) : Prop :=
  HasSum (fun l : ℤ => A.trm (frob p l x) (-l)) f

structure BoundedElementsClosure (A : AnnulusRings p F) : Prop where
  zero : ∀ d b, Bdd A d b 0
  add : ∀ d b y y', 0 < d → 0 ≤ b → Bdd A d b y → Bdd A d b y' → Bdd A d b (y + y')
  neg : ∀ d b y, 0 < d → 0 ≤ b → Bdd A d b y → Bdd A d b (-y)
  mono : ∀ d b b' y, b ≤ b' → Bdd A d b y → Bdd A d b' y
  closed : ∀ d b, IsClosed {y | Bdd A d b y}
  trm : ∀ d b c (i : ℤ), ‖c‖ ≤ Real.exp (b * (p : ℝ) ^ ((i : ℝ) / (d : ℕ))) →
    Bdd A d b (A.a1 (A.trm c i))
  hsum : ∀ d b (ι : Type) (g : ι → A.B1) y, 0 < d → 0 ≤ b → HasSum g y → (∀ j, Bdd A d b (g j)) →
    Bdd A d b y
  small : ∀ d b, 0 < d → 0 < b → ∃ ε : ℝ, 0 < ε ∧ ∀ y, ‖y‖ < ε → Bdd A d b y
  ex : ∀ d y, 0 < d → ∃ b, 0 < b ∧ Bdd A d b y
  refl : ∀ d M y, 0 ≤ M → Eqv A d M y y
  trans : ∀ d M y y' y'', Eqv A d M y y' → Eqv A d M y' y'' → Eqv A d M y y''
  eadd : ∀ d M y y' w, Eqv A d M y y' → Eqv A d M (y + w) (y' + w)
  emono : ∀ d M M' y y', M ≤ M' → Eqv A d M y y' → Eqv A d M' y y'
  boundedSummation : ∀ d (M : ℕ → ℝ) (y y' : ℕ → A.B1), Filter.Tendsto M Filter.atTop (nhds 0) →
    (∀ n, Eqv A d (M n) (y n) (y' n)) →
    ∃ z : A.B, HasSum (fun n => y n - y' n) (A.a1 z - A.pw d * A.fa z)
  col1 : ∀ (ι : Type) (t : Finset ι) (c : ι → F) (s k : ι → ℤ) (b M : ℝ) (i : ℤ), 0 ≤ b →
    (∀ j ∈ t, ‖c j‖ ≤ Real.exp (b * (p : ℝ) ^ (k j : ℝ))) →
    (∀ j ∈ t, ‖c j‖ * (A.ρ ^ p) ^ k j ≤ M) →
    Real.exp (b * (p : ℝ) ^ (i : ℝ)) * (A.ρ ^ p) ^ i ≤ M → ∃ r,
      Eqv A 1 M (∑ j ∈ t, (s j : A.B1) * A.a1 (A.trm (c j) (k j)))
        (A.a1 (A.trm (∑ j ∈ t, (s j : F) * frob p (i - k j) (c j)) i) + r) ∧
      Bdd A 1 (b / (p : ℝ) ^ A.e) r ∧ ‖r‖ ≤ M
  boundedMergeWindow : ∀ (d : ℕ) (b W : ℝ) y (i : ℤ), 0 < d → 0 < b → Bdd A d b y →
    Real.exp (b * (p : ℝ) ^ (((i : ℝ) + d) / d)) * (A.ρ ^ p) ^ i ≤ W → ∃ (ω : ℤ →₀ F) (r : A.B1),
      Eqv A d (max ‖y‖ W) y (A.a1 (A.ds ω) + r) ∧ (∀ k, ω k ≠ 0 → i ≤ k ∧ k < i + d) ∧
      (∀ k : ℤ, ‖ω k‖ ≤ Real.exp (b * (p : ℝ) ^ ((k : ℝ) / d))) ∧
      Bdd A d (b * (p : ℝ) ^ (-(A.e : ℝ) / d)) r ∧ ‖A.a1 (A.ds ω) + r‖ ≤ W

structure TeichmullerEigenSeries (A : AnnulusRings p F) : Prop where
  ex : ∀ x : F, ‖x‖ < 1 → ∃ f, IsTeichmullerSeries A x f
  eig : ∀ x f, IsTeichmullerSeries A x f → A.fa f = A.pw 1 * A.a1 f
  lt : ∀ x y f g, IsTeichmullerSeries A x f → IsTeichmullerSeries A y g → ‖y‖ < ‖x‖ → ‖x‖ < 1 → ‖A.a1 g‖ < ‖A.a1 f‖
  small : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x f, IsTeichmullerSeries A x f → ‖x‖ < δ → ‖f‖ < ε

structure RootExtensionProductBounds (A A' : AnnulusRings p F) (m : ℕ) (X : RootExtensionData A A' m) : Prop where
  prod : ∀ x f (χ b : ℝ) a, IsTeichmullerSeries A x f → 0 < χ → ‖x‖ ≤ Real.exp (-χ) → 0 ≤ b →
    Bdd A' (m + 1) b a → Bdd A' 1 (amGmConstant m * b ^ (m + 1) / χ ^ m) (X.β1 (A.a1 f) * a)
  dec : ∀ (ω : ℤ →₀ F) (i : ℤ), (∀ k, ω k ≠ 0 → i ≤ k ∧ k < i + (m + 1 : ℕ)) →
    ∃ (c : ℤ → F) (k : ℤ → ℤ),
      (∀ x f, IsTeichmullerSeries A x f → HasSum (fun ε => A'.a1 (A'.trm (frob p (k ε) (c ε * frob p ε x)) (k ε)))
          (X.β1 (A.a1 f) * A'.a1 (A'.ds ω)) ∧
        ∀ ε, ‖frob p (k ε) (c ε * frob p ε x)‖ * (A'.ρ ^ p) ^ k ε ≤ ‖A.a1 f‖ * ‖A'.a1 (A'.ds ω)‖) ∧
      (∀ b : ℝ, (∀ s : ℤ, ‖ω s‖ ≤ Real.exp (b * (p : ℝ) ^ ((s : ℝ) / (m + 1 : ℕ)))) →
        ∀ ε : ℤ, ‖c ε‖ ≤ Real.exp (b * (p : ℝ) ^ ((m : ℝ) * ε / (m + 1)))) ∧
      ∀ (s : ℤ) (b : ℝ), ‖ω s‖ = Real.exp (b * (p : ℝ) ^ ((s : ℝ) / (m + 1 : ℕ))) →
        ∀ ε : ℤ, ((m : ℤ) + 1) ∣ ε + s → ‖c ε‖ = Real.exp (b * (p : ℝ) ^ ((m : ℝ) * ε / (m + 1)))

variable (p) in
structure AdditiveSeriesBounds (m : ℕ) (c : ℤ → F) (A0 A1 : ℝ) : Prop where
  arithGeomMeanBound : ∀ (x : F) (χ : ℝ) (ε : ℤ), 0 < χ → ‖x‖ ≤ Real.exp (-χ) →
    ‖c ε * frob p ε x‖ ≤ Real.exp (amGmConstant m * A0 ^ (m + 1) / χ ^ m)
  step : ∃ b0 : ℝ, 0 < b0 ∧ ∀ (B b : ℝ) (c' : F), 0 < B → B < b0 → 0 < b → ‖c'‖ ≤ Real.exp B →
    ∃ (x : F) (χ : ℝ) (L : Finset ℤ), 0 < χ ∧ ‖x‖ ≤ Real.exp (-χ) ∧
      normalisedSecondConstant p m * A1 ^ (m + 1) ≤ B * χ ^ m ∧ ∑ ε ∈ L, c ε * frob p ε x = c' ∧
      (∀ ε ∈ L, ‖c ε * frob p ε x‖ ≤ Real.exp B) ∧ ∀ ε ∉ L, ‖c ε * frob p ε x‖ ≤ Real.exp b
  start : ∀ b0 η : ℝ, 0 < b0 → 0 < η → ∃ (x : F) (χ : ℝ) (L : Finset ℤ), 0 < χ ∧
    ‖x‖ = Real.exp (-χ) ∧ normalisedSecondConstant p m * A1 ^ (m + 1) < b0 * χ ^ m ∧ ∑ ε ∈ L, c ε * frob p ε x = 0 ∧
    ∀ ε ∉ L, ‖c ε * frob p ε x‖ ≤ Real.exp (η * (normalisedSecondConstant p m * A1 ^ (m + 1) / χ ^ m))

namespace T
variable (p F)
def BoundedElementsClosureTheorem : Prop := ∀ A : AnnulusRings p F, BoundedElementsClosure A
def TFx : Prop := ∀ A : AnnulusRings p F, TeichmullerEigenSeries A
def TProd : Prop := ∀ (A A' : AnnulusRings p F) (m : ℕ) (X : RootExtensionData A A' m), RootExtensionProductBounds A A' m X
def AdditiveSeriesBoundsTheorem : Prop := ∀ (m : ℕ) (c : ℤ → F) (A0 A1 : ℝ) (s : ℤ), 0 < m → 0 < A1 → A1 ≤ A0 →
  (∀ ε : ℤ, ‖c ε‖ ≤ Real.exp (A0 * (p : ℝ) ^ ((m : ℝ) * ε / (m + 1)))) →
  (∀ ε : ℤ, ((m : ℤ) + 1) ∣ ε + s → ‖c ε‖ = Real.exp (A1 * (p : ℝ) ^ ((m : ℝ) * ε / (m + 1)))) →
  AdditiveSeriesBounds p m c A0 A1
def PhiModuleInitialReduction : Prop := ∀ (A : AnnulusRings p F) (d : ℕ) (θ : ℝ) (a : A.B1), 0 < d → 0 < θ → θ < 1 →
  (∃ b : A.B, a = A.a1 b - A.pw d * A.fa b) ∨
  ∃ (b : A.B) (ω : ℤ →₀ F) (r : A.B1) (i s : ℤ) (A0 A1 : ℝ),
    a - (A.a1 b - A.pw d * A.fa b) = A.a1 (A.ds ω) + r ∧ (∀ k, ω k ≠ 0 → i ≤ k ∧ k < i + d) ∧
    0 < A0 ∧ θ * A0 < A1 ∧ A1 ≤ A0 ∧
    (∀ k : ℤ, ‖ω k‖ ≤ Real.exp (A0 * (p : ℝ) ^ ((k : ℝ) / d))) ∧
    ‖ω s‖ = Real.exp (A1 * (p : ℝ) ^ ((s : ℝ) / d)) ∧
    Bdd A d (A0 * (p : ℝ) ^ (-(A.e : ℝ) / d)) r
end T

end
end PhiModuleTheory.C
end
section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.C
namespace FrobeniusEquivalence
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem frobZero (c : F) : frob p 0 c = c := by simp [frob]

theorem frobSucc (n : ℤ) (c : F) : frob p (n + 1) c = (frob p n c) ^ p := by
  unfold frob
  rw [add_comm, zpow_add, zpow_one]
  rfl

theorem frobAdd (m n : ℤ) (c : F) : frob p (m + n) c = frob p m (frob p n c) := by
  unfold frob
  rw [zpow_add]
  rfl

theorem frobPos (n : ℤ) (c : F) : frob p n c = 0 ↔ c = 0 := by
  unfold frob
  simp

theorem frobNorm (n : ℤ) (c : F) : ‖frob p n c‖ = ‖c‖ ^ ((p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : ∀ (n : ℤ) (c : F), ‖c‖ ^ ((p : ℝ) ^ (n + 1)) = (‖c‖ ^ ((p : ℝ) ^ n)) ^ p := by
    intro n c
    rw [zpow_add_one₀ hp.ne', Real.rpow_mul (norm_nonneg _), Real.rpow_natCast]
  induction n using Int.induction_on with
  | zero => simp [frobZero]
  | succ n ih =>
    rw [frobSucc, norm_pow, ih, ← key]
  | pred n ih =>
    have h1 : (‖frob p (-(n : ℤ) - 1) c‖) ^ p = (‖c‖ ^ ((p : ℝ) ^ (-(n : ℤ) - 1))) ^ p := by
      rw [← norm_pow, ← frobSucc, ← key]
      simpa using ih
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _) hp0).1 h1

theorem normInt {R : Type} [SeminormedCommRing R] [IsUltrametricDist R] (s : ℤ) (f : R) :
    ‖(s : R) * f‖ ≤ ‖f‖ := by
  induction s using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have : (((n : ℤ) + 1 : ℤ) : R) * f = ((n : ℤ) : R) * f + f := by push_cast; ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih le_rfl)
  | pred n ih =>
    have : ((-(n : ℤ) - 1 : ℤ) : R) * f = ((-(n : ℤ) : ℤ) : R) * f + -f := by push_cast; ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (norm_neg f).le)

variable (A : AnnulusRings p F)

theorem na1 (f : A.B) : ‖A.a1 f‖ ≤ ‖f‖ := by rw [A.nm f]; exact le_max_left _ _
theorem na2 (f : A.B) : ‖A.a2 f‖ ≤ ‖f‖ := by rw [A.nm f]; exact le_max_right _ _

theorem contA1 : Continuous A.a1 :=
  AddMonoidHomClass.continuous_of_bound A.a1 1 (fun f => by simpa using na1 A f)

theorem norm_frobenius_eq_norm_pow (f : A.B) : ‖A.fa f‖ = ‖A.a2 f‖ ^ p := A.nφ _

theorem continuous_annulus_frob : Continuous A.fa := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine continuous_of_continuousAt_zero A.fa ?_
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Filter.Tendsto (fun f : A.B => ‖f‖ ^ p) (nhds 0) (nhds 0) := by
    have : Continuous fun f : A.B => ‖f‖ ^ p := by fun_prop
    simpa [hp0] using this.tendsto 0
  refine squeeze_zero (fun _ => norm_nonneg _) (fun f => ?_) h1
  rw [norm_frobenius_eq_norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (na2 A f) p

theorem frob_uniformizer_zpow (l : ℤ) : A.fa ((A.π ^ l : A.Bˣ) : A.B) = A.a1 ((A.π ^ l : A.Bˣ) : A.B) := by
  have h : Units.map (A.fa : A.B →* A.B1) A.π = Units.map (A.a1 : A.B →* A.B1) A.π :=
    Units.ext A.φπ
  have := congrArg (fun u : A.B1ˣ => (u : A.B1)) (congrArg (· ^ l) h)
  simpa [← map_zpow] using this

theorem pow_mul_term_image_eq_shift (c : F) (l : ℤ) (d : ℕ) :
    A.pw d * A.fa (A.trm c l) = A.a1 (A.trm (c ^ p) (l + d)) := by
  have h1 : A.fa (A.tm c) = A.a1 (A.tm (c ^ p)) := A.φtm c
  unfold AnnulusRings.trm AnnulusRings.pw
  rw [map_mul, map_mul, h1, frob_uniformizer_zpow, zpow_add, Units.val_mul, map_mul]
  ring

theorem normT1 (c : F) (i : ℤ) : ‖A.a1 (A.trm c i)‖ = ‖c‖ * (A.ρ ^ p) ^ i := A.term1 c i
theorem normT2 (c : F) (i : ℤ) : ‖A.a2 (A.trm c i)‖ = ‖c‖ * A.ρ ^ i := A.term2 c i

theorem eqvAdd {d : ℕ} {M : ℝ} {y y' u u' : A.B1} (h : Eqv A d M y y') (h' : Eqv A d M u u') :
    Eqv A d M (y + u) (y' + u') := by
  obtain ⟨z, e, h1, h2⟩ := h
  obtain ⟨z', e', h1', h2'⟩ := h'
  have hr : 0 ≤ (A.ρ ^ p) ^ d := pow_nonneg (pow_nonneg A.ρ0.le _) _
  refine ⟨z + z', ?_, ?_, ?_⟩
  · rw [map_add, map_add]
    linear_combination e + e'
  · rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h1')
  · rw [map_add]
    rcases max_cases ‖A.a2 z‖ ‖A.a2 z'‖ with ⟨hm, _⟩ | ⟨hm, _⟩
    · refine le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ?_ p) hr) h2
      exact hm ▸ IsUltrametricDist.norm_add_le_max _ _
    · refine le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ?_ p) hr) h2'
      exact hm ▸ IsUltrametricDist.norm_add_le_max _ _

theorem equivalent_intCast_mul {d : ℕ} {M : ℝ} {y y' : A.B1} (s : ℤ) (h : Eqv A d M y y') :
    Eqv A d M ((s : A.B1) * y) ((s : A.B1) * y') := by
  obtain ⟨z, e, h1, h2⟩ := h
  have hr : 0 ≤ (A.ρ ^ p) ^ d := pow_nonneg (pow_nonneg A.ρ0.le _) _
  refine ⟨(s : A.B) * z, ?_, ?_, ?_⟩
  · simp only [map_mul, map_intCast]
    linear_combination (s : A.B1) * e
  · rw [map_mul, map_intCast]
    exact (normInt s _).trans h1
  · rw [map_mul, map_intCast]
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (normInt s _) p) hr) h2

theorem eqvRefl {d : ℕ} {M : ℝ} (y : A.B1) (hM : 0 ≤ M) : Eqv A d M y y := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  exact ⟨0, by simp, by simpa using hM, by simpa [hp0] using hM⟩

theorem eqvSymm {d : ℕ} {M : ℝ} {y y' : A.B1} (h : Eqv A d M y y') : Eqv A d M y' y := by
  obtain ⟨z, e, h1, h2⟩ := h
  refine ⟨-z, ?_, by simpa using h1, by simpa using h2⟩
  simp only [map_neg]
  linear_combination -e

theorem eqvTrans {d : ℕ} {M : ℝ} {y y' y'' : A.B1} (h : Eqv A d M y y')
    (h' : Eqv A d M y' y'') : Eqv A d M y y'' := by
  have := eqvAdd A h h'
  obtain ⟨z, e, h1, h2⟩ := this
  exact ⟨z, by rw [← e]; ring, h1, h2⟩

theorem eqvSum {ι : Type} {d : ℕ} {M : ℝ} (hM : 0 ≤ M) (t : Finset ι) (y y' : ι → A.B1)
    (h : ∀ j ∈ t, Eqv A d M (y j) (y' j)) : Eqv A d M (∑ j ∈ t, y j) (∑ j ∈ t, y' j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using eqvRefl A 0 hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact eqvAdd A (h a (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem eqvStep {d : ℕ} {M : ℝ} (c : F) (l : ℤ) (h1 : ‖c‖ * (A.ρ ^ p) ^ l ≤ M)
    (h2 : ‖c ^ p‖ * (A.ρ ^ p) ^ (l + d) ≤ M) :
    Eqv A d M (A.a1 (A.trm c l)) (A.a1 (A.trm (c ^ p) (l + d))) := by
  refine ⟨A.trm c l, by rw [pow_mul_term_image_eq_shift], by rwa [normT1], ?_⟩
  rw [normT2]
  convert h2 using 1
  have hρ := A.ρ0.ne'
  rw [zpow_add₀ (pow_ne_zero _ hρ), zpow_natCast, norm_pow, mul_pow]
  have : (A.ρ ^ l) ^ p = (A.ρ ^ p) ^ l := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  rw [this]
  ring

theorem exists_hasSum_sub_of_eqv {d : ℕ} (M : ℕ → ℝ) (y y' : ℕ → A.B1)
    (hM : Filter.Tendsto M Filter.atTop (nhds 0)) (h : ∀ n, Eqv A d (M n) (y n) (y' n)) :
    ∃ z : A.B, HasSum (fun n => y n - y' n) (A.a1 z - A.pw d * A.fa z) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  choose z e h1 h2 using h
  have hr : 0 < (A.ρ ^ p) ^ d := pow_pos (pow_pos A.ρ0 _) _
  have hM2 : Filter.Tendsto (fun n => M n / (A.ρ ^ p) ^ d) Filter.atTop (nhds 0) := by
    simpa using hM.div_const ((A.ρ ^ p) ^ d)
  have hpow : Filter.Tendsto (fun n => ‖A.a2 (z n)‖ ^ p) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ => by positivity) (fun n => ?_) hM2
    rw [le_div_iff₀ hr, mul_comm]
    exact h2 n
  have h3 : Filter.Tendsto (fun n => ‖A.a2 (z n)‖) Filter.atTop (nhds 0) := by
    have hc : Continuous fun x : ℝ => x ^ ((p : ℝ)⁻¹) := by
      exact Real.continuous_rpow_const (by positivity)
    have := (hc.tendsto 0).comp hpow
    have hpp : (0 : ℝ) < (p : ℝ)⁻¹ := by
      have : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
      positivity
    rw [Real.zero_rpow hpp.ne'] at this
    refine this.congr fun n => ?_
    simp only [Function.comp]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ (by exact_mod_cast hp0),
      Real.rpow_one]
  have h4 : Filter.Tendsto z Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h5 := (h3.max hM)
    simp only [max_self] at h5
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h5
    rw [A.nm]
    exact max_le (le_max_of_le_right (h1 n)) (le_max_left _ _)
  have hs : Summable z :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (by rwa [Nat.cofinite_eq_atTop])
  refine ⟨∑' n, z n, ?_⟩
  have s1 := hs.hasSum.map A.a1 (contA1 A)
  have s2 := hs.hasSum.map A.fa (continuous_annulus_frob A)
  have s3 := s1.sub (s2.mul_left (A.pw d))
  have hf : (fun n => y n - y' n) = fun b => (A.a1 ∘ z) b - A.pw d * (A.fa ∘ z) b := funext e
  rw [hf]
  exact s3

end FrobeniusEquivalence
end PhiModuleTheory.C
end
section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.C
namespace BoundedDigitSeries
open FrobeniusEquivalence
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]
variable (A : AnnulusRings p F)

noncomputable def digitBound (p : ℕ) (d : ℕ) (b : ℝ) (i : ℤ) : ℝ := Real.exp (b * (p : ℝ) ^ ((i : ℝ) / d))

theorem pOne : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem bound_mono_index {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b) {i j : ℤ} (h : i ≤ j) :
    digitBound p d b i ≤ digitBound p d b j := by
  unfold digitBound
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hb)
  refine Real.rpow_le_rpow_of_exponent_le (pOne (p := p)).le ?_
  have : (0 : ℝ) < d := by exact_mod_cast hd
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) this.le

theorem digitSum_eq_sum (x : ℤ →₀ F) : A.ds x = ∑ i ∈ x.support, A.trm (x i) i := rfl

theorem annulus_term_zero (i : ℤ) : A.trm 0 i = 0 := by simp [AnnulusRings.trm]

theorem trunc (T : Finset ℤ) (z : ℤ → F) : ∃ x : ℤ →₀ F,
    (∀ i, ‖x i‖ ≤ max ‖z i‖ 0) ∧ A.ds x = ∑ i ∈ T, A.trm (z i) i ∧ ∀ i, x i ≠ 0 → i ∈ T := by
  classical
  refine ⟨Finsupp.onFinset T (fun i => if i ∈ T then z i else 0) (fun i hi => ?_), fun i => ?_, ?_,
    fun i hi => ?_⟩
  · by_contra h
    simp [h] at hi
  · simp only [Finsupp.onFinset_apply]
    split_ifs
    · exact le_max_left _ _
    · simp
  · unfold AnnulusRings.ds AnnulusRings.trm teichmullerDigitSum
    rw [Finsupp.onFinset_sum _ (fun i => by simp)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp [hi]
  · by_contra h
    simp [h] at hi

theorem approxSum {ι E : Type} [SeminormedAddCommGroup E] {f : ι → E} {S : E} (h : HasSum f S)
    {ε : ℝ} (hε : 0 < ε) : ∃ T : Finset ι, ‖S - ∑ i ∈ T, f i‖ < ε := by
  have h1 : Filter.Tendsto (fun s : Finset ι => ∑ b ∈ s, f b) Filter.atTop (nhds S) := by
    simpa [HasSum] using h
  obtain ⟨T, hT⟩ := (Metric.tendsto_nhds.1 h1 ε hε).exists
  exact ⟨T, by rwa [dist_eq_norm, norm_sub_rev] at hT⟩

theorem mergeFin (hM : A.Merge) {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b) (n : ℕ)
    (c : Fin n → F) (s k : Fin n → ℤ) (h : ∀ j, ‖c j‖ ≤ digitBound p d b (k j)) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : ℤ →₀ F, ‖∑ j, (s j : A.B1) * A.a1 (A.trm (c j) (k j)) - A.a1 (A.ds x)‖ < ε ∧
      ∀ i, ‖x i‖ ≤ digitBound p d b i := by
  classical
  obtain ⟨z, hz, hzb⟩ := hM n c s k
  have hbnd : ∀ i, ‖z i‖ ≤ digitBound p d b i := by
    intro i
    have hC : 0 ≤ digitBound p d b i := (Real.exp_pos _).le
    have h1 := hzb i (digitBound p d b i) hC (fun j hj => (h j).trans
      (bound_mono_index hd hb (by have := A.he; omega)))
    have h2 : ‖∑ j with k j = i, (s j : F) * c j‖ ≤ digitBound p d b i := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun j hj => ?_
      have hj' : k j = i := (Finset.mem_filter.1 hj).2
      exact (normInt (s j) (c j)).trans (hj' ▸ h j)
    have h3 := IsUltrametricDist.norm_add_le_max (z i - ∑ j with k j = i, (s j : F) * c j)
      (∑ j with k j = i, (s j : F) * c j)
    rw [sub_add_cancel] at h3
    exact h3.trans (max_le h1 h2)
  obtain ⟨T, hT⟩ := approxSum hz hε
  obtain ⟨x, hx, hxs, -⟩ := trunc A T z
  refine ⟨x, ?_, fun i => (hx i).trans (max_le (hbnd i) (Real.exp_pos _).le)⟩
  have e1 : ∑ j, (s j : A.B1) * A.a1 (A.trm (c j) (k j)) =
      A.a1 (∑ j, (s j : A.B) * A.trm (c j) (k j)) := by simp [map_sum, map_mul]
  rw [e1, ← map_sub, hxs]
  exact (na1 A _).trans_lt hT

theorem mergeFs (hM : A.Merge) {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b) {ι : Type}
    (t : Finset ι) (c : ι → F) (s k : ι → ℤ) (h : ∀ j ∈ t, ‖c j‖ ≤ digitBound p d b (k j)) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ x : ℤ →₀ F, ‖∑ j ∈ t, (s j : A.B1) * A.a1 (A.trm (c j) (k j)) - A.a1 (A.ds x)‖ < ε ∧
      ∀ i, ‖x i‖ ≤ digitBound p d b i := by
  classical
  obtain ⟨x, h1, h2⟩ := mergeFin A hM hd hb t.card (fun j => c (t.equivFin.symm j))
    (fun j => s (t.equivFin.symm j)) (fun j => k (t.equivFin.symm j))
    (fun j => h _ (t.equivFin.symm j).2) ε hε
  refine ⟨x, ?_, h2⟩
  rw [← Finset.sum_coe_sort t, ← Equiv.sum_comp t.equivFin.symm]
  exact h1

theorem bddApprox {d : ℕ} {b : ℝ} {y : A.B1}
    (h : ∀ ε : ℝ, 0 < ε → ∃ y', Bdd A d b y' ∧ ‖y - y'‖ < ε) : Bdd A d b y := by
  intro ε hε
  obtain ⟨y', hy, h1⟩ := h (ε / 2) (by positivity)
  obtain ⟨x, h2, h3⟩ := hy (ε / 2) (by positivity)
  refine ⟨x, ?_, h3⟩
  have : y - A.a1 (A.ds x) = (y - y') + (y' - A.a1 (A.ds x)) := by ring
  rw [this]
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem bddClosed (d : ℕ) (b : ℝ) : IsClosed {y | Bdd A d b y} := by
  refine isClosed_of_closure_subset fun y hy => ?_
  refine bddApprox A fun ε hε => ?_
  obtain ⟨y', h1, h2⟩ := Metric.mem_closure_iff.1 hy ε hε
  exact ⟨y', h1, by rwa [dist_eq_norm] at h2⟩

theorem bddZero (d : ℕ) (b : ℝ) : Bdd A d b 0 := fun ε hε =>
  ⟨0, by simpa [AnnulusRings.ds, teichmullerDigitSum] using hε, fun i => by simpa using (Real.exp_pos _).le⟩

theorem bddMono {d : ℕ} {b b' : ℝ} {y : A.B1} (h : b ≤ b') (hy : Bdd A d b y) : Bdd A d b' y := by
  intro ε hε
  obtain ⟨x, h1, h2⟩ := hy ε hε
  refine ⟨x, h1, fun i => (h2 i).trans (Real.exp_le_exp.2 ?_)⟩
  have : (0 : ℝ) ≤ (p : ℝ) ^ ((i : ℝ) / d) := Real.rpow_nonneg (by positivity) _
  exact mul_le_mul_of_nonneg_right h this

theorem bounded_inner_term {d : ℕ} {b : ℝ} (c : F) (i : ℤ) (h : ‖c‖ ≤ digitBound p d b i) :
    Bdd A d b (A.a1 (A.trm c i)) := by
  classical
  intro ε hε
  refine ⟨Finsupp.single i c, ?_, fun j => ?_⟩
  · have : A.ds (Finsupp.single i c) = A.trm c i := by
      unfold AnnulusRings.ds teichmullerDigitSum
      rw [Finsupp.sum_single_index]
      · rfl
      · simp
    simpa [this] using hε
  · rw [Finsupp.single_apply]
    split_ifs with hj
    · exact hj ▸ h
    · simpa using (Real.exp_pos _).le

theorem bddComb (hM : A.Merge) {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b) {y y' : A.B1} (s s' : ℤ)
    (h : Bdd A d b y) (h' : Bdd A d b y') : Bdd A d b ((s : A.B1) * y + (s' : A.B1) * y') := by
  classical
  intro ε hε
  obtain ⟨x, h1, h2⟩ := h (ε / 3) (by positivity)
  obtain ⟨x', h1', h2'⟩ := h' (ε / 3) (by positivity)
  obtain ⟨w, h3, h4⟩ := mergeFs A hM hd hb (x.support.disjSum x'.support) (Sum.elim x x')
    (Sum.elim (fun _ => s) (fun _ => s')) (Sum.elim id id)
    (by rintro (j | j) _ <;> simp only [Sum.elim_inl, Sum.elim_inr, id] <;> [exact h2 j; exact h2' j])
    (ε / 3) (by positivity)
  refine ⟨w, ?_, h4⟩
  rw [Finset.sum_disjSum] at h3
  simp only [Sum.elim_inl, Sum.elim_inr, id] at h3
  have e1 : ∑ j ∈ x.support, (s : A.B1) * A.a1 (A.trm (x j) j) = (s : A.B1) * A.a1 (A.ds x) := by
    rw [digitSum_eq_sum, map_sum, Finset.mul_sum]
  have e2 : ∑ j ∈ x'.support, (s' : A.B1) * A.a1 (A.trm (x' j) j) =
      (s' : A.B1) * A.a1 (A.ds x') := by
    rw [digitSum_eq_sum, map_sum, Finset.mul_sum]
  rw [e1, e2] at h3
  have : (s : A.B1) * y + (s' : A.B1) * y' - A.a1 (A.ds w) =
      (s : A.B1) * (y - A.a1 (A.ds x)) + (s' : A.B1) * (y' - A.a1 (A.ds x')) +
        ((s : A.B1) * A.a1 (A.ds x) + (s' : A.B1) * A.a1 (A.ds x') - A.a1 (A.ds w)) := by ring
  rw [this]
  have n1 := (normInt s (y - A.a1 (A.ds x))).trans_lt h1
  have n2 := (normInt s' (y' - A.a1 (A.ds x'))).trans_lt h1'
  refine (norm_add_le _ _).trans_lt ?_
  have := norm_add_le ((s : A.B1) * (y - A.a1 (A.ds x))) ((s' : A.B1) * (y' - A.a1 (A.ds x')))
  linarith

theorem bddAdd (hM : A.Merge) {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b) {y y' : A.B1}
    (h : Bdd A d b y) (h' : Bdd A d b y') : Bdd A d b (y + y') := by
  simpa using bddComb A hM hd hb 1 1 h h'

theorem bddNeg (hM : A.Merge) {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b) {y : A.B1}
    (h : Bdd A d b y) : Bdd A d b (-y) := by
  simpa using bddComb A hM hd hb (-1) 0 h (bddZero A d b)

theorem bddFs (hM : A.Merge) {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b) {ι : Type}
    (t : Finset ι) (g : ι → A.B1) (h : ∀ j ∈ t, Bdd A d b (g j)) : Bdd A d b (∑ j ∈ t, g j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using bddZero A d b
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact bddAdd A hM hd hb (h a (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem bddHsum (hM : A.Merge) {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b) {ι : Type}
    (g : ι → A.B1) (y : A.B1) (hs : HasSum g y) (h : ∀ j, Bdd A d b (g j)) : Bdd A d b y := by
  refine bddApprox A fun ε hε => ?_
  obtain ⟨T, hT⟩ := approxSum hs hε
  exact ⟨_, bddFs A hM hd hb T g fun j _ => h j, hT⟩

theorem smallReal {b c L : ℝ} (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) (t : ℝ) :
    L / c * (1 - Real.log (L / (b * c))) ≤ b * Real.exp (c * t) - t * L := by
  have h0 : 0 < L / (b * c) := by positivity
  set s := Real.log (L / (b * c)) with hs
  have h1 : Real.exp s = L / (b * c) := Real.exp_log h0
  have h2 : Real.exp (c * t) = Real.exp s * Real.exp (c * t - s) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : c * t - s + 1 ≤ Real.exp (c * t - s) := Real.add_one_le_exp _
  have h4 : b * Real.exp s = L / c := by rw [h1]; field_simp
  have h5 : 0 ≤ L / c := by positivity
  have h6 : b * Real.exp (c * t) = L / c * Real.exp (c * t - s) := by rw [h2, ← mul_assoc, h4]
  have h7 : L / c * (c * t) = t * L := by field_simp
  rw [h6]
  nlinarith [mul_le_mul_of_nonneg_left h3 h5]

theorem bddSmall (d : ℕ) (b : ℝ) (hd : 0 < d) (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y, ‖y‖ < ε → Bdd A d b y := by
  have hr0 : 0 < A.ρ ^ p := pow_pos A.ρ0 _
  have hr1 : A.ρ ^ p < 1 := pow_lt_one₀ A.ρ0.le A.ρ1 (Fact.out : p.Prime).ne_zero
  have hL : 0 < -Real.log (A.ρ ^ p) := by linarith [Real.log_neg hr0 hr1]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : 0 < Real.log p / d := div_pos (Real.log_pos (pOne (p := p))) hd'
  have hp0 : (0 : ℝ) < p := by linarith [pOne (p := p)]
  set L := -Real.log (A.ρ ^ p) with hLd
  set c := Real.log p / d with hcd
  set ε := Real.exp (L / c * (1 - Real.log (L / (b * c)))) with hεd
  refine ⟨ε, Real.exp_pos _, fun y hy δ hδ => ?_⟩
  obtain ⟨x, hx⟩ := A.dense1 y (min δ ε) (lt_min hδ (Real.exp_pos _))
  refine ⟨x, hx.trans_le (min_le_left _ _), fun i => ?_⟩
  have h1 : ‖A.a1 (A.ds x)‖ < ε := by
    have : A.a1 (A.ds x) = y + -(y - A.a1 (A.ds x)) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hy ?_)
    rw [norm_neg]
    exact hx.trans_le (min_le_right _ _)
  have h2 : ‖x i‖ * (A.ρ ^ p) ^ i < ε := (A.orth1 x i).trans_lt h1
  have h3 : (A.ρ ^ p) ^ i = Real.exp (-(i * L)) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hr0, hLd]
    congr 1
    ring
  have h4 : (p : ℝ) ^ ((i : ℝ) / d) = Real.exp (c * i) := by
    rw [Real.rpow_def_of_pos hp0, hcd]; congr 1; ring
  have h5 := smallReal hb hc hL (i : ℝ)
  rw [h3] at h2
  rw [h4]
  have h6 : ε ≤ Real.exp (b * Real.exp (c * i) - i * L) := Real.exp_le_exp.2 h5
  rw [sub_eq_add_neg, Real.exp_add] at h6
  have h7 := h2.trans_le h6
  exact (mul_lt_mul_iff_left₀ (Real.exp_pos _)).1 h7 |>.le

theorem termEx (c : F) {q : ℝ} (hq : 0 < q) : ∃ b, 0 < b ∧ ‖c‖ ≤ Real.exp (b * q) := by
  refine ⟨‖c‖ / q + 1, by positivity, ?_⟩
  have : (‖c‖ / q + 1) * q = ‖c‖ + q := by field_simp
  rw [this]
  linarith [Real.add_one_le_exp (‖c‖ + q)]

theorem bddEx (hM : A.Merge) (d : ℕ) (y : A.B1) (hd : 0 < d) : ∃ b, 0 < b ∧ Bdd A d b y := by
  classical
  obtain ⟨ε, hε, hs⟩ := bddSmall A d 1 hd one_pos
  obtain ⟨x, hx⟩ := A.dense1 y ε hε
  have h1 : ∀ t : Finset ℤ, ∃ b, 0 < b ∧ Bdd A d b (∑ i ∈ t, A.a1 (A.trm (x i) i)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simpa using bddZero A d 1⟩
    | insert a s ha ih =>
      obtain ⟨b, hb, hbd⟩ := ih
      have hq : 0 < (p : ℝ) ^ ((a : ℝ) / d) :=
        Real.rpow_pos_of_pos (by linarith [pOne (p := p)]) _
      obtain ⟨b', hb', h2⟩ := termEx (x a) hq
      rw [Finset.sum_insert ha]
      refine ⟨max b b', lt_max_of_lt_left hb, bddAdd A hM hd (lt_max_of_lt_left hb).le ?_ ?_⟩
      · exact bddMono A (le_max_right _ _) (bounded_inner_term A _ _ h2)
      · exact bddMono A (le_max_left _ _) hbd
  obtain ⟨b, hb, h2⟩ := h1 x.support
  refine ⟨max b 1, lt_max_of_lt_left hb, ?_⟩
  have h3 : y = (y - A.a1 (A.ds x)) + ∑ i ∈ x.support, A.a1 (A.trm (x i) i) := by
    rw [digitSum_eq_sum, map_sum]; ring
  rw [h3]
  exact bddAdd A hM hd (lt_max_of_lt_left hb).le (bddMono A (le_max_right _ _) (hs _ hx))
    (bddMono A (le_max_left _ _) h2)

end BoundedDigitSeries
end PhiModuleTheory.C
end
section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.C
namespace CarryBound₂
open FrobeniusEquivalence BoundedDigitSeries
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem logReal {lx lr D K Pl : ℝ} (hPl : 0 ≤ Pl) (hD : 0 ≤ D) (hr : lr ≤ 0) {a t b : ℝ}
    (h1 : a ≤ t) (h2 : t ≤ b) :
    lx * Real.exp (Pl * t) + (K + D * t) * lr ≤ max (lx * Real.exp (Pl * a) + (K + D * a) * lr)
      (lx * Real.exp (Pl * b) + (K + D * b) * lr) := by
  rcases le_total 0 lx with hx | hx
  · have hc : ConvexOn ℝ Set.univ
        (fun t : ℝ => lx * Real.exp (Pl * t) + (K + D * t) * lr) := by
      refine ⟨convex_univ, fun x _ y _ α β ha hb hab => ?_⟩
      have E := convexOn_exp.2 (Set.mem_univ (Pl * x)) (Set.mem_univ (Pl * y)) ha hb hab
      simp only [smul_eq_mul] at E ⊢
      have e1 : α * (Pl * x) + β * (Pl * y) = Pl * (α * x + β * y) := by ring
      rw [e1] at E
      have := mul_le_mul_of_nonneg_left E hx
      linear_combination this - K * lr * hab
    exact hc.le_max_of_mem_Icc (Set.mem_univ a) (Set.mem_univ b) ⟨h1, h2⟩
  · refine le_max_of_le_left ?_
    have e1 : Real.exp (Pl * a) ≤ Real.exp (Pl * t) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hPl)
    have e2 : lx * Real.exp (Pl * t) ≤ lx * Real.exp (Pl * a) :=
      mul_le_mul_of_nonpos_left e1 hx
    have e3 : D * a ≤ D * t := mul_le_mul_of_nonneg_left h1 hD
    have e4 : (K + D * t) * lr ≤ (K + D * a) * lr :=
      mul_le_mul_of_nonpos_right (by linarith) hr
    linarith

theorem wExp {x r P : ℝ} (hx : 0 < x) (hr : 0 < r) (hP : 0 < P) (k : ℤ) (d : ℕ) (t : ℤ) :
    x ^ (P ^ t) * r ^ (k + d * t) = Real.exp (Real.log x * Real.exp (Real.log P * t) +
      ((k : ℝ) + (d : ℝ) * t) * Real.log r) := by
  have e1 : P ^ t = Real.exp (Real.log P * t) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hP]
  rw [← e1, Real.exp_add, Real.rpow_def_of_pos hx, ← Real.rpow_intCast r,
    Real.rpow_def_of_pos hr]
  congr 2
  push_cast
  ring

theorem valReal {x r P : ℝ} (hx : 0 ≤ x) (hr0 : 0 < r) (hr1 : r < 1) (hP : 1 < P) (k : ℤ) (d : ℕ)
    {a t b : ℤ} (h1 : a ≤ t) (h2 : t ≤ b) :
    x ^ (P ^ t) * r ^ (k + d * t) ≤
      max (x ^ (P ^ a) * r ^ (k + d * a)) (x ^ (P ^ b) * r ^ (k + d * b)) := by
  have hP0 : 0 < P := by linarith
  rcases hx.eq_or_lt with rfl | hx
  · have : ∀ t : ℤ, (0 : ℝ) ^ (P ^ t) = 0 := fun t =>
      Real.zero_rpow (zpow_pos hP0 t).ne'
    simp [this]
  · rw [wExp hx hr0 hP0, wExp hx hr0 hP0, wExp hx hr0 hP0]
    have h3 := logReal (lx := Real.log x) (lr := Real.log r) (D := d) (K := k) (Pl := Real.log P)
      (Real.log_pos hP).le (Nat.cast_nonneg _) (Real.log_nonpos hr0.le hr1.le) (a := a) (t := t)
      (b := b) (by exact_mod_cast h1) (by exact_mod_cast h2)
    rcases le_max_iff.1 h3 with h | h
    · exact le_max_of_le_left (Real.exp_le_exp.2 h)
    · exact le_max_of_le_right (Real.exp_le_exp.2 h)

variable (A : AnnulusRings p F)

theorem movePos {d : ℕ} {M : ℝ} (c : F) (k : ℤ) (n : ℕ)
    (hV : ∀ t : ℕ, t ≤ n → ‖frob p (t : ℤ) c‖ * (A.ρ ^ p) ^ (k + (d : ℤ) * t) ≤ M) :
    Eqv A d M (A.a1 (A.trm c k)) (A.a1 (A.trm (frob p (n : ℤ) c) (k + (d : ℤ) * n))) := by
  induction n with
  | zero =>
    have h0 : 0 ≤ M := (mul_nonneg (norm_nonneg _)
      (zpow_nonneg (pow_nonneg A.ρ0.le _) _)).trans (hV 0 le_rfl)
    simpa [frobZero] using eqvRefl A (d := d) (A.a1 (A.trm c k)) h0
  | succ n ih =>
    refine eqvTrans A (ih fun t ht => hV t (by omega)) ?_
    have h1 := hV n (by omega)
    have h2 := hV (n + 1) le_rfl
    have e1 : frob p ((n + 1 : ℕ) : ℤ) c = (frob p (n : ℤ) c) ^ p := by
      push_cast; exact frobSucc _ _
    have e2 : k + (d : ℤ) * ((n + 1 : ℕ) : ℤ) = k + (d : ℤ) * n + d := by push_cast; ring
    rw [e1, e2] at h2 ⊢
    exact eqvStep A _ _ h1 h2

theorem eqvMove {d : ℕ} {M : ℝ} (c : F) (k n : ℤ) (h0 : ‖c‖ * (A.ρ ^ p) ^ k ≤ M)
    (h1 : ‖frob p n c‖ * (A.ρ ^ p) ^ (k + (d : ℤ) * n) ≤ M) :
    Eqv A d M (A.a1 (A.trm c k)) (A.a1 (A.trm (frob p n c) (k + (d : ℤ) * n))) := by
  have hr0 : 0 < A.ρ ^ p := pow_pos A.ρ0 _
  have hr1 : A.ρ ^ p < 1 := pow_lt_one₀ A.ρ0.le A.ρ1 (Fact.out : p.Prime).ne_zero
  have e0 : ‖c‖ ^ ((p : ℝ) ^ (0 : ℤ)) * (A.ρ ^ p) ^ (k + (d : ℤ) * 0) ≤ M := by simpa using h0
  have en : ‖c‖ ^ ((p : ℝ) ^ n) * (A.ρ ^ p) ^ (k + (d : ℤ) * n) ≤ M := by rwa [frobNorm] at h1
  rcases le_total 0 n with h | h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    refine movePos A c k m fun t ht => ?_
    rw [frobNorm]
    exact (valReal (norm_nonneg c) hr0 hr1 (pOne (p := p)) k d (a := 0) (b := m)
      (by omega) (by omega)).trans (max_le e0 en)
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
    obtain rfl : n = -(m : ℤ) := by omega
    have h3 := movePos A (d := d) (M := M) (frob p (-(m : ℤ)) c) (k + (d : ℤ) * (-(m : ℤ))) m
      (fun t ht => ?_)
    · have e : frob p (m : ℤ) (frob p (-(m : ℤ)) c) = c := by rw [← frobAdd]; simp [frobZero]
      have e2 : k + (d : ℤ) * (-(m : ℤ)) + (d : ℤ) * m = k := by ring
      rw [e, e2] at h3
      exact eqvSymm A h3
    · rw [← frobAdd, frobNorm]
      have e3 : k + (d : ℤ) * (-(m : ℤ)) + (d : ℤ) * t = k + (d : ℤ) * ((t : ℤ) + -(m : ℤ)) := by
        ring
      rw [e3]
      exact (valReal (norm_nonneg c) hr0 hr1 (pOne (p := p)) k d (a := -(m : ℤ)) (b := 0)
        (by omega) (by omega)).trans (max_le en e0)

theorem eqvMoveSum {ι : Type} {d : ℕ} {M : ℝ} (hM : 0 ≤ M) (t : Finset ι) (c : ι → F)
    (s k n : ι → ℤ) (h0 : ∀ j ∈ t, ‖c j‖ * (A.ρ ^ p) ^ k j ≤ M)
    (h1 : ∀ j ∈ t, ‖frob p (n j) (c j)‖ * (A.ρ ^ p) ^ (k j + (d : ℤ) * n j) ≤ M) :
    Eqv A d M (∑ j ∈ t, (s j : A.B1) * A.a1 (A.trm (c j) (k j)))
      (∑ j ∈ t, (s j : A.B1) * A.a1 (A.trm (frob p (n j) (c j)) (k j + (d : ℤ) * n j))) :=
  eqvSum A hM t _ _ fun j hj => equivalent_intCast_mul A (s j) (eqvMove A _ _ _ (h0 j hj) (h1 j hj))

theorem carryAt {ι : Type} (t : Finset ι) (c : ι → F) (s : ι → ℤ) (i : ℤ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j ∈ t, ‖c j‖ ≤ C) : ∃ q : ℕ → F, (∀ n, ‖q n‖ ≤ C) ∧
      HasSum (fun n : ℕ => A.a1 (A.trm (q n) (i + ((A.e * (n + 1) : ℕ) : ℤ))))
        (∑ j ∈ t, (s j : A.B1) * A.a1 (A.trm (c j) i) -
          A.a1 (A.trm (∑ j ∈ t, (s j : F) * c j) i)) := by
  classical
  obtain ⟨q, h1, h2⟩ := A.carry t.card (fun j => c (t.equivFin.symm j))
    (fun j => s (t.equivFin.symm j)) C hC (fun j => h _ (t.equivFin.symm j).2)
  refine ⟨q, h1, ?_⟩
  have h3 := (h2.mul_right ((A.π ^ i : A.Bˣ) : A.B)).map A.a1 (contA1 A)
  have sw : ∀ {R : Type} [AddCommMonoid R] (g : ι → R),
      ∑ j : Fin t.card, g (t.equivFin.symm j) = ∑ j ∈ t, g j := by
    intro R _ g
    rw [Equiv.sum_comp t.equivFin.symm (fun j : t => g j), Finset.sum_coe_sort]
  rw [sw (fun j => (s j : A.B) * A.tm (c j)), sw (fun j => (s j : F) * c j)] at h3
  have hf : (fun n : ℕ => A.a1 (A.trm (q n) (i + ((A.e * (n + 1) : ℕ) : ℤ)))) =
      A.a1 ∘ fun n : ℕ => A.tm (q n) * (A.π : A.B) ^ (A.e * (n + 1)) * ((A.π ^ i : A.Bˣ) : A.B) := by
    funext n
    simp only [Function.comp, AnnulusRings.trm]
    congr 1
    rw [zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    ring
  have hv : ∑ j ∈ t, (s j : A.B1) * A.a1 (A.trm (c j) i) -
      A.a1 (A.trm (∑ j ∈ t, (s j : F) * c j) i) = A.a1 ((∑ j ∈ t, (s j : A.B) * A.tm (c j) -
        A.tm (∑ j ∈ t, (s j : F) * c j)) * ((A.π ^ i : A.Bˣ) : A.B)) := by
    simp only [AnnulusRings.trm, sub_mul, Finset.sum_mul, map_sub, map_sum, map_mul, map_intCast]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hf, hv]
  exact h3

theorem frobBound {d : ℕ} (hd : 0 < d) {b : ℝ} {c : F} {k : ℤ} (h : ‖c‖ ≤ digitBound p d b k) (n : ℤ) :
    ‖frob p n c‖ ≤ digitBound p d b (k + (d : ℤ) * n) := by
  have hp : (0 : ℝ) < p := by linarith [pOne (p := p)]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [frobNorm]
  refine (Real.rpow_le_rpow (norm_nonneg _) h (zpow_pos hp n).le).trans_eq ?_
  unfold digitBound
  rw [← Real.exp_mul, mul_assoc, ← Real.rpow_intCast, ← Real.rpow_add hp]
  congr 3
  push_cast
  field_simp

theorem carryBdd {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b) {c : F} {i : ℤ} (h : ‖c‖ ≤ digitBound p d b i)
    (e n : ℕ) : ‖c‖ ≤ digitBound p d (b * (p : ℝ) ^ (-(e : ℝ) / d)) (i + ((e * (n + 1) : ℕ) : ℤ)) := by
  have hp : (0 : ℝ) < p := by linarith [pOne (p := p)]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine h.trans ?_
  unfold digitBound
  refine Real.exp_le_exp.2 ?_
  rw [mul_assoc, ← Real.rpow_add hp]
  refine mul_le_mul_of_nonneg_left ?_ hb
  refine Real.rpow_le_rpow_of_exponent_le (pOne (p := p)).le ?_
  push_cast
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hd'.le
  have : (0 : ℝ) ≤ (e : ℝ) * n := by positivity
  nlinarith

end CarryBound₂
end PhiModuleTheory.C
end
