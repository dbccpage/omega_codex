import Gln.PCurvature.GrothendieckKatz.Basic.Construction

noncomputable section

open scoped Matrix Kronecker

namespace GrothendieckKatz

namespace Frobenius

variable {k S ι κ : Type} [CommRing k] [CommRing S] [Algebra k S] {B : Subring S} {p : ℕ}

theorem sum_choose_prime (hp : p.Prime) (f : ℕ → ℕ → S) (hf : ∀ i j, f i j ∈ B) :
    ∃ b ∈ B, ∑ i ∈ Finset.range (p + 1), p.choose i • f i (p - i) = f p 0 + f 0 p + p * b := by
  refine ⟨∑ i ∈ Finset.Ico 1 p, (p.choose i / p) • f i (p - i),
    sum_mem fun i _ => nsmul_mem (hf _ _) _, ?_⟩
  have hinner : ∀ i ∈ Finset.Ico 1 p,
      p.choose i • f i (p - i) = (p : S) * (p.choose i / p) • f i (p - i) := by
    intro i hi
    obtain ⟨hpos, hlt⟩ := Finset.mem_Ico.1 hi
    rw [← nsmul_eq_mul, smul_smul, Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) hlt)]
  rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hp.pos, Finset.sum_congr rfl hinner,
    ← Finset.mul_sum, Nat.choose_self, Nat.choose_zero_right, one_smul, one_smul, Nat.sub_self,
    Nat.sub_zero]
  ring

theorem map_mul_derivation [Fintype ι] (D : Derivation k S S) (X Y : Matrix ι ι S) :
    (X * Y).map D = X * Y.map D + X.map D * Y := by
  ext s t
  simp [Matrix.mul_apply, Finset.sum_add_distrib, mul_comm]

theorem map_kronecker_derivation (D : Derivation k S S) (X : Matrix ι ι S) (Y : Matrix κ κ S) :
    (X ⊗ₖ Y).map D = X ⊗ₖ Y.map D + X.map D ⊗ₖ Y := by
  ext s t
  simp [mul_comm]

theorem one_apply_mem [DecidableEq ι] (s t : ι) : (1 : Matrix ι ι S) s t ∈ B := by
  rw [Matrix.one_apply]
  split_ifs
  exacts [one_mem B, zero_mem B]

theorem lieAct_apply_mem {n : ℕ} {A : Matrix (Fin n) (Fin n) S} (hA : ∀ i j, A i j ∈ B)
    (c : Construction) (s t : c.Index n) : c.lieAct A s t ∈ B := by
  obtain ⟨N, rfl⟩ : ∃ N : Matrix (Fin n) (Fin n) B, N.map B.subtype = A :=
    ⟨Matrix.of fun i j => ⟨A i j, hA i j⟩, rfl⟩
  rw [c.lieAct_map]
  exact (c.lieAct N s t).2

def PowerCongr [Fintype ι] [dec : DecidableEq ι] (B : Subring S) (p : ℕ) (D : S → S)
    (A N : Matrix ι ι S) : Prop :=
  ∀ s t, ∃ b ∈ B, iterMatrix D A p s t = N s t + p * b

theorem PowerCongr.congr_decidableEq [Fintype ι] {d d' : DecidableEq ι} {D : S → S}
    {A N : Matrix ι ι S} (h : PowerCongr (dec := d) B p D A N) :
    PowerCongr (dec := d') B p D A N := by
  obtain rfl := Subsingleton.elim d d'
  exact h

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {D : Derivation k S S}
  {A N : Matrix ι ι S} {A' N' : Matrix κ κ S}

theorem iterMatrix_apply_mem (hD : Set.MapsTo D B B) (hA : ∀ s t, A s t ∈ B) (m : ℕ) (s t : ι) :
    iterMatrix D A m s t ∈ B := by
  induction m generalizing s with
  | zero => exact one_apply_mem s t
  | succ m ih =>
    rw [iterMatrix, Matrix.add_apply, Matrix.mul_apply]
    exact B.add_mem (hD (ih s)) (sum_mem fun u _ => mul_mem (hA s u) (ih u))

theorem iterMatrix_zero_matrix {m : ℕ} (hm : 1 ≤ m) : iterMatrix D (0 : Matrix ι ι S) m = 0 := by
  induction m, hm using Nat.le_induction with
  | base =>
    ext s t
    simp [iterMatrix, Matrix.one_apply, apply_ite D]
  | succ m _ ih => simp [iterMatrix, ih]

theorem iterMatrix_fromBlocks (m : ℕ) : iterMatrix D (Matrix.fromBlocks A 0 0 A') m =
    Matrix.fromBlocks (iterMatrix D A m) 0 0 (iterMatrix D A' m) := by
  induction m with
  | zero => exact Matrix.fromBlocks_one.symm
  | succ m ih =>
    simp [iterMatrix, ih, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]

theorem iterMatrix_eq_sum_choose (F : ℕ → ℕ → Matrix ι ι S) (h₀ : F 0 0 = 1)
    (hF : ∀ i j, (F i j).map D + A * F i j = F i (j + 1) + F (i + 1) j) (m : ℕ) :
    iterMatrix D A m = ∑ i ∈ Finset.range (m + 1), m.choose i • F i (m - i) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : Matrix ι ι S →+ Matrix ι ι S, ∀ X, θ X = X.map D + A * X :=
    ⟨D.toLinearMap.toAddMonoidHom.mapMatrix + AddMonoidHom.mulLeft A, fun _ => rfl⟩
  induction m with
  | zero => simp [iterMatrix, h₀]
  | succ m ih =>
    rw [Finset.sum_choose_succ_nsmul F m, iterMatrix, ← hθ, ih, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_nsmul, hθ, hF, smul_add, Nat.sub_add_comm (Finset.mem_range_succ_iff.1 hi)]

theorem powerCongr_of_leibniz (hp : p.Prime) (F : ℕ → ℕ → Matrix ι ι S) (h₀ : F 0 0 = 1)
    (hB : ∀ i j s t, F i j s t ∈ B)
    (hF : ∀ i j, (F i j).map D + A * F i j = F i (j + 1) + F (i + 1) j) :
    PowerCongr B p D A (F p 0 + F 0 p) := by
  intro s t
  rw [iterMatrix_eq_sum_choose F h₀ hF, Matrix.sum_apply]
  exact sum_choose_prime hp (fun i j => F i j s t) fun i j => hB i j s t

theorem PowerCongr.of_eq (h : iterMatrix D A p = N) : PowerCongr B p D A N :=
  fun s t => ⟨0, zero_mem B, by rw [h, mul_zero, add_zero]⟩

theorem PowerCongr.dual (h : PowerCongr B p D A N) (hp : p.Prime) (hD : Set.MapsTo D B B)
    (hA : ∀ s t, A s t ∈ B) : PowerCongr B p D (-Aᵀ) (-Nᵀ) := by
  have hdual := iterMatrix_apply_mem (A := -Aᵀ) hD fun s t => B.neg_mem (hA t s)
  have hpairing : PowerCongr B p D 0 ((iterMatrix D (-Aᵀ) p)ᵀ * 1 + 1ᵀ * iterMatrix D A p) := by
    refine powerCongr_of_leibniz hp (fun i j => (iterMatrix D (-Aᵀ) i)ᵀ * iterMatrix D A j)
      (by simp [iterMatrix]) (fun i j s t => ?_) fun i j => ?_
    · exact B.sum_mem fun u _ => B.mul_mem (hdual i u s) (iterMatrix_apply_mem hD hA j u t)
    · simp only [iterMatrix, map_mul_derivation, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.transpose_map]
      noncomm_ring
  intro s t
  obtain ⟨a, ha, ea⟩ := hpairing t s
  obtain ⟨b, hb, eb⟩ := h t s
  refine ⟨-(a + b), neg_mem (add_mem ha hb), ?_⟩
  rw [iterMatrix_zero_matrix hp.one_le, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul,
    Matrix.zero_apply, Matrix.add_apply, Matrix.transpose_apply] at ea
  rw [Matrix.neg_apply, Matrix.transpose_apply]
  linear_combination -ea - eb

theorem PowerCongr.sum (h : PowerCongr B p D A N) (h' : PowerCongr B p D A' N') :
    PowerCongr B p D (Matrix.fromBlocks A 0 0 A') (Matrix.fromBlocks N 0 0 N') := by
  rw [PowerCongr, iterMatrix_fromBlocks]
  rintro (s | s) (t | t)
  exacts [h s t, ⟨0, zero_mem B, by simp⟩, ⟨0, zero_mem B, by simp⟩, h' s t]

theorem PowerCongr.tensor (h : PowerCongr B p D A N) (h' : PowerCongr B p D A' N') (hp : p.Prime)
    (hD : Set.MapsTo D B B) (hA : ∀ s t, A s t ∈ B) (hA' : ∀ s t, A' s t ∈ B) :
    PowerCongr (ι := ι × κ) B p D (A ⊗ₖ 1 + 1 ⊗ₖ A') (N ⊗ₖ 1 + 1 ⊗ₖ N') := by
  have hleibniz : PowerCongr (ι := ι × κ) B p D (A ⊗ₖ 1 + 1 ⊗ₖ A')
      (iterMatrix D A p ⊗ₖ 1 + 1 ⊗ₖ iterMatrix D A' p) := by
    refine powerCongr_of_leibniz hp (fun i j => iterMatrix D A i ⊗ₖ iterMatrix D A' j)
      Matrix.one_kronecker_one (fun i j s t => ?_) fun i j => ?_
    · exact B.mul_mem (iterMatrix_apply_mem hD hA i _ _) (iterMatrix_apply_mem hD hA' j _ _)
    · simp only [iterMatrix, map_kronecker_derivation, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.add_kronecker, Matrix.kronecker_add]
      abel
  intro s t
  obtain ⟨a, ha, ea⟩ := hleibniz s t
  obtain ⟨b, hb, eb⟩ := h s.1 t.1
  obtain ⟨b', hb', eb'⟩ := h' s.2 t.2
  refine ⟨_, B.add_mem ha (B.add_mem (B.mul_mem hb (one_apply_mem s.2 t.2))
    (B.mul_mem hb' (one_apply_mem s.1 t.1))), ?_⟩
  simp only [ea, Matrix.add_apply, Matrix.kroneckerMap_apply, eb, eb']
  ring

theorem zeroModP_linearForm {L : Type} [Field L] (ℓ : Matrix ι ι L →ₗ[L] L) {X : ℕ → Matrix ι ι L}
    (hX : ∀ s t, ZeroModP fun p => X p s t) : ZeroModP fun p => ℓ (X p) := by
  refine zeroModP_congr (zeroModP_sum fun s => zeroModP_sum fun t =>
    zeroModP_mul (hX s t) (ℓ (Matrix.single s t 1))) fun p => ?_
  conv_rhs => rw [Matrix.matrix_eq_sum_single (X p)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

end Frobenius

open Frobenius

theorem iterMatrix_lieAct {k S : Type} [CommRing k] [CommRing S] [Algebra k S] {n p : ℕ}
    (hp : p.Prime) (B : Subring S) (D : Derivation k S S) (hD : Set.MapsTo D B B)
    (A : Matrix (Fin n) (Fin n) S) (hA : ∀ i j, A i j ∈ B) (c : Construction) (s t : c.Index n) :
    ∃ b ∈ B, iterMatrix D (c.lieAct A) p s t = c.lieAct (iterMatrix D A p) s t + p * b := by
  revert s t
  change PowerCongr B p D (c.lieAct A) (c.lieAct (iterMatrix D A p))
  have hmem := Frobenius.lieAct_apply_mem hA
  induction c with
  | unit =>
    exact (PowerCongr.of_eq (ι := Unit) (iterMatrix_zero_matrix hp.one_le)).congr_decidableEq
  | self => exact (PowerCongr.of_eq (D := D) (A := A) (p := p) rfl).congr_decidableEq
  | dual c ih => exact ih.dual hp hD (hmem c)
  | sum c c' ih ih' => exact (ih.sum ih').congr_decidableEq
  | tensor c c' ih ih' => exact (ih.tensor ih' hp hD (hmem c) (hmem c')).congr_decidableEq

variable {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]

theorem Frobenius.zeroModP_iterMatrix_lieAct_sub {n : ℕ} (D : Derivation k L L)
    (A : Matrix (Fin n) (Fin n) L) (c : Construction) (s t : c.Index n) :
    ZeroModP fun p => (iterMatrix D (c.lieAct A) p - c.lieAct (iterMatrix D A p)) s t := by
  obtain ⟨d, x, hx⟩ := exists_basis k L
  obtain ⟨R, hR, hA, hD⟩ := exists_stable hx D (Set.finite_range fun i : Fin n × Fin n => A i.1 i.2)
  refine ⟨R, 0, hR, fun p _ hp => ?_⟩
  obtain ⟨b, hb, e⟩ := iterMatrix_lieAct hp R.toSubring D hD A (fun i j => hA ⟨(i, j), rfl⟩) c s t
  exact ⟨b, hb, sub_eq_of_eq_add' e⟩

theorem PowersIn.lieAct {n : ℕ} {D : Derivation k L L} {A : Matrix (Fin n) (Fin n) L}
    {𝔥 : Set (Matrix (Fin n) (Fin n) L)} (h : PowersIn D A 𝔥) (c : Construction)
    {𝔥' : Set (Matrix (c.Index n) (c.Index n) L)} (h' : ∀ N ∈ 𝔥, c.lieAct N ∈ 𝔥') :
    PowersIn D (c.lieAct A) 𝔥' := by
  intro ℓ hℓ
  let ρ : Matrix (Fin n) (Fin n) L →ₗ[L] Matrix (c.Index n) (c.Index n) L :=
    { toFun := c.lieAct, map_add' := c.lieAct_add, map_smul' := c.lieAct_smul }
  have hmain : ZeroModP fun p => ℓ (c.lieAct (iterMatrix D A p)) :=
    h (ℓ ∘ₗ ρ) fun N hN => hℓ _ (h' N hN)
  have herror := zeroModP_linearForm ℓ (zeroModP_iterMatrix_lieAct_sub D A c)
  exact zeroModP_congr (zeroModP_add herror hmain) fun p => by rw [map_sub, sub_add_cancel]

end GrothendieckKatz
