import Gln.GaussianModel.RankTwo.Planes.Polynomials.Level

noncomputable section
namespace RankTwoForms.Integers.Jensen
open GaussianFoundations Maass Planes Lin.Sub Finset Filter Polynomial
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker TensorProduct

def diagCoeff (n j b : ℕ) : ℤ := ∑ k ∈ range n, j.choose k * k.choose b * (-1) ^ (b + k)

theorem diagCoeff_eq_zero {n j b : ℕ} (h : n ≤ b ∨ j < b) : diagCoeff n j b = 0 := sum_eq_zero fun k m => by
  simp [Nat.choose_eq_zero_iff] at m ⊢; omega

theorem sum_diagCoeff {A : Type} [CommRing A] {x y : A} {n j q : ℕ} (h : (x - y) ^ n = 0) (l : j < q) :
    ∑ b ∈ range q, diagCoeff n j b * (y ^ (j - b) * x ^ b) = x ^ j := calc
  _ = ∑ k ∈ range n, (x - y) ^ k * y ^ (j - k) * j.choose k := by
    simp only [diagCoeff, Int.cast_sum, sum_mul]; rw [sum_comm]; congr! 1 with k
    obtain lt | le := lt_or_ge j k
    · simp [Nat.choose_eq_zero_of_lt lt]
    rw [sub_pow, sum_mul, sum_mul]
    refine (sum_subset_zero_on_sdiff (by grind) (fun b m => by simp [Nat.choose_eq_zero_of_lt (show k < b by grind)]) fun b m => ?_).symm
    rw [show j - b = k - b + (j - k) by grind]; push_cast; ring
  _ = _ := by
    conv_rhs => rw [← sub_add_cancel x y, add_pow]
    refine sum_congr_of_eq_on_inter (fun k _ m => ?_) (fun k _ m => ?_) (by simp)
    · simp [Nat.choose_eq_zero_of_lt (show j < k by grind)]
    · simp [pow_eq_zero_of_le (show n ≤ k by grind) h]

theorem sum_diagCoeff_rem (a : Qbar) (e e' i u v : ℕ) {j q : ℕ} (l : j < q) :
    ∑ b ∈ range q, (diagCoeff (e' + e) j b : Qbar) * ((X ^ (i + (j - b)) %ₘ (X - C a) ^ e).coeff u * (X ^ b %ₘ (X - C a) ^ e').coeff v) =
      (X ^ i %ₘ (X - C a) ^ e).coeff u * (X ^ j %ₘ (X - C a) ^ e').coeff v := by
  let A (e : ℕ) := AdjoinRoot ((X - C a) ^ e)
  let φ (e u : ℕ) : A e →ₗ[Qbar] Qbar := lcoeff Qbar u ∘ₗ AdjoinRoot.modByMonicHom ((monic_X_sub_C a).pow e)
  have val (e u k : ℕ) : φ e u (AdjoinRoot.root _ ^ k) = (X ^ k %ₘ (X - C a) ^ e).coeff u := by rw [← AdjoinRoot.mk_X, ← map_pow]; rfl
  have nil (k) (f : A k →ₐ[Qbar] A e ⊗[Qbar] A e') : (f (AdjoinRoot.root _) - algebraMap _ _ a) ^ k = 0 := by
    simpa only [map_pow, map_sub, aeval_X, aeval_C] using AdjoinRoot.aeval_algHom_eq_zero _ f
  have := (Commute.all _ _).add_pow_add_eq_zero_of_pow_eq_zero (nil _ Algebra.TensorProduct.includeRight)
    ((neg_pow _ _).trans (mul_eq_zero_of_right _ (nil _ Algebra.TensorProduct.includeLeft)))
  rw [← sub_eq_add_neg, sub_sub_sub_cancel_right] at this
  have := congr(LinearMap.mul' Qbar Qbar (TensorProduct.map (φ e u) (φ e' v) ((AdjoinRoot.root _ ^ i) ⊗ₜ 1 * $(sum_diagCoeff (pow_eq_zero_of_le (Nat.sub_le ..) this) l))))
  simp only [← zsmul_eq_mul, mul_sum, mul_smul_comm, map_sum, map_zsmul] at this
  simpa [← pow_add, val] using this

variable {τ : Scale} {Q Q' : Width τ} {L L' : Lin} (𝒜 : Acts Q Adm L) (ℬ : Acts Q' Adm L)

def Paired : Prop := ∃ act : (∀ i, Matrix (Fin (Q i) × Fin (Q' i)) (Fin (Q i) × Fin (Q' i)) Qbar) → L.Map Unit Unit,
  (∀ a b c, Entries Adm a → Entries Adm b → (∀ᶠ i in τ.𝒰, a i * b i = c i) → act a * act b = act c) ∧
  ∀ a b, Entries Adm a → Entries Adm b → 𝒜.act a * ℬ.act b = act fun i => a i ⊗ₖ b i

theorem oper_unit (T) : 𝒜.oper Unit Unit T = 𝒜.act (operMatrix Q Q T) := by
  have z (u) : (Finite.equivFin Unit u).1 = 0 := by simpa using (Finite.equivFin Unit u).2
  ext x u; simp [Acts.oper_eq_blocks, Acts.blocks, z]; rfl

variable {𝒜 ℬ}

theorem Paired.map (φ : Hom L L') : Paired 𝒜 ℬ → Paired (𝒜.map φ) (ℬ.map φ)
  | ⟨act, m, k⟩ => ⟨fun a => φ.onMap (act a), fun a b c h h' e => by simp [← m a b c h h' e], fun a b h h' => by simp [← k a b h h']⟩

theorem Short.poly {n : τ → ℕ} : Short n → τ.Poly n | ⟨C, h⟩ => ((Scale.Poly.const C).mul .N).mono h

theorem exists_remainder [Q.Linear] [Q'.Linear] {l w : ℝ} (ε ε' : ℝ) (r : Q.Ratio Q' l) (w0 : 0 ≤ w) (fit : w + l < 1) :
    ∃ T : ∀ i, Matrix (Fin (Q i) × Fin (Q' i)) (Fin (Q i) × Fin (Q' i)) Qbar, Entries Adm T ∧ (∀ᶠ i in τ.𝒰,
      (operMatrix Q Q (fun i f => f %ₘ X ^ (Q.len w i + Q' i)) i ⊗ₖ operMatrix Q' Q' (fun i f => f %ₘ X ^ (Q'.len ε' i + Q.len ε i)) i) * T i = T i) ∧
      ∀ c, ∀ᶠ i in τ.𝒰, (operMatrix Q Q (fun i f => f %ₘ Q.root c ε i) i ⊗ₖ operMatrix Q' Q' (fun i f => f %ₘ Q'.root c ε' i) i) * T i =
        operMatrix Q Q (fun i f => f %ₘ X ^ Q.len w i %ₘ Q.root c ε i) i ⊗ₖ operMatrix Q' Q' (fun i f => f %ₘ Q'.root c ε' i) i := by
  let T i : Matrix (Fin (Q i) × Fin (Q' i)) (Fin (Q i) × Fin (Q' i)) Qbar := .of fun u v =>
    if v.1 < Q.len w i ∧ u.1.1 = v.1 + (v.2 - u.2.1) then diagCoeff (Q'.len ε' i + Q.len ε i) v.2 u.2 else 0
  have adm : Entries Adm T := by
    refine .of_fun (fun i (k : (ℕ × ℕ) × ℕ × ℕ) => if k.2.1 < Q.len w i ∧ k.1.1 = k.2.1 + (k.2.2 - k.1.2) then diagCoeff (Q'.len ε' i + Q.len ε i) k.2.2 k.1.2 else 0)
      (fun i k => k.2.2 ≤ Q' i) (.of_forall fun i u v => ⟨((u.1, u.2), v.1, v.2), v.2.2.le, rfl⟩) fun k le => SumClosed.ite (fun _ => ?_) fun _ => SumClosed.zero
    have short := (Q'.short_len ε').add (Q.short_len ε)
    simp only [diagCoeff]; push_cast
    refine SumClosed.long_sum (by simpa using Short.poly short) fun x h => ?_
    obtain ⟨n, h⟩ := h.choice
    refine SumClosed.congr ?_ (h.mono fun _ h => h.2)
    simp only [neg_one_pow_eq_ite]
    exact RingClosed.mul (RingClosed.mul (Adm.choose (Width.Linear.short.mono le) _) (Adm.choose (short.mono (h.mono fun _ h => (mem_range.1 h.1).le)) _))
      (SumClosed.ite (fun _ => RingClosed.one) fun _ => SumClosed.neg RingClosed.one)
  have entry : ∀ᶠ i in τ.𝒰, ∀ S S' u v, ((operMatrix Q Q S i ⊗ₖ operMatrix Q' Q' S' i) * T i) u v = if v.1 < Q.len w i then
      ∑ b ∈ range (Q' i), (diagCoeff (Q'.len ε' i + Q.len ε i) v.2 b : Qbar) * ((S i (X ^ (v.1 + (v.2.1 - b)))).coeff u.1 * (S' i (X ^ b)).coeff u.2) else 0 := by
    filter_upwards [Q.le_len (Q.ratio_add (Q.ratio_len w0) r) fit] with i le S S' u v
    rw [← Nat.cast_one, Q.len_nat] at le
    rw [Matrix.mul_apply]; split
    · rw [Fintype.sum_prod_type_right, sum_range]; congr! 1 with b
      have lt : v.1 + (v.2.1 - b) < Q i := by omega
      rw [Fintype.sum_eq_single ⟨_, lt⟩ fun x n => by simp [T, show x.1 ≠ v.1 + (v.2.1 - b) from Fin.val_ne_of_ne n]]; simp [T, operMatrix, mul_comm, *]
    · simp [T, *]
  refine ⟨T, adm, entry.mono fun i h => Matrix.ext fun u v => ?_, fun c => entry.mono fun i h => Matrix.ext fun u v => ?_⟩
  · rw [h, sum_eq_single_of_mem u.2.1 (by simp) fun b _ n => by simp [coeff_modByMonic_X_pow, n.symm]]
    have := fun h => (Int.cast_eq_zero (α := Qbar)).2 (@diagCoeff_eq_zero (Q'.len ε' i + Q.len ε i) v.2 u.2 h)
    simp only [T, coeff_modByMonic_X_pow, coeff_X_pow, Matrix.of_apply]; clear * - this; grind
  simp only [h, Width.root, sum_diagCoeff_rem _ _ _ _ _ _ v.2.2]; split <;> rename_i lt
  · simp [operMatrix, cut_eq_self, lt]
  · simp [operMatrix, (modByMonic_eq_zero_iff_dvd (monic_X_pow (R := Qbar) _)).2 (pow_dvd_pow X (not_lt.1 lt))]

theorem Paired.polys_le [Ranked L] [Q.Linear] [Q'.Linear] (h : Paired 𝒜 ℬ) {l w ε ε' : ℝ} (r : Q.Ratio Q' l) (w0 : 0 ≤ w) (fit : w + l < 1) (e : 0 ≤ ε) (e' : 0 ≤ ε') {θ}
    (r' : Q'.Ratio (Q.len ε) θ) {α : Type*} (s : Finset α) (c : α → Qbar) :
    𝒜.polys Unit w ≤ 𝒜.polys Unit (w + l) ⊓ ℬ.polys Unit (ε' + θ) ⊔ s.inf fun a => 𝒜.kernel Unit 1 (c a) ε ⊔ ℬ.kernel Unit 1 (c a) ε' := by
  obtain ⟨act, mul, kron⟩ := h
  obtain ⟨T, adm, low, jet⟩ := exists_remainder ε ε' r w0 fit
  have ent {Q : Width τ} [Q.Linear] {S} (h : IsOper Adm S) : Entries Adm (operMatrix Q Q S) := h.entries Width.Linear.short
  have two {S S'} (h : IsOper Adm S) (h' : IsOper Adm S') : 𝒜.oper Unit Unit S * ℬ.oper Unit Unit S' = act fun i => operMatrix Q Q S i ⊗ₖ operMatrix Q' Q' S' i := by
    rw [oper_unit, oper_unit, kron _ _ (ent h) (ent h')]
  have prod {m m' t t'} (h : IsMonic Adm Q m t) (h' : IsMonic Adm Q' m' t') (c e) : 𝒜.rem Unit m * ℬ.rem Unit m' * act T = act c :=
    (congrArg (· * _) (two h.rem h'.rem)).trans (mul _ _ c ((ent h.rem).kronecker (ent h'.rem) fun _ _ => RingClosed.mul) adm e)
  have comm {S S'} (h : IsOper Adm S) (h' : IsOper Adm S') : 𝒜.oper Unit Unit S * ℬ.oper Unit Unit S' = ℬ.oper Unit Unit S' * 𝒜.oper Unit Unit S := by
    have a := kron _ _ (ent h) .one; have b := kron _ _ .one (ent h')
    rw [Acts.act_one] at a b; rw [mul_one] at a; rw [one_mul] at b
    rw [oper_unit, oper_unit, kron _ _ (ent h) (ent h'), a, b]
    exact (mul _ _ _ (Entries.one.kronecker (ent h') fun _ _ => RingClosed.mul) ((ent h).kronecker .one fun _ _ => RingClosed.mul)
      (.of_forall fun i => by simp [← Matrix.mul_kronecker_mul])).symm
  have swap {m m' t t'} (h : IsMonic Adm Q m t) (h' : IsMonic Adm Q' m' t') : 𝒜.rem Unit m * ℬ.rem Unit m' = ℬ.rem Unit m' * 𝒜.rem Unit m := comm h.rem h'.rem
  have q : IsMonic Adm Q _ _ := .X_pow (Q.ratio_add (Q.ratio_len w0) r)
  have q' : IsMonic Adm Q' _ _ := .X_pow (Q'.ratio_add (Q'.ratio_len e') r')
  intro x m
  refine mem_sup.2 ⟨act T x, mem_inf.2 ⟨?_, ?_⟩, x - act T x, mem_finsetInf.2 fun a _ => ?_, by simp⟩
  · rw [← prod q q' T low]; simpa using 𝒜.rem_mem_polys q _
  · rw [← prod q q' T low, swap q q']; simpa using ℬ.rem_mem_polys q' _
  have h : IsMonic Adm Q (Q.root (c a) ε) ε := .root (by simp) e
  have h' : IsMonic Adm Q' (Q'.root (c a) ε') ε' := .root (by simp) e'
  have jet := prod h h' _ (jet (c a))
  rw [← two (h.rem.comp (.cut _)) h'.rem, comm (h.rem.comp (.cut _)) h'.rem, swap h h', ← Acts.rem] at jet
  have jet := congr($jet x)
  simp only [Lin.Map.mul_apply] at jet
  rw [← 𝒜.oper_rem_X_pow h.rem, ← 𝒜.cut_eq, 𝒜.mem_polys.1 m, ← Acts.rem] at jet
  rw [𝒜.kernel_eq (by simp) e, ℬ.kernel_eq (by simp) e', Acts.multiples, Acts.multiples, 𝒜.polys_eq_top (by simp), ℬ.polys_eq_top (by simp)]
  exact mem_sup.2 ⟨_, by simp [𝒜.rem_rem h h], 𝒜.rem Unit (Q.root (c a) ε) (x - act T x), by simp [jet], sub_add_cancel ..⟩

end RankTwoForms.Integers.Jensen
