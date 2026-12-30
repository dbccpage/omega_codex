import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Matrices
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Moduli

noncomputable section
namespace RankTwoForms.Integers.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Polynomial Orbits
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q Q' : Width τ} {R : (τ → Qbar) → Prop} {L : Lin} {κ κ' : Type} [Finite κ] [Finite κ'] {𝒜 : Acts Q R L} {a b : τ → Qbar} {ε δ : ℝ}

def Renames (e : κ ≃ κ') (f : L.Map κ κ) (g : L.Map κ' κ') : Prop := ∀ x k, f (fun k => x (e k)) k = g x (e k)

theorem Renames.preimage {e : κ ≃ κ'} {f : L.Map κ κ} {g} (h : Renames e f g) (X : L.Sub κ) : (f.preimage X).reindex e = g.preimage (X.reindex e) := by
  ext x; simp [funext (h x)]

theorem Renames.hasMap {e : κ ≃ κ'} {f : L.Map κ κ} {g} (h : Renames e f g) {P : Class L} (p : P.HasMap f) : P.HasMap g := by
  convert (Class.HasMap.ofMat (.pull e.symm)).comp (p.comp (.ofMat (.pull e))); ext x k; simp [h x]

variable (κ) in
theorem exists_renames : ∃ (n : ℕ) (e : Fin n ≃ κ), (∀ (𝒜 : Acts Q R L) T, Renames e (𝒜.oper _ _ T) (𝒜.oper _ _ T)) ∧
    ∀ {Q'} (𝒥 : Acts (Q.mul Q') R L) (a : ∀ n i, Matrix (Fin (n * Q i) × Fin (Q' i)) (Fin (n * Q i) × Fin (Q' i)) Qbar),
      Renames e (𝒥.op (plane Q Q' _) (plane Q Q' _) (a _)) (𝒥.op (plane Q Q' _) (plane Q Q' _) (a _)) := by
  have k {κ'} [Finite κ'] (e : κ' ≃ κ) {Q} (𝒜 : Acts Q R L) {ι : τ → Type} [∀ i, Fintype (ι i)] (A : Space Q ι κ') (B : Space Q ι κ) (a)
      (h : ∀ i u, B.emb i u = (A.emb i u).map e id) : Renames e (𝒜.op A A a) (𝒜.op B B a) := fun x k => by
    have := Fintype.ofFinite κ; have := Fintype.ofFinite κ'
    rw [Acts.op_apply, Acts.op_apply, ← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ => congrArg (𝒜.act · _ _) ?_
    unfold Space.part; congr! <;> simp [h, Prod.ext_iff]
  let M {κ : Type} {n} (e : κ ≃ Fin n) : Space Q (fun i => Fin (n * Q i)) κ :=
    ⟨fun _ => finProdFinEquiv.symm.trans (e.symm.prodCongr (.refl _)), .of_forall fun _ => Equiv.injective _⟩
  suffices ∀ {m n n'} (u : Fin m ≃ Fin n) (v : κ ≃ Fin n'), n = n' → ∃ e : Fin m ≃ κ,
      (∀ (𝒜 : Acts Q R L) T, Renames e (𝒜.op (M u) (M u) (operMatrix _ _ T)) (𝒜.op (M v) (M v) (operMatrix _ _ T))) ∧
      ∀ {Q'} (𝒥 : Acts (Q.mul Q') R L) (a : ∀ n i, Matrix (Fin (n * Q i) × Fin (Q' i)) (Fin (n * Q i) × Fin (Q' i)) Qbar),
        Renames e (𝒥.op (product (M u) (.block Q')) (product (M u) (.block Q')) (a _)) (𝒥.op (product (M v) (.block Q')) (product (M v) (.block Q')) (a _)) from
    ⟨Nat.card κ, this (Finite.equivFin _) (Finite.equivFin _) (by simp)⟩
  rintro m n _ u v rfl
  exact ⟨u.trans v.symm, fun _ _ => k _ _ _ _ _ (by simp [M]), fun _ _ => k _ _ _ _ _ (by simp [M])⟩

theorem reindex_kernelAt {e : κ ≃ κ'} (h : ∀ T, Renames e (𝒜.oper _ _ T) (𝒜.oper _ _ T)) (a ε) : (kernelAt κ 𝒜 a ε).reindex e = kernelAt κ' 𝒜 a ε :=
  ((h _).preimage _).trans (by rw [Lin.Sub.reindex_eq_map, Lin.Sub.map_bot]; rfl)

variable [PolyClosed R]

variable (R) in
def integralFunctions₂ : Subring (τ → Qbar) := (powerSeqs R).comap (C.compLeft τ)

theorem mem_integers_iff_forall_short_pow : a ∈ integralFunctions₂ R ↔ ∀ ⦃n⦄, Short n → R fun i => a i ^ n i :=
  forall₂_congr fun n _ => ⟨fun h => by simpa [← C_pow, -map_pow] using h.coeffs 0, fun h => by simpa using Planes.IsPoly.const h⟩

variable [Q.Linear]

omit [Q.Linear] in
theorem len_max (ε) : Q.len (max ε 0) = Q.len ε :=
  funext fun i => (le_total ε 0).elim (fun h => by simpa [h, eq_comm] using Q.len_mono h i) fun h => by simp [h]

theorem isMonic_at (h : a ∈ integralFunctions₂ R) (ε) : IsMonic R Q (fun i => (X - C (a i)) ^ Q.len ε i) (max ε 0) :=
  isMonic_pow h (len_max (Q := Q) ε ▸ Q.ratio_len le_sup_right)

theorem kernelAt_anti (h : a ∈ integralFunctions₂ R) (l : δ ≤ ε) : kernelAt κ 𝒜 a ε ≤ kernelAt κ 𝒜 a δ := fun x m => by
  simp only [kernelAt, Lin.Map.mem_preimage, Lin.Sub.mem_bot] at m ⊢
  rw [← 𝒜.rem_rem (isMonic_at h δ) (isMonic_at h ε) (.of_forall fun i => pow_dvd_pow _ (Q.len_mono l i)), m, map_zero]

theorem isOper_dilate (h : a ∈ integralFunctions₂ R) : IsOper R fun i p => p.comp (C (a i) * X) :=
  .of_monomials (fun _ => ⟨by simp, by simp⟩) fun _ s => by simpa using mul_mem (S := Subring _) (s := powerSeqs R) h X_mem_powerSeqs s

theorem dilate_mem (h : a ∈ integralFunctions₂ R) (k : b ∈ integralFunctions₂ R) {x} (m : x ∈ kernelAt κ 𝒜 (fun i => b i * a i) ε) : dilate κ 𝒜 a x ∈ kernelAt κ 𝒜 b ε := by
  simp only [kernelAt, Lin.Map.mem_preimage, Lin.Sub.mem_bot] at m ⊢
  have p := isMonic_at (Q := Q) k ε
  have := 𝒜.oper_rem (κ' := κ) (p.rem.comp (isOper_dilate h)) (isMonic_at (a := fun i => b i * a i) (mul_mem k h) ε) x
  rw [m, map_zero] at this
  refine (𝒜.oper_oper p.rem (isOper_dilate h) (fun i p => by simpa using Acts.degree_affine_le (a i) 0 p) x).trans <|
    .trans (𝒜.oper_ext fun i f => (modByMonic_eq_of_dvd_sub (p.monic i) ?_).symm) this.symm
  obtain ⟨c, e⟩ := dvd_modByMonic_sub f ((X - C (b i * a i)) ^ Q.len ε i)
  rw [← sub_comp, e, mul_comp, pow_comp]
  exact .mul_right (pow_dvd_pow_of_dvd ⟨C (a i), by simp; ring⟩ _) _

variable [Ranked L]

theorem rk_kernelAt (h : a ∈ integralFunctions₂ R) (ε) : rk (kernelAt κ 𝒜 a ε) = Nat.card κ - min (max ε 0) (Nat.card κ) := by
  rw [← 𝒜.rk_polys_eq_min le_sup_right, eq_sub_iff_add_eq]
  convert Lin.Map.rk_ker_add_range (𝒜.rem κ fun i => (X - C (a i)) ^ Q.len ε i); · rfl
  exact le_antisymm (fun x m => Lin.Map.mem_image.2 ⟨x, Lin.Sub.mem_top, 𝒜.rem_of_mem (isMonic_at h ε) m⟩)
    (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (𝒜.rem_mem_polys (isMonic_at h ε) x))

theorem dist_kernelAt (h : a ∈ integralFunctions₂ R) (ε δ) : dist (kernelAt κ 𝒜 a ε) (kernelAt κ 𝒜 a δ) ≤ dist ε δ := by
  wlog l : δ ≤ ε generalizing ε δ; · simpa only [dist_comm] using this δ ε (le_of_not_ge l)
  rw [dist_of_le (kernelAt_anti h l), rk_kernelAt h, rk_kernelAt h, Real.dist_eq]; grind

theorem continuous_kernelAt (h : a ∈ integralFunctions₂ R) : Continuous (kernelAt κ 𝒜 a) := (LipschitzWith.mk_one (dist_kernelAt h)).continuous

theorem preimage_dilate (h : a ∈ integralFunctions₂ R) (k : b ∈ integralFunctions₂ R) (i : Function.Bijective (dilate κ 𝒜 a)) :
    (dilate κ 𝒜 a).preimage (kernelAt κ 𝒜 b ε) = kernelAt κ 𝒜 (fun i => b i * a i) ε :=
  .symm <| eq_of_le_of_rk_le (fun _ m => Lin.Map.mem_preimage.2 (dilate_mem h k m)) <| by
    rw [rk_preimage_eq i, rk_kernelAt k, rk_kernelAt (a := fun i => b i * a i) (mul_mem k h)]

theorem kernelAt_mem (h : a ∈ integralFunctions₂ R) {P : Class L} (c : P.Closed) (m : ∀ n (ε : ℚ), P (kernelAt (Fin n) 𝒜 a ε)) (ε) : P (kernelAt κ 𝒜 a ε) :=
  let ⟨n, _, r, _⟩ := exists_renames (Q := Q) (R := R) (L := L) κ
  Rat.denseRange_cast.induction_on ε ((c κ).preimage (continuous_kernelAt h)) fun ε => reindex_kernelAt (r 𝒜) a ε ▸ P.reindex (m n ε)

variable {K : Lin} [Tensor K] {E : SubField K}

theorem on_kernelAt [ValuedField K] (𝒜 : Ordinary Q R K) (h : a ∈ integralFunctions₂ R) (ε) : On 𝒜.sites (kernelAt κ 𝒜.toActs a ε) :=
  (𝒜.on_oper (isMonic_at (Q := Q) h ε).rem).preimage (Class.bot _)

omit [PolyClosed R] [Q.Linear]

theorem le_adjoin (𝒜 : Acts Q R K) (E t) : E ≤ adjoin 𝒜 E t := le_sInf fun _ h => h.1

theorem kernelAt_adjoin (𝒜 : Acts Q R K) (E t) (k : ℤ) (ε) : adjoin 𝒜 E t (kernelAt κ 𝒜 (fun i => k * t i) ε) :=
  SubField.sInf_apply.2 fun _ h => h.2 κ k ε

end RankTwoForms.Integers.Gauss
