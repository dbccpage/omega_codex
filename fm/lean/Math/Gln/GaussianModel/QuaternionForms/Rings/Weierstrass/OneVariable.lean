import Gln.GaussianModel.QuaternionForms.Rings.Weierstrass.Contraction

noncomputable section
namespace QuaternionForms
open Function
open scoped PowerSeries

variable {B B' Z κ κ' σ : Type} [Ring B] [Ring B'] [Ring Z] [Fintype κ] [Fintype κ']

namespace IsBasisMod
variable {C : B →+* Z} {I : RIdeal Z} {e : κ → B} {ι : κ → Z} {e' : κ' → B} {ι' : κ' → Z}

theorem eq_zero (h : IsBasisMod C I e ι) {r : κ → B} (m : ∑ i, ι i * C (r i) ∈ I) : ∑ i, ι i * C (r i) = 0 := by
  rw [← h.sum_idem]; simp [h.free r m]

theorem extend {a : Z} (h : IsBasisMod C (img a ⊔ I) e ι) (k : IsBasisMod C (RIdeal.colon I a) e' ι') :
    IsBasisMod C I (Sum.elim e e') (Sum.elim ι fun j => a * ι' j) where
  idem := by simp [h.idem, k.idem]
  mul := by simp [h.mul, k.mul, mul_assoc]
  span f := by
    obtain ⟨r, m⟩ := h.span f
    obtain ⟨x, m⟩ := mem_img_sup.1 m
    obtain ⟨s, n⟩ := k.span x
    exact ⟨Sum.elim r s, by simpa [mul_sub, Finset.mul_sum, mul_assoc, ← sub_sub] using add_mem m (RIdeal.mem_colon.1 n)⟩
  free r m := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum] at m
    have n : ∑ i, ι i * C (r (.inl i)) ∈ img a ⊔ I := mem_img_sup.2 ⟨-_, by rwa [mul_neg, sub_neg_eq_add]⟩
    exact Sum.rec (h.free _ n) (k.free _ (by simpa [h.eq_zero n] using m))

theorem eq_of_le {J : RIdeal Z} (h : IsBasisMod C I e ι) (k : IsBasisMod C J e ι) (l : I ≤ J) : I = J :=
  l.antisymm fun f m => let ⟨r, n⟩ := h.span f; by simpa [k.eq_zero (r := r) (by simpa using sub_mem m (l n))] using n

theorem reindex (h : IsBasisMod C I e ι) (p : κ' ≃ κ) : IsBasisMod C I (fun j => e (p j)) fun j => ι (p j) where
  idem _ := h.idem _
  mul _ := h.mul _
  span f := let ⟨r, m⟩ := h.span f; ⟨fun j => r (p j), by rwa [← p.sum_comp] at m⟩
  free r m i := by simpa using h.free (fun i => r (p.symm i)) (by simpa [← p.sum_comp] using m) (p i)

end IsBasisMod

open PowerSeries Series
variable {a b : B⟦X⟧} {e : κ → B} {ι : κ → B⟦X⟧} {e' : κ' → B} {ι' : κ' → B⟦X⟧} {m : ℕ} {I J : RIdeal B⟦X⟧}

theorem Division.times (h : Division a e ι) (k : Division b e' ι') : Division (a * b) (Sum.elim e e') (Sum.elim ι fun j => a * ι' j) := by
  refine ⟨.extend (by simpa using h.1) ?_, fun z => k.regular (h.regular (mul_assoc a .. ▸ z))⟩
  convert k.1; ext f
  simp only [RIdeal.mem_colon, mem_img, Dvd.dvd, mul_assoc]
  exact exists_congr fun c => ⟨fun z => sub_eq_zero.1 (h.regular (by simp [mul_sub, z])), congrArg _⟩

theorem Division.mul_unit (h : Division a e ι) (u : IsUnit b) : Division (a * b) e ι :=
  ⟨by rw [img_mul_unit u]; exact h.1, fun z => u.mul_right_eq_zero.1 (h.regular (mul_assoc a .. ▸ z))⟩

theorem Division.unit_mul (h : Division a e ι) (u : IsUnit b) : Division (b * a) e fun j => b * ι j := by
  have k (f) : b * f ∈ img (b * a) ↔ f ∈ img a := by simp [mem_img, Dvd.dvd, mul_assoc, u.mul_right_inj]
  refine ⟨⟨h.idem, by simp [mul_assoc, h.mul], fun f => ?_, by simpa [mul_assoc, ← Finset.mul_sum, k] using h.free⟩,
    fun z => h.regular (u.mul_right_eq_zero.1 (mul_assoc b .. ▸ z))⟩
  obtain ⟨f, rfl⟩ := u.dvd (a := f)
  simpa [mul_assoc, ← Finset.mul_sum, ← mul_sub, k] using h.span f

theorem Series.X_mem_stab : X ∈ RIdeal.stab I := fun f m => commute_X f ▸ RIdeal.mul_mem m X

theorem IsBasisMod.rem_mul_sum {C : B →+* Z} {I : RIdeal Z} {ι : κ → Z} (h : IsBasisMod C I e ι) (a : Z) (r : κ → B) :
    h.rem (a * ∑ i, ι i * C (r i)) = (h.matrix a).mulVec r := by
  ext; simp [Finset.mul_sum, ← mul_assoc, Matrix.mulVec, dotProduct, matrix_apply]

def Series.mulVecHom (A : Matrix κ κ B) : (κ → B) →+ κ → B := .mk' A.mulVec A.mulVec_add

@[simp] theorem Series.coe_mulVecHom (A : Matrix κ κ B) : ⇑(mulVecHom A) = A.mulVec := rfl

theorem Division.cancel (h : Division a e ι) {f g} (z : a * f = a * g) : f = g := sub_eq_zero.1 (h.regular (by simp [mul_sub, z]))

theorem Division.exists_quotient (h : Division a e ι) : ∃ q : B⟦X⟧ →+ B⟦X⟧, ∀ f, f - ∑ i, ι i * C (h.rem f i) = a * q f := by
  choose q k using fun f => mem_img.1 (h.sub_rem f)
  exact ⟨.mk' q fun _ _ => h.cancel (by simp [← k, mul_add, Finset.sum_add_distrib, add_sub_add_comm]), k⟩

theorem Division.contracts (h : Division a e ι) : Contracts (h.matrix X).mulVec := by
  refine Contracts.intro (T := mulVecHom (h.matrix X)) (fun f => ?_) fun q e => ?_
  · obtain ⟨q, e, -⟩ := contracts_X fun n => ∑ i, ι i * C (f n i)
    refine ⟨fun n => f n + h.rem (X * q (n + 1)), fun n => ?_⟩
    simp only; rw [e (n + 1)]; simp [mul_add, Matrix.mulVec_add, h.rem_mul_sum, h.rem_stab X_mem_stab (X * _)]
  simp only [coe_mulVecHom, ← h.rem_mul_sum] at e
  rw [e, h.rem_eq_zero]
  refine X_mem_stab _ (hasSums_img a (fun n => ∑ i, ι i * C (q (n + 1) i)) fun n => ?_)
  rw [e (n + 1), sub_mem_comm_iff]; exact h.sub_rem _

theorem IsBasisMod.le_of_hasSums (h : IsBasisMod C I e ι) (s : RIdeal.HasSums J) (one : 1 - ∑ i, ι i * C (h.rem 1 i) ∈ J)
    (x : ∀ j, X * ι j - ∑ i, ι i * C (h.rem (X * ι j) i) ∈ J) : I ≤ J := fun f m => by
  obtain ⟨D, d⟩ : ∃ D : B⟦X⟧ →+ B⟦X⟧, ∀ f, D f = f - ∑ i, ι i * C (h.rem f i) :=
    ⟨.mk' (fun f => f - ∑ i, ι i * C (h.rem f i)) (by simp [mul_add, Finset.sum_add_distrib, add_sub_add_comm]), fun _ => rfl⟩
  have lin {f} (m : D f ∈ J) (b) : D (f * C b) ∈ J := by simpa [d, sub_mul, Finset.sum_mul, mul_assoc] using RIdeal.mul_mem m (C b)
  simp only [← d] at one x
  suffices D (tail 0 f) ∈ J by simpa [d, h.rem_eq_zero.2 m] using this
  refine s (fun n => D (tail n f)) fun n => ?_
  rw [tail_eq n, map_add, add_sub_assoc]
  refine add_mem (by simpa using lin one _) ?_
  generalize tail (n + 1) f = g
  convert J.sum_mem (t := .univ) fun j _ => lin (x j) (h.rem g j) using 1
  simp only [← map_sum, mul_assoc, ← Finset.mul_sum]
  simp [d, h.rem_mul_sum, h.rem_stab X_mem_stab g, mul_sub]

theorem Series.regular_of_const (h : ∀ f, a * f = 0 → coeff 0 f = 0) {f} (z : a * f = 0) : f = 0 := by
  ext n
  induction n generalizing f with
  | zero => exact h f z
  | succ n i =>
    obtain ⟨g, rfl⟩ := X_dvd_iff.2 (by simpa using h f z)
    simpa using i (f := g) (X_mul_cancel (by simpa [(commute_X a).left_comm] using z))

theorem Series.mul_tail {f} (z : a * f = 0) : a * tail 1 f = -(tail 1 a * C (coeff 0 f)) := by
  rw [← tail_zero f, tail_eq 0, mul_add, (commute_X a).left_comm] at z
  ext n; simpa [tail, eq_neg_iff_add_eq_zero, add_comm] using congrArg (coeff (n + 1)) z

theorem Division.exists_one_eq (h : Division a e ι) : ∃ (x : B) (y : κ → B), x * coeff 0 a + ∑ j, y j * h.rem (tail 1 a) j = 1 := by
  obtain ⟨q, k⟩ := h.exists_quotient
  have inj {f g} := h.cancel (f := f) (g := g)
  have lin (f b) : q (f * C b) = q f * C b := inj (by rw [← mul_assoc, ← k, ← k]; simp [sub_mul, Finset.sum_mul, mul_assoc])
  have div (f) : q (a * f) = f := inj (by simp [← k, h.rem_eq_zero.2 (mul_mem_img a f)])
  have : 1 * C (coeff 0 a) + ∑ j, X * ι j * C (h.rem (tail 1 a) j) + a * (X * q (tail 1 a)) = a * 1 := by
    rw [(commute_X a).left_comm, ← k]; simpa [mul_sub, Finset.mul_sum, mul_assoc] using (tail_eq 0 a).symm
  have := congrArg (constantCoeff <| q ·) this
  simp only [map_add, map_sum, lin, div] at this
  exact ⟨constantCoeff (q 1), fun j => constantCoeff (q (X * ι j)), by simpa using this⟩

theorem Division.map (h : Division a e ι) (φ : B →+* B') (c : Contracts ((h.matrix X).map φ).mulVec) :
    Division (PowerSeries.map φ a) (fun j => φ (e j)) fun j => PowerSeries.map φ (ι j) := by
  classical
  obtain ⟨ev, I, one, lin, x, -, ker⟩ := Contracts.exists_ideal (B := B') (M := κ → B')
    (T := ⟨⟨_, ((h.matrix X).map φ).mulVec_add⟩, fun _ _ => Matrix.mulVec_smul ..⟩) c fun i => φ (h.rem 1 i)
  replace x (f) : ev (X * f) = ((h.matrix X).map φ).mulVec (ev f) := x f
  have const (b i) : ev (C b) i = φ (h.rem 1 i) * b := by simpa [one] using congrFun (lin 1 b) i
  have key (f i) : ev (PowerSeries.map φ f) i = φ (h.rem f i) := congrFun (Contracts.eval_ext (T := mulVecHom ((h.matrix X).map φ)) c
    (ev.comp (PowerSeries.map φ).toAddMonoidHom) ((φ.toAddMonoidHom.compLeft κ).comp h.rem)
    (fun b => by ext i; simpa [const] using (congrArg φ (h.rem_mul 1 b i)).symm) (by simp [x])
    (fun f => by ext; simp [h.rem_stab X_mem_stab, Matrix.mulVec, dotProduct]) f) i
  have sum (r : κ → B') (i) : ev (∑ j, PowerSeries.map φ (ι j) * C (r j)) i = φ (e i) * r i := by simp [lin, key, h.rem_basis, apply_ite φ]
  have k : IsBasisMod C I (fun j => φ (e j)) fun j => PowerSeries.map φ (ι j) := by
    refine ⟨fun i => by rw [← map_mul, h.idem], fun i => by simpa using congrArg (PowerSeries.map φ) (h.mul i),
      fun f => ⟨ev f, (ker _).2 (funext fun i => ?_)⟩, fun r m i => sum r i ▸ congrFun ((ker _).1 m) i⟩
    rw [map_sub, Pi.sub_apply, sum, ← tail_zero f, tail_eq 0]
    simp [x, const, mul_add, Matrix.mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, ← map_mul φ, h.idem_rem, h.matrix_apply]
  have l : img (PowerSeries.map φ a) ≤ I := by simp [ker, funext_iff, key, h.rem_eq_zero.2 (self_mem_img a)]
  have push {f} (m : f ∈ img a) : PowerSeries.map φ f ∈ img (PowerSeries.map φ a) := mem_img.2 (map_dvd _ (mem_img.1 m))
  have rem := h.rem_map k φ (PowerSeries.map φ) (by simp) (fun _ m => l (push m)) (by simp) (by simp)
  have s (f) : PowerSeries.map φ f - ∑ i, PowerSeries.map φ (ι i) * C (k.rem (PowerSeries.map φ f) i) ∈ img (PowerSeries.map φ a) := by
    simpa [rem] using push (h.sub_rem f)
  obtain rfl := k.le_of_hasSums (hasSums_img _) (by simpa using s 1) (fun j => by convert s (X * ι j) <;> ext (_ | _) <;> simp) |>.antisymm l
  refine ⟨k, regular_of_const fun f z => ?_⟩
  obtain ⟨u, w, e⟩ := h.exists_one_eq
  have t : k.rem (-(PowerSeries.map φ (tail 1 a) * C (coeff 0 f))) = 0 := by
    rw [k.rem_eq_zero]; convert mul_tail z ▸ mul_mem_img _ (tail 1 f); ext; simp [tail]
  simp only [map_neg, neg_eq_zero] at t
  simp only [funext_iff, k.rem_mul, rem, Pi.zero_apply] at t
  have z : φ (coeff 0 a) * coeff 0 f = 0 := by simpa [-coeff_zero_eq_constantCoeff, coeff_mul] using congrArg (coeff 0) z
  simpa [-coeff_zero_eq_constantCoeff, add_mul, Finset.sum_mul, mul_assoc, t, z] using (congrArg (φ · * coeff 0 f) e).symm

theorem Division.iterate_eq (h : Division a e ι) (φ : B →+* B') (m : ℕ) (r : κ → B') :
    ((h.matrix X).map φ).mulVec^[m + 1] r = ((h.matrix (X ^ m)).map φ).mulVec (((h.matrix X).map φ).mulVec r) := by
  have k (m r) : ((h.matrix (X ^ m)).map φ).mulVec (((h.matrix X).map φ).mulVec r) = ((h.matrix (X ^ (m + 1))).map φ).mulVec r := by
    rw [pow_succ, h.matrix_mul (pow_mem X_mem_stab m)]; simp
  induction m generalizing r with
  | zero => rw [k]; simp
  | succ m i => rw [iterate_succ_apply, i, k]

theorem Division.map_of_nilpotent (h : Division a e ι) (φ : B →+* B') (d : ∀ i j, φ (h.matrix (X ^ m) i j) = 0) :
    Division (PowerSeries.map φ a) (fun j => φ (e j)) fun j => PowerSeries.map φ (ι j) :=
  h.map φ (contracts_of_nilpotent (T := mulVecHom ((h.matrix X).map φ)) fun r => (h.iterate_eq φ m r).trans (by
    rw [show (h.matrix (X ^ m)).map φ = 0 from Matrix.ext d, Matrix.zero_mulVec]))

theorem Division.map_of_dvd (h : Division a e ι) (φ : B →+* B') (d : a ∣ X ^ m) :
    Division (PowerSeries.map φ a) (fun j => φ (e j)) fun j => PowerSeries.map φ (ι j) :=
  h.map_of_nilpotent (m := m) φ fun i j => by simp [h.matrix_apply, h.rem_eq_zero.2 (mem_img.2 (d.mul_right _))]

theorem RingFiltration.mul_left (F : RingFiltration B) {n a} (m : a ∈ F n) (b) : b * a ∈ F n := by simpa using F.mul (F.zero b) m
theorem RingFiltration.mul_right (F : RingFiltration B) {n a} (m : a ∈ F n) (b) : a * b ∈ F n := F.mul m (F.zero b)

theorem Division.map_of_filtration (h : Division a e ι) (φ : B →+* B') {F : RingFiltration B'} (c : F.Complete)
    (d : ∀ i j, φ (h.matrix (X ^ m) i j) ∈ F 1) : Division (PowerSeries.map φ a) (fun j => φ (e j)) fun j => PowerSeries.map φ (ι j) := by
  refine h.map φ (Contracts.of_chain (T := .mk' _ (Matrix.mulVec_add _)) (fun n => .pi .univ fun _ => F n)
    (fun r m => funext fun i => c.eq_zero (m · i trivial)) (fun r m => ?_) (fun n r m i _ => (F n).sum_mem fun j _ => F.mul_left (m j trivial) _)
    fun n => ⟨(m + 1) * n, fun r => ?_⟩)
  · choose b l using fun i => c.exists_limit (r · i) (m · i trivial)
    exact ⟨b, fun n i _ => l i n⟩
  induction n with
  | zero => exact fun _ _ => F.zero _
  | succ n k =>
    change ((h.matrix X).map φ).mulVec^[_] r ∈ _
    rw [add_comm n, mul_one_add, iterate_add_apply, h.iterate_eq]
    exact fun i _ => (F _).sum_mem fun j _ => F.mul (d i j) ((F n).sum_mem fun l _ => F.mul_left (k l trivial) _)

theorem Division.map_series (h : Division a e ι) (φ : B →+* MvPowerSeries σ B') (ψ : B →+* B') (c : ∀ b, MvPowerSeries.constantCoeff (φ b) = ψ b)
    (k : Division (PowerSeries.map ψ a) (fun j => ψ (e j)) fun j => PowerSeries.map ψ (ι j)) :
    Division (PowerSeries.map φ a) (fun j => φ (e j)) fun j => PowerSeries.map φ (ι j) := by
  refine h.map φ (.series ?_)
  convert k.contracts; ext i j
  have : PowerSeries.map ψ (X * ι j) = X * PowerSeries.map ψ (ι j) := by simp
  rw [Matrix.map_apply, Matrix.map_apply, c, k.matrix_apply, ← this]
  exact (h.rem_map k.1 ψ (PowerSeries.map ψ) (by simp) (fun _ m => mem_img.2 (map_dvd _ (mem_img.1 m))) (by simp) (by simp) (X * ι j) i).symm

theorem Series.isUnit_of_constantCoeff {f : MvPowerSeries σ B} (u : IsUnit (MvPowerSeries.constantCoeff f)) : IsUnit f :=
  MvPowerSeries.isUnit_iff_constantCoeff.2 u

end QuaternionForms
