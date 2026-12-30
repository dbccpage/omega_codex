import Gln.GaussianModel.QuaternionForms.Rings.Weierstrass.OneVariable

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function MvPowerSeries Series
open scoped PowerSeries

variable {B Z κ σ : Type} [Ring B] [Ring Z] [Fintype κ]

namespace Series
variable {i l : σ} {m : σ →₀ ℕ} {f g : MvPowerSeries σ B} {a : B⟦X⟧}

def without (i : σ) : Subring (MvPowerSeries σ B) where
  carrier := {f | ∀ m : σ →₀ ℕ, m i ≠ 0 → coeff m f = 0}
  zero_mem' := by simp
  one_mem' m n := coeff_monomial_ne (n := 0) (by rintro rfl; simp at n) (1 : B)
  add_mem' := by simp +contextual
  neg_mem' := by simp
  mul_mem' h k m n := by
    classical
    refine (coeff_mul ..).trans (Finset.sum_eq_zero fun p e => ?_)
    obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 e
    by_cases z : p.1 i = 0
    exacts [by simp [k p.2 (by simpa [z] using n)], by simp [h _ z]]

theorem inVar_mem_without (n : l ≠ i) : inVar i a ∈ without l := fun _ h => coeff_inVar_eq_zero n h a
@[simp] theorem C_mem_without (b : B) : C b ∈ without i := fun m n => coeff_monomial_ne (n := 0) (by rintro rfl; simp at n) b

def slice (i : σ) (m : σ →₀ ℕ) : MvPowerSeries σ B →+ B⟦X⟧ := .mk' (fun f => .mk fun n => coeff (m.update i n) f) fun _ _ => rfl

theorem coeff_slice (n) : PowerSeries.coeff n (slice i m f) = coeff (m.update i n) f := PowerSeries.coeff_mk n fun n => coeff (m.update i n) f
@[simp] theorem slice_update (n) : slice i (m.update i n) f = slice i m f := by ext; simp [coeff_slice]
theorem slice_ext (i) (h : ∀ m, slice i m f = slice i m g) : f = g := by ext m; simpa [coeff_slice] using congrArg (PowerSeries.coeff (m i)) (h m)

theorem slice_without (h : f ∈ without i) : slice i m f = .C (coeff (m.update i 0) f) := by
  classical
  ext (_ | n) <;> rw [coeff_slice] <;> simp
  exact h _ (by simp)

@[simp] theorem slice_mul : slice i m (inVar i a * f) = a * slice i m f := by
  classical
  ext n; rw [coeff_slice, coeff_mul, PowerSeries.coeff_mul]
  refine (Finset.sum_of_injOn (fun p => (.single i p.1, m.update i p.2)) (fun p _ q _ e => ?_) (fun p e => ?_) (fun p e k => ?_) (by simp [coeff_slice])).symm
  · simpa using congrArg (fun p => (p.1 i, p.2 i)) e
  · simp at e ⊢; ext j; by_cases h : j = i <;> simp [h, e]
  by_cases! h : ∃ j ≠ i, p.1 j ≠ 0
  · obtain ⟨j, n, h⟩ := h; rw [coeff_inVar_eq_zero n h, zero_mul]
  replace e (j) := congrArg (· j) (Finset.HasAntidiagonal.mem_antidiagonal.1 e)
  refine (k ⟨(p.1 i, p.2 i), by simpa using e i, ?_⟩).elim
  ext j <;> by_cases n : j = i <;> simp [n, h]
  simpa [n, h] using (e j).symm

def along (i : σ) (T : B⟦X⟧ →+ B⟦X⟧) : MvPowerSeries σ B →+ MvPowerSeries σ B :=
  .mk' (fun f m => PowerSeries.coeff (m i) (T (slice i m f))) fun _ _ => by simp only [map_add]; rfl

theorem coeff_along (T) : coeff m (along i T f) = PowerSeries.coeff (m i) (T (slice i m f)) := rfl
@[simp] theorem slice_along (T) : slice i m (along i T f) = T (slice i m f) := by classical ext; simp [coeff_slice, coeff_along]

structure IsSeriesDivision (i : σ) (a : B⟦X⟧) (e : κ → B) (ι : κ → B⟦X⟧) where
  Q : MvPowerSeries σ B →+ MvPowerSeries σ B
  R : κ → MvPowerSeries σ B →+ MvPowerSeries σ B
  eq (f : MvPowerSeries σ B) : inVar i a * Q f + ∑ j, inVar i (ι j) * R j f = f
  mem : ∀ j f, R j f ∈ without i
  mem_other : ∀ j {l f}, l ≠ i → f ∈ without l → R j f ∈ without l
  unique {f q : MvPowerSeries σ B} {r : κ → MvPowerSeries σ B} : (∀ j, r j ∈ without i) → inVar i a * q + ∑ j, inVar i (ι j) * r j = f → Q f = q ∧ ∀ j, R j f = C (e j) * r j

theorem nonempty_isSeriesDivision {e : κ → B} {ι} (h : Division a e ι) (i : σ) : Nonempty (IsSeriesDivision i a e ι) := by
  classical
  obtain ⟨q, k⟩ := h.exists_quotient
  refine ⟨along i q, fun j => along i (.mk' (fun f => .C (h.rem f j)) (by simp)), fun f => slice_ext i (by simp [← k]),
    fun j f m n => by simp [coeff_along, PowerSeries.coeff_C, n], fun j l f d w m n => ?_, fun {f p r} w z => ?_⟩
  · rw [coeff_along, show slice i m f = 0 from PowerSeries.ext fun _ => (coeff_slice _).trans (w _ (by simpa [d]))]; simp
  have s (m) := congrArg (slice i m) z.symm
  simp only [map_add, map_sum, slice_mul, slice_without (w _)] at s
  have t (m) := h.rem_eq (f := slice i m f) (by rw [s, add_sub_cancel_right]; simp)
  refine ⟨slice_ext i fun m => h.cancel ?_, fun j => slice_ext i fun m => ?_⟩
  · simp only [slice_along, ← k, t, h.sum_idem]; simp [s]
  · rw [← inVar_C i, slice_mul]; simp [t, slice_without (w _)]

theorem IsSeriesDivision.comm {e : κ → B} {ι} (D : IsSeriesDivision i a e ι) {c} (w : c ∈ without i) (p : Commute (inVar i a) c) (q : ∀ j, Commute (C (e j)) c)
    (r : ∀ j, Commute (inVar i (ι j)) c) (f) : D.Q (c * f) = c * D.Q f ∧ ∀ j, D.R j (c * f) = c * D.R j f := by
  refine (D.unique (q := c * D.Q f) (fun j => mul_mem w (D.mem j f)) ?_).imp id fun k j => ?_
  · simp only [(r _).left_comm, p.left_comm, ← Finset.mul_sum, ← mul_add, D.eq]
  · rw [k, (q j).left_comm, ← (D.unique (D.mem · f) (D.eq f)).2]

end Series

variable [Fintype σ]

theorem MvDivision.regular {C : B →+* Z} {a : σ → Z} {e : κ → B} {ι : κ → Z} (h : MvDivision C a e ι) {i : σ} {f : Z}
    (m : a i * f ∈ ⨆ j ≠ i, img (a j)) : f ∈ ⨆ j ≠ i, img (a j) := by
  classical
  obtain ⟨x, k⟩ := (mem_iSup_img (a := fun j => if j = i then 0 else a j)).1 (iSup_mono (f := fun j => ⨆ _ : j ≠ i, img (a j)) (by simp +contextual) m)
  obtain ⟨y, l⟩ := h.koszul (fun j => (if j = i then f else 0) - if j = i then 0 else x j) (by simp [mul_sub, k])
  replace l := l i
  simp only [ite_true, sub_zero] at l
  refine l ▸ sum_mem fun j _ => ?_
  by_cases n : j = i
  exacts [by simp [n], Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem n (mul_mem_img _ _))]

theorem Series.koszul_of_regular {a : σ → Z} (c : ∀ i j, Commute (a i) (a j)) (Q : σ → Z →+ Z) (d : ∀ i f, Q i (a i * f) = f)
    (o : ∀ i j f, j ≠ i → Q i (a j * f) = a j * Q i f) (s : Finset σ) (q : σ → Z) (z : ∑ i ∈ s, a i * q i = 0) :
    ∃ h : σ → σ → Z, ∀ i ∈ s, q i = ∑ j ∈ s, a j * (h i j - h j i) := by
  classical
  induction s using Finset.induction generalizing q with
  | empty => simp
  | insert i s n ind =>
    have ne {j} (m : j ∈ s) : j ≠ i := by grind
    rw [Finset.sum_insert n] at z
    have e := congrArg (Q i) z
    rw [map_add, map_sum, d, Finset.sum_congr rfl fun j m => o i j _ (ne m), map_zero, add_eq_zero_iff_eq_neg] at e
    obtain ⟨h, k⟩ := ind (fun j => q j - a i * Q i (q j)) (by simpa [e, mul_sub, Finset.mul_sum, (c _ _).left_comm, neg_add_eq_sub] using z)
    refine ⟨fun j l => if j = i then 0 else if l = i then Q i (q j) else h j l, (Finset.forall_mem_insert ..).2 ⟨?_, fun j m => ?_⟩⟩ <;> rw [Finset.sum_insert n]
    · simpa [e] using Finset.sum_congr rfl fun j m => by simp [ne m]
    · rw [eq_add_of_sub_eq' (k j m)]; exact congrArg₂ _ (by simp [ne m]) (Finset.sum_congr rfl fun l p => by simp [ne m, ne p])

theorem rank_orderedProd₂ {k : Type} [OpField k] {e : σ → k} (h : Pairwise fun i j => e i ⫫ e j) : ‖orderedProd₂ e‖ = ∏ i, ‖e i‖ := by
  rw [orderedProd₂, ← Finset.prod_map_toList]
  have := (Finset.univ (α := σ)).nodup_toList
  generalize (Finset.univ (α := σ)).toList = l at *
  induction this with
  | nil => simp
  | cons n _ i => simp [(list_prod_apart (List.forall_mem_map.2 fun j m => h (n j m).symm)).symm.rank_mul, i]

theorem mvDivision_of_commute {R : Type} [Ring R] [DecidableEq σ] {κ : σ → Type} [∀ i, Fintype (κ i)] {a : σ → R⟦X⟧} {e : ∀ i, κ i → R}
    {ι : ∀ i, κ i → R⟦X⟧} (h : ∀ i, Division (a i) (e i) (ι i)) (P : σ → Set (MvPowerSeries σ R)) (s : Pairwise fun j i => P j ⊆ Subring.centralizer (P i))
    (pa : ∀ i, inVar i (a i) ∈ P i) (pe : ∀ i k, C (e i k) ∈ P i) (pι : ∀ i k, inVar i (ι i k) ∈ P i) :
    MvDivision C (fun i => inVar i (a i)) (fun n : ∀ i, κ i => orderedProd₂ fun i => e i (n i)) fun n => orderedProd₂ fun i => inVar i (ι i (n i)) := by
  classical
  have D (i) := (nonempty_isSeriesDivision (h i) i).some
  have sa {i j} (n : j ≠ i) : inVar j (a j) ∈ Subring.centralizer (P i) := s n (pa j)
  have sι {i j} (n : j ≠ i) (k) : inVar j (ι j k) ∈ Subring.centralizer (P i) := s n (pι j k)
  have se {i j} (n : j ≠ i) (k) : C (e j k) ∈ Subring.centralizer (P i) := s n (pe j k)
  have ca {i c} (p : c ∈ Subring.centralizer (P i)) : Commute (inVar i (a i)) c := p _ (pa i)
  have ce {i c} (p : c ∈ Subring.centralizer (P i)) (k) : Commute (C (e i k)) c := p _ (pe i k)
  have other {i j} (n : j ≠ i) := (D i).comm (inVar_mem_without n.symm) (ca (sa n)) (ce (sa n)) fun k => sa n _ (pι i k)
  have unit (n : ∀ i, κ i) (f : σ → MvPowerSeries σ R) (p : ∀ i j, j ≠ i → f j ∈ Subring.centralizer (P i)) (u : ∀ i, f i * C (e i (n i)) = f i) :
      orderedProd₂ f * C (orderedProd₂ fun i => e i (n i)) = orderedProd₂ f := by
    rw [map_lprod]; unfold orderedProd₂
    have := (Finset.univ (α := σ)).nodup_toList
    generalize (Finset.univ (α := σ)).toList = l at *
    induction this with
    | nil => simp
    | cons d _ i => simp [(ce (list_prod_mem (List.forall_mem_map.2 fun j m => p _ j (d j m).symm)) _).symm.mul_mul_mul_comm, i, u]
  have div (i f) := (D i).unique (q := f) (f := inVar i (a i) * f) (r := 0) (by simp) (by simp)
  refine ⟨⟨fun n => C_injective (σ := σ) ?_, fun n => unit n _ (fun _ _ d => sι d _) fun i => by simpa using congrArg (inVar i) ((h i).mul (n i)), fun f => ?_,
    fun r m n => ?_⟩, fun i j => by by_cases n : j = i; exacts [n ▸ .refl _, ca (sa n)], fun q z => ?_⟩
  · simpa [map_lprod] using unit n (fun i => C (e i (n i))) (fun _ _ d => se d _) fun i => by rw [← map_mul, (h i).idem]
  · let G : AddSubgroup (MvPowerSeries σ R) := (⨆ i, img (inVar i (a i))).toAddSubgroup ⊔ (AddMonoidHom.mk'
      (fun r : (∀ i, κ i) → R => ∑ n, (orderedProd₂ fun i => inVar i (ι i (n i))) * C (r n)) (by simp [mul_add, Finset.sum_add_distrib])).range
    suffices f ∈ G by obtain ⟨x, m, _, ⟨r, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 this; exact ⟨r, by simpa using m⟩
    have mem (i f) : inVar i (a i) * f ∈ G := AddSubgroup.mem_sup_left (Submodule.mem_iSup_of_mem (p := fun i => img (inVar i (a i))) i (mul_mem_img _ _))
    by_cases! k : ∃ i, IsEmpty (κ i)
    · obtain ⟨i, _⟩ := k; rw [← (D i).eq f]; simp [mem]
    suffices ∀ l : List σ, l.Nodup → ∀ p, (∀ i ∈ l, Commute (inVar i (a i)) p) → (∀ (n : ∀ i, κ i) c, p * (l.map fun i => inVar i (ι i (n i))).prod * C c ∈ G) →
        ∀ f, (∀ i ∉ l, f ∈ without i) → p * f ∈ G by
      simpa using this _ Finset.univ.nodup_toList 1 (by simp) (fun n c => AddSubgroup.mem_sup_right ⟨Pi.single n c, by simp [Pi.single_apply, apply_ite C, orderedProd₂]⟩) f (by simp)
    intro l d
    induction d with
    | nil =>
      intro p _ g f w
      rw [show f = C (coeff 0 f) from ext fun m => by
        by_cases z : m = 0; exacts [by simp [z], let ⟨i, n⟩ := DFunLike.ne_iff.1 z; by simp [coeff_C, z, w i (by simp) m n]]]
      simpa using g (fun i => (k i).some) _
    | @cons i l d _ ind =>
      intro p c g f w
      rw [← (D i).eq f, mul_add, ← (c i (by simp)).left_comm, Finset.mul_sum]
      refine add_mem (mem _ _) (sum_mem fun j _ => mul_assoc p .. ▸ ind _ (fun t m => (c t (by simp [m])).mul_right (ca (sι (d t m) j))) (fun n c => ?_) _ fun t m => ?_)
      · convert g (update n i j) c using 2
        simp only [List.map_cons, List.prod_cons, update_self, mul_assoc]
        congr 3; exact List.map_congr_left fun t m => by rw [update_of_ne (d t m).symm]
      · by_cases n : t = i
        exacts [n ▸ (D i).mem j f, (D i).mem_other j n (w t (by simp [n, m]))]
  · suffices ∀ l : List σ, l.Nodup → ∃ P : MvPowerSeries σ R →+ MvPowerSeries σ R, (∀ i ∈ l, ∀ f, P (inVar i (a i) * f) = 0) ∧ ∀ (m : ∀ i, κ i) c,
        P ((l.map fun i => inVar i (ι i (m i))).prod * C c) = if ∀ i ∈ l, n i = m i then C ((l.map fun i => e i (n i)).prod * c) else 0 by
      obtain ⟨P, z, k⟩ := this _ Finset.univ.nodup_toList
      obtain ⟨x, m⟩ := mem_iSup_img.1 m
      exact C_injective (σ := σ) (by simpa [orderedProd₂, k, z, ← funext_iff] using congrArg P m)
    intro l d
    induction d with
    | nil => exact ⟨.id _, by simp⟩
    | @cons i l d _ ind =>
      obtain ⟨P, z, k⟩ := ind
      refine ⟨P.comp ((D i).R (n i)), List.forall_mem_cons.2 ⟨fun f => by simp [(div i f).2], fun j m f => ?_⟩, fun m c => ?_⟩
      · simp [(other (d j m).symm f).2, z j m]
      have u := ((D i).unique (q := 0) (f := inVar i (ι i (m i)) * ((l.map fun i => inVar i (ι i (m i))).prod * C c))
        (r := fun j => if j = m i then (l.map fun i => inVar i (ι i (m i))).prod * C c else 0)
        (fun j => ite_mem.2 ⟨fun _ => mul_mem (list_prod_mem (List.forall_mem_map.2 fun j m => inVar_mem_without (d j m))) (by simp), by simp⟩) (by simp)).2 (n i)
      rw [AddMonoidHom.comp_apply, List.map_cons, List.prod_cons, mul_assoc, u]
      by_cases w : n i = m i
      · rw [ite_eq_left w, (ce (list_prod_mem (List.forall_mem_map.2 fun j m => sι (d j m).symm _)) _).left_comm, ← map_mul, k]
        have := ce (c := C (l.map fun i => e i (n i)).prod) (by rw [map_list_prod, List.map_map]; exact list_prod_mem (List.forall_mem_map.2 fun j m => se (d j m).symm _)) (m i)
        simp [w, ← mul_assoc, this.eq]
      · simp [w]
  · simpa using koszul_of_regular (fun i j => by by_cases n : j = i; exacts [n ▸ .refl _, ca (sa n)]) (fun i => (D i).Q) (fun i f => (div i f).1)
      (fun i j f n => (other n f).1) _ q z

theorem mvDivision_of_apart {R : Type} [NRing R] [DecidableEq σ] {κ : σ → Type} [∀ i, Fintype (κ i)] {a : σ → R⟦X⟧} {e : ∀ i, κ i → R} {ι : ∀ i, κ i → R⟦X⟧}
    (φ : R →+* B) (h : ∀ i, Division (PowerSeries.map φ (a i)) (fun k => φ (e i k)) fun k => PowerSeries.map φ (ι i k))
    (s : Pairwise fun i j => (a i, e i, ι i) ⫫ (a j, e j, ι j)) :
    MvDivision C (fun i => map φ (inVar i (a i))) (fun n : ∀ i, κ i => φ (orderedProd₂ fun i => e i (n i))) fun n => map φ (orderedProd₂ fun i => inVar i (ι i (n i))) := by
  simp only [map_lprod, map_inVar]
  refine mvDivision_of_commute h (fun i => map φ '' {x | ∀ g : 𝔖, g • (a i, e i, ι i) = (a i, e i, ι i) → g • x = x}) ?_
    (fun i => ⟨inVar i (a i), by simp +contextual⟩) (fun i k => ⟨C (e i k), by simp +contextual [funext_iff]⟩) fun i k => ⟨inVar i (ι i k), by simp +contextual [funext_iff]⟩
  rintro i j n _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
  exact (((s n).of p).symm.of q).comm.map _

theorem mvDivision_inVar {R : Type} [NRing R] [DecidableEq σ] {κ : σ → Type} [∀ i, Fintype (κ i)] {a : σ → R⟦X⟧} {e : ∀ i, κ i → R}
    {ι : ∀ i, κ i → R⟦X⟧} (h : ∀ i, Division (a i) (e i) (ι i)) (s : Pairwise fun i j => (a i, e i, ι i) ⫫ (a j, e j, ι j)) :
    MvDivision C (fun i => inVar i (a i)) (fun n : ∀ i, κ i => orderedProd₂ fun i => e i (n i)) fun n => orderedProd₂ fun i => inVar i (ι i (n i)) :=
  mvDivision_of_apart (.id R) h s

theorem isWeierstrass_inVar {R : Type} [NRing R] [DecidableEq σ] {κ : σ → Type} [∀ i, Fintype (κ i)] {a : σ → R⟦X⟧} {e : ∀ i, κ i → R}
    {ι : ∀ i, κ i → R⟦X⟧} (h : ∀ i, Division (a i) (e i) (ι i)) (d : ∀ i, ∃ m, a i ∣ .X ^ m) (s : Pairwise fun i j => (a i, e i, ι i) ⫫ (a j, e j, ι j)) :
    IsWeierstrass (fun i => inVar i (a i)) (fun n : ∀ i, κ i => orderedProd₂ fun i => e i (n i)) fun n => orderedProd₂ fun i => inVar i (ι i (n i)) :=
  fun _ _ φ => mvDivision_of_apart φ (fun i => (h i).map_of_dvd φ (d i).choose_spec) s

end QuaternionForms
