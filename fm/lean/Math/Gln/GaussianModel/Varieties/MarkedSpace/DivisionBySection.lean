import Gln.GaussianModel.Varieties.MarkedSpace.RationalSections
import Gln.GaussianModel.Varieties.Jets.Main

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties
open MvPolynomial TensorProduct Filter Marked GaussianFoundations.Laurent

theorem Marked.exists_quotient {k σ : Type} [CommRing k] {X : RamanujanBound.Variety k} (x : X.System σ) (j : σ) {g w y f} (hy : y ∈ X.deg w) (hf : f ∈ X.deg (g + w))
    (reg : ∀ s, s * (x.val j * y) = 0 → s = 0) (dvd : ∀ j, y ∣ x.val j * f) (a : X.O.Good g) (b : X.O.Good (x.deg + w + g)) : ∃ s ∈ X.deg g, s * y = f := by
  choose s e using dvd
  obtain ⟨c, glue⟩ := X.exists_glue (M := X.O) x.val x.irr_le (X.toH _ <| s ·) fun i l => by
    rw [← map_smul, ← map_smul]
    exact congrArg _ (sub_eq_zero.1 (reg (x.val i * s l - x.val l * s i) (by linear_combination x.val j * (x.val l * e i - x.val i * e l))))
  obtain ⟨(t : X.A), m, et⟩ := a.bijOn.surjOn ((X.O.H 0).proj_mem g c)
  have dy := X.mul_mem (x.mem j) hy rfl
  have df : _ ∈ X.deg (x.deg + w + g) := X.mul_mem (x.mem j) hf (by abel)
  have : x.val j * y * t = x.val j * f := b.bijOn.injOn (X.mul_mem dy m rfl) df <| (map_smul (X.toH X.O) (x.val j * y) t).trans <| by
    rw [et, ← (X.O.H 0).proj_add_smul dy, mul_comm, mul_smul, glue, ← map_smul]
    exact (congrArg (fun x => (X.O.H 0).proj _ (X.toH X.O x)) (e j).symm).trans ((X.O.H 0).proj_of_mem (X.O.toH.map_mem df))
  exact ⟨t, m, sub_eq_zero.1 (reg _ (by linear_combination y * this))⟩

namespace Blocks
variable {S : Blocks} {R : Type} [OpField R] [Algebra Qbar R] {u : S.ι → ℕ} {g h : S.ι → ℤ} {ν : Fin (S.width + 1) → ℕ}

theorem mul_mem_sections {f f' k} (a : f ∈ S.sections g) (b : f' ∈ S.sections h) (e : ∀ i, g i + h i = k i) : f * f' ∈ S.sections k := (S.var Qbar).mul_mem a b (_root_.funext e)

variable (S u ν) in
def toric : S.Ring := ∏ j, S.reduce (S.axes Qbar u j) ^ ν j

variable (S ν) in
def exponents (v : S.Var) : ℕ := ∑ j, if S.axis j v.1 = v.2 then ν j else 0

theorem monomial_exponents : S.monomial u (S.exponents ν) = S.toric u ν := by
  simp only [monomial, exponents, toric, Finset.sum_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]; simp [Fintype.prod_sigma, axes, pow_mul', Finset.prod_pow]

theorem toric_add (ν') : S.toric u (ν + ν') = S.toric u ν * S.toric u ν' := by simp [toric, pow_add, Finset.prod_mul_distrib]

theorem toric_mem : S.toric u ν ∈ S.sections fun i => (∑ j, ν j : ℕ) * u i := ⟨∏ j, S.axes Qbar u j ^ ν j, by
  have := IsWeightedHomogeneous.prod .univ _ _ fun j _ => IsWeightedHomogeneous.pow (S.axes_mem Qbar u j) (ν j)
  rwa [← Finset.sum_smul] at this, by simp [toric]⟩

variable (S) in
def Divides (a : ℕ) : Prop := ∀ u : S.ι → ℕ, (∀ i, 0 < u i) → ∀ g : S.ι → ℤ, (∀ i, a * u i ≤ g i) → (S.var Qbar).O.Good g

variable (S) in
theorem eventually_divides : ∀ᶠ a in atTop, S.Divides a := (Jets.eventually_goodFrom (S.var Qbar) (S.var Qbar).O).mono fun a h u pos g l => by
  convert h u pos fun i => (g i - a * u i).toNat
  exact _root_.funext fun i => show g i = a * u i + (g i - a * u i).toNat by have := l i; omega

theorem Divides.dvd {a} (d : S.Divides a) (pos : ∀ i, 0 < u i) (l : ∀ i, a * u i ≤ g i) {f} :
    (f ∈ S.sections (fun i => g i + (∑ j, ν j : ℕ) * u i) ∧ ∀ i, f ∈ ((Mark.divisor (S.exponents ν) i).ideal u).map S.reduce) ↔ ∃ s ∈ S.sections g, s * S.toric u ν = f := by
  have deg := toric_mem (u := u) (ν := ν)
  rw [← monomial_exponents] at deg ⊢
  generalize S.exponents ν = E at deg
  generalize ∑ j, ν j = w at deg
  let y (i) : MvPolynomial (S.factor i).Var Qbar := (∏ j, X j ^ E ⟨i, j⟩) ^ u i
  let Y (i) := S.reduce (rename (⟨i, ·⟩) (y i))
  have all : S.monomial u E = ∏ i, Y i := by simp [Y, y, monomial, Fintype.prod_sigma, pow_mul, Finset.prod_pow]
  have product (i) : Factor.Mark.product [({∏ j, X j ^ E ⟨i, j⟩}, 1)] (u i) = .span {y i} := by
    rw [Factor.Mark.product, List.map_cons, Set.sep_eq_self_iff_mem_true.2 (by rintro _ rfl; exact ⟨_, IsHomogeneous.prod _ _ _ fun j _ => isHomogeneous_X_pow j _⟩)]
    simp [Ideal.span_singleton_pow, y]
  refine ⟨fun ⟨m, h⟩ => ?_, fun ⟨s, m, e⟩ => e ▸ ⟨mul_mem_sections m deg fun _ => rfl, fun i => Ideal.mul_mem_left _ _ (all ▸ Ideal.prod_mem _ (Finset.mem_univ i)
    (Ideal.mem_map_of_mem _ (Ideal.mem_iSup_of_mem i (Ideal.mem_map_of_mem _ fun _ => ⟨0, Ideal.mem_sup_left (by simp [Mark.divisor, product])⟩))))⟩⟩
  let ξ (j) := S.reduce (S.axes Qbar u j)
  have one (j i) {f} (h : f ∈ ((Mark.divisor E i).ideal u).map S.reduce) : ∃ n, Y i ∣ ξ j ^ n * f := by
    let K := ((Ideal.span {Y i}).map (algebraMap _ (Localization.Away (ξ j)))).comap (algebraMap S.Ring _)
    have mem (f) : f ∈ K ↔ ∃ n, Y i ∣ ξ j ^ n * f := by
      simp [K, IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers (ξ j)), Submonoid.mem_powers_iff, Ideal.mem_span_singleton]
    refine (mem f).1 (Ideal.map_le_iff_le_comap.2 (iSup_le fun k => Ideal.map_le_iff_le_comap.2 fun f h => (mem _).2 ?_) h)
    have zero {q} (h : q ∈ (S.factor k).ideal) : S.reduce (rename (⟨k, ·⟩) q) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (ideal_eq_iSup.ge (Ideal.mem_iSup_of_mem k (Ideal.mem_map_of_mem _ h)))
    obtain rfl | n := eq_or_ne k i
    · obtain ⟨n, h⟩ := h (S.axis j k)
      rw [Mark.divisor, Function.update_self, product] at h
      obtain ⟨c, q, m, e⟩ := Ideal.mem_span_singleton_sup.1 h
      refine ⟨n, dvd_trans (b := S.reduce (rename (⟨k, ·⟩) (X (S.axis j k) ^ n * f))) (by simp only [← e, map_add, map_mul, zero m]; simp [Y]) ?_⟩
      simp only [map_mul, map_pow, rename_X]
      exact mul_dvd_mul_right (pow_dvd_pow_of_dvd (map_dvd _ ((dvd_pow_self _ (pos k).ne').trans
        (Finset.dvd_prod_of_mem (fun k => (X ⟨k, S.axis j k⟩ : S.Poly Qbar) ^ u k) (Finset.mem_univ k)))) _) _
    · rw [Mark.divisor, Function.update_of_ne n, Mark.zero, Factor.Mark.ideal_empty (pos k)] at h
      exact ⟨0, by rw [zero h]; simp⟩
  have many (j) (T : Finset S.ι) : ∃ n, ∏ i ∈ T, Y i ∣ ξ j ^ n * f := by
    induction T using Finset.induction with
    | empty => simp
    | insert i T new ih =>
      obtain ⟨n, s, e⟩ := ih
      obtain ⟨k, t, e'⟩ := one j i (f := s) <| Mark.mem_of_mul (m' := .divisor E i) (fun k (_ : Unit) => if k ∈ T then y k else 1) (fun k g h => by
        specialize h (); split_ifs at h with m
        · rw [Mark.divisor, Function.update_of_ne (by grind), Mark.zero, Factor.Mark.ideal_empty (pos k)] at h ⊢; exact Factor.monomial_mul_mem h
        · simpa using h) fun _ => by
        convert Ideal.mul_mem_left _ (ξ j ^ n) (h i) using 1
        simp only [map_prod, apply_ite, map_one, Finset.prod_ite_mem, Finset.univ_inter, e, Y, mul_comm]
      exact ⟨k + n, t, by rw [Finset.prod_insert new]; linear_combination ξ j ^ k * e + (∏ i ∈ T, Y i) * e'⟩
  obtain ⟨n, h⟩ := (eventually_all.2 fun j => let ⟨n, h⟩ := many j .univ
    (eventually_ge_atTop n).mono fun _ l => h.trans (mul_dvd_mul_right (pow_dvd_pow _ l) _)).exists
  rw [← all] at h
  have axis (j) : ((S.embedded Qbar).axes (u · * n)).val j = ξ j ^ n := show S.reduce _ = _ by simp [ξ, axes, pow_mul, Finset.prod_pow]
  refine exists_quotient ((S.embedded Qbar).axes (u · * n)) 0 deg m (fun (s : S.Ring) z => eq_zero_of_monomial (u := u) (E := S.exponents (Pi.single 0 n) + E) ?_)
    (fun j => axis j ▸ h j) (d u pos g l) (d u pos _ fun i => (l i).trans (le_add_of_nonneg_left (show (0 : ℤ) ≤ (u i * n : ℕ) + w * u i by positivity)))
  rwa [monomial_add, monomial_exponents, show S.toric u (Pi.single 0 n) = ξ 0 ^ n by simp [toric, Pi.single_apply, ξ], ← axis]

variable {v : R ⊗[Qbar] S.Ring}

theorem mul_toric_mem {m : S.Mark} : v * 1 ⊗ₜ S.toric u ν ∈ (S.marked R u).mark (m.shift (S.exponents ν)) ↔ v ∈ (S.marked R u).mark m := by
  simp only [marked_mark, mem_baseChange, slice_mul, Submodule.restrictScalars_mem, ← monomial_exponents, Mark.mul_mem_shift]

theorem eq_zero_of_toric (h : v * 1 ⊗ₜ S.toric u ν = 0) : v = 0 := by
  simpa using (mem_baseChange (A := ⊥) (v := v)).2 fun l => eq_zero_of_monomial (u := u) (E := S.exponents ν) (by rw [monomial_exponents, ← slice_mul, h, map_zero])

theorem mul_mem_values {f k} (c : R) (a : v ∈ (S.sections g).baseChange R) (b : f ∈ S.sections h) (e : ∀ i, g i + h i = k i) : v * c ⊗ₜ f ∈ (S.sections k).baseChange R := by
  rw [show c ⊗ₜ[Qbar] f = 1 ⊗ₜ f * c ⊗ₜ 1 by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one], ← mul_assoc]
  exact mul_mem_baseChange c (mem_baseChange.2 fun l => (slice_mul l v f).symm ▸ mul_mem_sections (mem_baseChange.1 a l) b e)

theorem Divides.iff {a} (d : S.Divides a) (pos : ∀ i, 0 < u i) (l : ∀ i, a * u i ≤ g i) (e : ∀ i, g i + (∑ j, ν j : ℕ) * u i = h i) :
    (v ∈ (S.sections h).baseChange R ∧ ∀ i, v ∈ (S.marked R u).mark (.divisor (S.exponents ν) i)) ↔ ∃ s ∈ (S.sections g).baseChange R, s * 1 ⊗ₜ S.toric u ν = v := by
  obtain rfl := _root_.funext e
  refine .trans ?_ (SetLike.ext_iff.1 (baseChange_map_mul (R := R) (S.sections g) (S.toric u ν)) v)
  simp only [marked_mark, mem_baseChange]
  rw [forall_comm, ← forall_and]; exact forall_congr' fun _ => d.dvd pos l

end Blocks

open Classical in
def Problem.shift {S : Blocks} {F α : Type} [Zero F] [One F] (a : ℕ) (W : Problem S F α) : Problem S F α :=
  Prod.map (Blocks.Mark.shift (S.exponents (Pi.single 0 a))) id '' W ∪ .range fun p : S.ι × α => (.divisor (S.exponents (Pi.single 0 a)) p.1, Pi.single p.2 1)

theorem Blocks.Divides.sol_shift {S : Blocks} {R α : Type} [OpField R] [Algebra Qbar R] [Fintype α] {b} (d : S.Divides b) (W : Problem S R α) (a : ℕ)
    {u : S.ι → ℕ} (pos : ∀ k, 0 < u k) {g : S.ι → ℤ} (l : ∀ k, b * u k ≤ g k) :
    (W.shift a).sol u (fun k => g k + a * u k) = (W.sol u g).map ((LinearMap.mulRight R (1 ⊗ₜ[Qbar] S.toric u (Pi.single 0 a))).compLeft α) := by
  have key (v : R ⊗[Qbar] S.Ring) := d.iff (v := v) (ν := Pi.single 0 a) (h := fun k => g k + a * u k) pos l (by simp)
  have mem (r) : r ∈ (W.shift a).sol u (fun k => g k + a * u k) ↔ (∀ k, ∃ s ∈ (S.sections g).baseChange R, s * 1 ⊗ₜ S.toric u (Pi.single 0 a) = r k) ∧
      ∀ c ∈ W, ∑ k, r k * c.2 k ⊗ₜ 1 ∈ (S.marked R u).mark (c.1.shift (S.exponents (Pi.single 0 a))) := by
    simp only [Problem.mem_sol, Problem.shift, Set.mem_union, or_imp, ← key, forall_and, Set.forall_mem_image, Set.forall_mem_range, and_assoc]
    refine and_congr_right' (and_comm.trans (and_congr_left' ?_))
    classical simpa [Pi.single_apply, ite_tmul, ← Algebra.TensorProduct.one_def] using forall_comm
  have comm (s : α → R ⊗[Qbar] S.Ring) (f : α → R) (y : S.Ring) : ∑ k, s k * 1 ⊗ₜ y * f k ⊗ₜ 1 = (∑ k, s k * f k ⊗ₜ 1) * 1 ⊗ₜ y := by simp [Finset.sum_mul, mul_assoc]
  refine le_antisymm (fun r m => ?_) (Submodule.map_le_iff_le_comap.2 fun s m => (mem _).2 ⟨fun k => ⟨_, (Problem.mem_sol.1 m).1 k, rfl⟩, fun c w => ?_⟩)
  · obtain ⟨h, k⟩ := (mem r).1 m
    choose s m e using h
    simp only [← e, comm, mul_toric_mem] at k
    exact ⟨s, Problem.mem_sol.2 ⟨m, k⟩, _root_.funext e⟩
  · exact (comm s ..).symm ▸ mul_toric_mem.2 ((Problem.mem_sol.1 m).2 c w)

end GaussianVarieties
