import Gln.GaussianModel.Varieties.Heart.Toric.Free

noncomputable section
namespace GaussianVarieties.Heart.Graded
open CategoryTheory RamanujanBound GaussianCohomology Jets Submodule
variable {R ι κ : Type} [Ring R] {r c i : ℕ} {a b : ℤ} {M N : Graded R r}

variable (M) in
def multiples (c i : ℕ) (a : ℤ) : Submodule R M.V := ⨆ j : {j : Fin (r + 1) // j < i}, (M.P.deg (a - c)).map (M.P.axis j ^ c)

theorem pow_mem (j) {v} (h : v ∈ M.P.deg (a - c)) : (M.P.axis j ^ c) v ∈ M.P.deg a := by
  simpa using M.poly_mem (p := .X j ^ c) (b := a) (by simpa using SetLike.pow_mem_graded c ((Axes.space r).mem j)) h

theorem lin_pow (f : M ⟶ N) (j v) : lin f ((M.P.axis j ^ c) v) = (N.P.axis j ^ c) (lin f v) := (isHom f).pow ..

theorem mem_multiples {j : Fin (r + 1)} (l : j < i) {v} (h : v ∈ M.P.deg (a - c)) : (M.P.axis j ^ c) v ∈ M.multiples c i a := mem_iSup_of_mem ⟨j, l⟩ (mem_map_of_mem h)

theorem multiples_le {B} : M.multiples c i a ≤ B ↔ ∀ j : Fin (r + 1), j < i → ∀ v ∈ M.P.deg (a - c), (M.P.axis j ^ c) v ∈ B := by
  simp only [multiples, iSup_le_iff, map_le_iff_le_comap, Subtype.forall]; rfl

theorem multiples_le_deg : M.multiples c i a ≤ M.P.deg a := multiples_le.2 fun j _ _ => pow_mem j

theorem multiples_succ (j : Fin (r + 1)) : M.multiples c (j + 1) a = M.multiples c j a ⊔ (M.P.deg (a - c)).map (M.P.axis j ^ c) :=
  le_antisymm (multiples_le.2 fun _ l _ m => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (mem_sup_left <| mem_multiples · m) fun e => Fin.ext e ▸ mem_sup_right (mem_map_of_mem m))
    (sup_le (multiples_le.2 fun _ _ _ => mem_multiples (by omega)) (map_le_iff_le_comap.2 fun _ => mem_multiples (by omega)))

theorem multiples_pow (j) : M.multiples c i (a - c) ≤ (M.multiples c i a).comap (M.P.axis j ^ c) := multiples_le.2 fun k l v m => by
  rw [mem_comap, ← Module.End.mul_apply, (M.P.comm j k).pow_pow]; exact mem_multiples l (pow_mem j m)

theorem multiples_map (f : M ⟶ N) : M.multiples c i a ≤ (N.multiples c i a).comap (lin f) := multiples_le.2 fun _ l _ m => by
  rw [mem_comap, lin_pow]; exact mem_multiples l (lin_mem f m)

theorem multiples_onto (f : M ⟶ N) (h : N.P.deg (a - c) ≤ (M.P.deg (a - c)).map (lin f)) : N.multiples c i a ≤ (M.multiples c i a).map (lin f) :=
  multiples_le.2 fun j l _ m => have ⟨v, m, e⟩ := h m; ⟨_, mem_multiples l m, e ▸ lin_pow f j v⟩

variable (M) in
def Depth (c i : ℕ) (a : ℤ) : Prop := ∀ j : Fin (r + 1), j < i → M.P.deg (a - c) ⊓ (M.multiples c j a).comap (M.P.axis j ^ c) ≤ M.multiples c j (a - c)

theorem Depth.mono (h : M.Depth c i a) {k} (l : k ≤ i) : M.Depth c k a := fun j m => h j (m.trans_le l)

theorem Depth.pure (h : N.Depth c i a) (l : i ≤ r + 1) (f : M ⟶ N) (onto : ∀ b ≤ a, N.P.deg b ≤ (M.P.deg b).map (lin f)) :
    M.multiples c i a ⊓ (lin f).ker ≤ (ker f).multiples c i a := by
  induction i with
  | zero => exact inf_le_left.trans (multiples_le.2 nofun)
  | succ i ih =>
    rintro _ ⟨m, z : _ = _⟩
    obtain ⟨u, p, _, ⟨w, q, rfl⟩, rfl⟩ := mem_sup.1 ((multiples_succ ⟨i, l⟩).le m)
    obtain ⟨v, k, e⟩ := multiples_onto f (onto _ (by omega)) (h ⟨i, l⟩ (by simp) ⟨lin_mem f q, by
      rw [map_add, lin_pow] at z; exact mem_comap.2 (eq_neg_of_add_eq_zero_right z ▸ neg_mem (multiples_map f p))⟩)
    refine (multiples_succ (M := ker f) ⟨i, l⟩).ge (mem_sup.2 ⟨_, ih (h.mono (by simp)) (by omega) ⟨add_mem p (multiples_pow ⟨i, l⟩ k), by simpa [lin_pow, e] using z⟩,
      _, ⟨w - v, ⟨sub_mem q (multiples_le_deg k), by simp [e]⟩, rfl⟩, by simp⟩)

theorem Depth.ker (h : N.Depth c i (a - c)) (k : M.Depth c (i + 1) a) (f : M ⟶ N) (onto : ∀ b ≤ a, N.P.deg b ≤ (M.P.deg b).map (lin f)) :
    (ker f).Depth c (i + 1) a := fun j l _ m =>
  (h.mono (Nat.le_of_lt_succ l)).pure j.2.le f (fun b _ => onto b (by omega)) ⟨k j l ⟨m.1.1, multiples_map (fromKer f) m.2⟩, m.1.2⟩

variable [Algebra Qbar R] [Fintype ι] [Fintype κ]

theorem multiples_line : (line R r).multiples c i a = (freeRankOneAxial R r).deg a ⊓ box R r c i := by
  refine le_antisymm (multiples_le.2 fun j l v m => ⟨pow_mem j m, (box_eq c i).ge (mem_iSup_of_mem j (mem_iSup_of_mem l ⟨v, rfl⟩))⟩) fun f ⟨p, q⟩ =>
    span_le.2 ?_ ((mono R).mem_span_repr_support f)
  rintro _ ⟨m, k, rfl⟩
  obtain ⟨j, l, e⟩ := (mono R).mem_span_image.1 q k
  obtain ⟨n, e, d⟩ := exists_pow_mono (R := R) e
  exact e ▸ mem_multiples l (mono_mem (by have := mem_line.1 p m (by simpa using k); omega))

omit [Algebra Qbar R] in
theorem multiples_pi : (pi fun _ : ι => M.twist b).multiples c i a = rows ι (M.multiples c i (a + b)) := by
  classical
  rw [show M.multiples c i (a + b) = (M.twist b).multiples c i a by simp only [multiples, add_sub_right_comm]]
  refine le_antisymm (fun v m k _ => multiples_map (M := pi fun _ => M.twist b) (N := M.twist b) (homMk (.proj k) (· k trivial) fun _ _ => rfl) m) fun v m => ?_
  rw [← Finset.univ_sum_single v]
  exact sum_mem fun k _ => multiples_map (M := M.twist b) (N := pi fun _ => M.twist b) (homMk (.single R (fun _ => M.V) k)
    (fun h j _ => by obtain rfl | n := eq_or_ne j k <;> simp [*]) fun _ _ => funext fun j => by obtain rfl | n := eq_or_ne j k <;> simp [*]) (m k trivial)

theorem multiples_free : (free R r ι b).multiples c i a = (free R r ι b).P.deg a ⊓ rows ι (box R r c i) := by
  rw [multiples_pi, multiples_line]; ext; simp [forall_and]

theorem depth_free : (free R r ι b).Depth c i a := fun j _ v m => multiples_free.ge ⟨m.1, fun k t => box_regular <|
  lin_pow (M := free R r ι b) (N := (line R r).twist b) (homMk (.proj k) (· k trivial) fun _ _ => rfl) j v ▸ (multiples_free.le m.2).2 k t⟩

open Matrix in
theorem exists_column [RegularRing R] {d : Matrix ι κ (Toric R r)} (hd : (toric R r).Maps 0 1 d) {k : ℕ} (l : k ≤ c) {w : ι → Toric R r}
    (hw : ∀ i, w i ∈ (freeRankOneAxial R r).deg k)
    (h : ∀ v ∈ rows ι ((freeRankOneAxial R r).deg ((r + 1) * c - k)), v ᵥ* d ∈ rows κ (box R r (c + 1) (r + 1)) → v ⬝ᵥ w ∈ box R r (c + 1) (r + 1)) :
    ∃ u : κ → Toric R r, (∀ j, u j ∈ (freeRankOneAxial R r).deg (k - 1)) ∧ d *ᵥ u = w := by
  classical
  let t : Fin (r + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => c
  have dt : t.degree = (r + 1) * c := by simp [t, Finsupp.degree_eq_sum]
  have le {m : Fin (r + 1) →₀ ℕ} (e : m.degree ≤ c) : m ≤ t := fun j => (m.le_degree j).trans e
  let A := rows ι ((freeRankOneAxial R r).deg ((r + 1) * c - k))
  let T := {m ∈ Finset.Iic t | (m.degree : ℤ) = (r + 1) * c - k + 1}
  let f : A →ₗ[R] κ × T → R := .pi fun p => (mono R).coord p.2 ∘ₗ .proj p.1 ∘ₗ d.vecMulLinear.restrictScalars R ∘ₗ A.subtype
  let φ : A →ₗ[R] R := (mono R).coord t ∘ₗ (Fintype.linearCombination (Toric R r) w).restrictScalars R ∘ₗ A.subtype
  obtain ⟨g, e⟩ := exists_quasi (M := A) (N := κ × T → R) f
  have zero (v : A) (z : f v = 0) : φ v = 0 := by
    by_contra n
    obtain ⟨j, -, l⟩ := (mono R).mem_span_image.1 (h v v.2 fun j _ => (mono R).mem_span_image.2 fun m n => by
      obtain ⟨i, l⟩ := not_forall.1 fun l : m ≤ t => Finsupp.mem_support_iff.1 n (congrFun z (j, ⟨m, Finset.mem_filter.2 ⟨by simpa,
        mem_line.1 (sum_mem fun i _ => (toric R r).mul_mem (v.2 i trivial) (hd i j)) m (Finsupp.mem_support_iff.1 n)⟩⟩))
      exact ⟨i, i.2, not_le.1 l⟩) (Finsupp.mem_support_iff.2 n)
    simp [t] at l
  obtain ⟨y, hy⟩ : ∃ y : _ → R, ∀ v, φ v = ∑ p, f v p * y p :=
    ⟨_, fun v => (sub_eq_zero.1 ((map_sub ..).symm.trans (zero (v - g (f v)) ((map_sub f v _).trans (by rw [e, sub_self]))))).trans ((φ ∘ₗ g).pi_apply_eq_sum_univ _)⟩
  have right (f : Toric R r) (y : R) (m n) : (mono R).repr (f * y • mono R n) (n + m) = (mono R).repr f m * y := by
    have e l : mono R l * y • mono R n = y • mono R (n + l) := by simp [mono_eq, add_comm, TensorProduct.smul_tmul']
    exact LinearMap.congr_fun ((mono R).ext (f₁ := (mono R).coord (n + m) ∘ₗ .mulRight R (y • mono R n)) (f₂ := .mulRight R y ∘ₗ (mono R).coord m)
      fun l => by simp [e, Finsupp.single_apply]) f
  let u (j) := ∑ m : T, y (j, m) • mono R (t - m.1)
  have same (i) (m : Fin (r + 1) →₀ ℕ) (e : m.degree = k) : (mono R).repr ((d *ᵥ u) i) m = (mono R).repr (w i) m := by
    obtain ⟨n, s⟩ := exists_add_of_le (le (e.trans_le l))
    have comm (f : Toric R r) : mono R n * f = f * mono R n := f.inductionOn (by simp [mono_eq, mul_comm]) fun _ _ p q => by rw [mul_add, add_mul, p, q]
    have := hy ⟨Pi.single i (mono R n), fun j _ => by rw [Pi.single_apply]; split; exacts [mono_mem (by rw [s, map_add] at dt; zify at dt; omega), zero_mem _]⟩
    rw [← coord_mul (n := n), ← coord_mul (n := n) (w i), ← comm, ← comm, add_comm n, ← s]
    refine .trans ?_ (this.symm.trans (by simp [φ]))
    simp only [mulVec, dotProduct, u, Finset.mul_sum, map_sum, Finsupp.finsetSum_apply, Fintype.sum_prod_type, ← mul_assoc]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    simpa [f, tsub_add_cancel_of_le (Finset.mem_Iic.1 (Finset.mem_filter.1 m.2).1)] using right (mono R n * d i j) (y (j, m)) m (t - m)
  have hu (j) : u j ∈ (freeRankOneAxial R r).deg (k - 1) := sum_mem fun m _ => smul_mem _ _ <| mono_mem <| by
    obtain ⟨p, q⟩ := Finset.mem_filter.1 m.2
    rw [← tsub_add_cancel_of_le (Finset.mem_Iic.1 p), map_add] at dt
    zify at dt; omega
  refine ⟨u, hu, funext fun i => (mono R).ext_elem fun m => by_contra fun n => n (same i m ?_)⟩
  have p : (d *ᵥ u) i ∈ (toric R r).deg k := sum_mem fun j _ => by simpa using (toric R r).mul_mem (hd i j) (hu j)
  exact_mod_cast mem_line.1 (sub_mem p (hw i)) m (by simpa [sub_eq_zero])

end GaussianVarieties.Heart.Graded
