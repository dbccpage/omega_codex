import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.SmithLocalSublattices
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.NestedLattices

noncomputable section
namespace FormsAsCovers.Tests.Sublattices
open Grand FormsAsCovers.Tube NumberField Set
open scoped Matrix

section
variable {R : Type} [CommRing R] {ϖ : R} {k j : ℕ} (L : Sublattices ϖ k j) {x y : L.ι}

def col (x : L.ι) (i : Fin k) : Fin k → R := (L.γ x).1 *ᵥ Pi.single i 1

theorem col_ne [Nontrivial R] (x i) : L.col x i ≠ 0 := (smul_ne_zero_iff_ne (L.γ x)).2 (by simp)

theorem range_le {M : Matrix (Fin k) (Fin k) R} {A} : M.mulVecLin.range ≤ A ↔ ∀ i, M *ᵥ Pi.single i 1 ∈ A := by
  simp [Matrix.range_mulVecLin, Submodule.span_le, range_subset_iff]

theorem smith_single (i) : smith ϖ (L.γ x) (L.c x) *ᵥ Pi.single i 1 = ϖ ^ L.c x i • L.col x i := by
  simp only [smith, col, ← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, ← Matrix.mulVec_smul, ← Pi.single_smul, smul_eq_mul]

theorem sub_le {A} : L.sub x ≤ A ↔ ∀ i, ϖ ^ L.c x i • L.col x i ∈ A := by simp only [L.sub_eq, range_le, smith_single]

theorem exists_gt {v} (n : v ∉ L.sub x) : ∃ y > x, L.sub y = L.sub x ⊔ R ∙ v :=
  let ⟨y, e⟩ := L.upper (le_sup_left (b := R ∙ v)) ⟨x, rfl⟩
  ⟨y, L.sub.lt_iff_lt.1 (by simpa [e]), e⟩

variable [IsDomain R] (p : Prime ϖ)
include p

theorem exists_notMem (n : ∑ i, L.c x i ≠ 0) : ∃ v, v ∉ L.sub x := by
  obtain ⟨i, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  refine ⟨L.col x i, fun m => p.not_dvd_one ((dvd_pow_self ϖ n).trans ?_)⟩
  rw [L.sub_eq, mem_smith, col, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at m
  simpa using m i

theorem eq_of_le (l : x ≤ y) (e : ∑ i, L.c x i = ∑ i, L.c y i) : x = y := by
  obtain ⟨C, h⟩ := exists_factor (L.sub_eq x ▸ L.sub_eq y ▸ L.sub.monotone l)
  have d := (det_smith (γ := L.γ x) (c := L.c x)).dvd.trans ((pow_dvd_pow ϖ e.le).trans (det_smith (γ := L.γ y)).dvd')
  rw [h, Matrix.det_mul] at d
  have u : IsUnit C.det := isUnit_of_dvd_one ((mul_dvd_mul_iff_left (det_smith.ne_zero_iff.2 (pow_ne_zero _ p.ne_zero))).1 (d.mul_right 1))
  refine l.antisymm (L.sub.le_iff_le.1 ?_)
  rw [L.sub_eq, L.sub_eq, ← Matrix.mul_nonsing_inv_cancel_right C (smith ϖ (L.γ y) _) u, ← h, Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range ..

end

variable {n j : ℕ} [HasField n] {ϖ : 𝓞 (Fld n)} (L : Sublattices ϖ (frank n) j) {x y : L.ι} {c : Chain n}
  {e : (Fin (frank n) → 𝓞 (Fld n)) ≃+ (Fin n → ℤ)} {z t β β' : ℝ} {α : L.ι → ℝ}

structure Ages (c : Chain n) (e : (Fin (frank n) → 𝓞 (Fld n)) ≃+ (Fin n → ℤ)) (z : ℝ) (α : L.ι → ℝ) : Prop where
  prime : Prime ϖ
  acts : Acts c e
  stays : Stays c
  step {v : Fin (frank n) → 𝓞 (Fld n)} : v ≠ 0 → age c (e (ϖ • v)) = age c (e v) + z
  least (x : L.ι) : IsLeast (range fun i => age c (e (L.col x i)) + L.c x i * z) (α x)

namespace Ages
variable {L} (h : L.Ages c e z α)
include h

theorem age_pow (x i) (m : ℕ) : age c (e (ϖ ^ m • L.col x i)) = age c (e (L.col x i)) + m * z := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_smul, h.step (smul_ne_zero (pow_ne_zero _ h.prime.ne_zero) (L.col_ne x i)), ih]; push_cast; ring

def older (t : ℝ) : Submodule (𝓞 (Fld n)) (Fin (frank n) → 𝓞 (Fld n)) := (h.acts.exists_older h.stays t).choose

theorem mem_older {v} : v ∈ h.older t ↔ v = 0 ∨ t ≤ age c (e v) := (h.acts.exists_older h.stays t).choose_spec v

theorem le_iff : t ≤ α x ↔ L.sub x ≤ h.older t := by
  simp [L.sub_le, h.mem_older, h.prime.ne_zero, L.col_ne, h.age_pow, le_isGLB_iff (h.least x).isGLB, mem_lowerBounds]

theorem sup (x y) : α (x ⊔ y) = min (α x) (α y) := eq_of_forall_le_iff fun t => by
  obtain ⟨u, k⟩ := L.upper (le_sup_left (b := L.sub y)) ⟨x, rfl⟩
  rw [show x ⊔ y = u from eq_of_forall_ge_iff fun v => by simp only [sup_le_iff, ← L.sub.le_iff_le (a := u), k, L.sub.le_iff_le (a := x), L.sub.le_iff_le (a := y)]]
  simp only [le_min_iff, h.le_iff, k, sup_le_iff]

theorem top (x) : IsLeast (range fun i => age c (e (L.col x i))) (α ⊤) := by
  obtain ⟨u, k⟩ := L.upper le_top ⟨x, rfl⟩
  have (t : ℝ) : t ≤ α ⊤ ↔ ∀ i, t ≤ age c (e (L.col x i)) := by
    rw [h.le_iff, top_unique (k.ge.trans (L.sub.monotone le_top)), ← LinearMap.range_eq_top (f := (L.γ x).1.mulVecLin) |>.2 (MulAction.surjective (L.γ x)), range_le]
    exact forall_congr' fun i => h.mem_older.trans (or_iff_right (L.col_ne x i))
  obtain ⟨i, -⟩ := (h.least x).1
  have _ : Nonempty _ := ⟨i⟩
  obtain ⟨i, l⟩ := Finite.exists_min fun i => age c (e (L.col x i))
  exact ⟨⟨i, ((this _).2 l).antisymm ((this _).1 le_rfl i)⟩, forall_mem_range.2 ((this _).1 le_rfl)⟩

theorem top_le {v} (n : v ≠ 0) : α ⊤ ≤ age c (e v) :=
  let ⟨_, k⟩ := L.upper le_top ⟨⊤, rfl⟩
  (h.mem_older.1 (h.le_iff.1 le_rfl (k.ge.trans (L.sub.monotone le_top) trivial))).resolve_left n

variable (b : IsGreatest (α '' Ioi x) β)
include b

theorem next_mem : β ∈ Icc (α ⊤) (α x) := by
  obtain ⟨y, l, rfl⟩ := b.1
  exact ⟨by simpa using h.sup y ⊤, by simpa [le_of_lt l] using h.sup x y⟩

theorem le_next (l : t ≤ α x) : t ≤ β ↔ ∃ v ∉ L.sub x, t ≤ age c (e v) := by
  refine ⟨fun k => ?_, fun ⟨v, n, k⟩ => ?_⟩
  · obtain ⟨y, lt, rfl⟩ := b.1
    obtain ⟨v, m, n⟩ := SetLike.exists_of_lt (L.sub.strictMono lt)
    exact ⟨v, n, (h.mem_older.1 (h.le_iff.1 k m)).resolve_left fun z => n (z ▸ zero_mem _)⟩
  · obtain ⟨y, lt, s⟩ := L.exists_gt n
    exact (h.le_iff.2 (by simp [s, h.le_iff.1 l, h.mem_older, k])).trans (b.2 ⟨y, lt, rfl⟩)

theorem disjoint (b' : IsGreatest (α '' Ioi y) β') (s : ∑ i, L.c x i = ∑ i, L.c y i) (l : β < α x) (l' : β' < α y) : x = y := by
  by_contra n
  have u := b.2 ⟨x ⊔ y, left_lt_sup.2 fun l => n (L.eq_of_le h.prime l s.symm).symm, h.sup x y⟩
  have v := b'.2 ⟨x ⊔ y, right_lt_sup.2 fun l => n (L.eq_of_le h.prime l s), h.sup x y⟩
  grind

theorem tube {M g u} (r : L.sub x = (Matrix.mulVecLin M).range) (o : g.1 = (toInt e M).map Int.cast) :
    (Stays ((Chain.join g u)⁻¹ • c) ↔ β < α x) ∧ (β < α x → duration ((Chain.join g u)⁻¹ • c) = α x - β ∧
      ∀ v ≠ 0, age ((Chain.join g u)⁻¹ • c) (e v) = age c (e (M *ᵥ v)) - α x) := by
  have mem (v) : e v ∈ range (toInt e M *ᵥ ·) ↔ v ∈ L.sub x := by simp [r, e.surjective.exists]
  have m : IsLeast ((fun v => age c (toInt e M *ᵥ v)) '' {0}ᶜ) (α x) := by
    obtain ⟨i, a⟩ := (h.least x).1
    obtain ⟨v, k : M *ᵥ v = _⟩ := L.sub_le.1 r.le i
    refine ⟨⟨e v, fun z => ?_, by simpa [k, h.age_pow]⟩, ?_⟩
    · simpa [show v = 0 by simpa using z, h.prime.ne_zero, L.col_ne] using k.symm
    · rintro _ ⟨v, n, rfl⟩
      obtain ⟨v, rfl⟩ := e.surjective v
      simpa using (h.mem_older.1 (h.le_iff.1 le_rfl (r.ge ⟨v, rfl⟩))).resolve_left (by simpa using mulVec_ne_zero o n)
  have iff : Stays ((Chain.join g u)⁻¹ • c) ↔ β < α x := by
    rw [h.stays.sub_iff o m, ← not_le, h.le_next b le_rfl, e.surjective.forall]; simp only [mem, not_exists, not_and, not_le]
  refine ⟨iff, fun l => ⟨?_, fun v n => by rw [h.stays.age_sub o m (iff.2 l) (by simpa), toInt_mulVec]⟩⟩
  obtain ⟨v, n, k⟩ := (h.le_next b l.le).1 le_rfl
  obtain ⟨⟨w, n', a⟩, le⟩ := h.stays.isGreatest_sub o m (iff.2 l) ⟨_, (mem v).not.2 n⟩
  obtain ⟨w, rfl⟩ := e.surjective w
  linarith [le ⟨_, (mem v).not.2 n, rfl⟩, (h.le_next b (sub_le_self _ (iff.2 l).duration_pos.le)).2 ⟨w, (mem w).not.1 n', a.ge⟩]

end Ages
end FormsAsCovers.Tests.Sublattices
