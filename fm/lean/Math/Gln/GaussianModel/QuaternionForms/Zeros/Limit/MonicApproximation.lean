import Gln.GaussianModel.QuaternionForms.Zeros.Limit.IncreasingLimit

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace Variety
open Zeros

variable {E B B' R R' ι ι' κ : Type} [VField E] [NRing B] [NRing B'] [NRing R] [NRing R'] [Fintype ι] [Fintype ι'] [Fintype κ]
  {Z : Variety B R ι} {y : Pt B} {K : Set (Pt B)} {i : ι} {n n' s s' : ι → ℝ≥0} {m m' c : ℝ≥0} {ψ ψ' : ι → Pt R → ℝ≥0∞} {u f g : Pt R → ℝ≥0∞}

theorem Monic.at {a} (h : Z.Monic K i m a) (k : y ∈ K) : Z.Monic {y} i m a :=
  let ⟨ξ, ϖ, c, p, ⟨ε, q, l⟩, e⟩ := h; ⟨ξ, ϖ, c, p, ⟨ε, q, fun _ e => e ▸ l y k⟩, e⟩

theorem space_subset (k : y ∈ K) : Z.space y ⊆ Z.spaces K := fun _ m => ⟨(mem_space.1 m).1 ▸ k, m.2⟩

variable (Z K i m f) in
structure Approx where
  a : ℕ → R
  (c mass : ℕ → ℝ≥0)
  monic (k) : Z.Monic K i (mass k) (a k)
  tendsto : Tendsto (fun k => c k * mass k) atTop (𝓝 m)
  rises : Rises (Z.spaces K) (fun k x => c k * x.len (a k)) f

@[simps] def Approx.at (A : Z.Approx K i m f) (k : y ∈ K) : Z.Approx {y} i m f :=
  ⟨A.a, A.c, A.mass, fun j => (A.monic j).at k, A.tendsto, fun x m => A.rises x (space_subset k m)⟩

variable (Z i) in
theorem exists_spread : ∃ (ξ ξ' : R) (m m' C : ℝ≥0), Z.Param i m ξ ∧ Z.Param i m' ξ' ∧ (∀ y, Z.Divides y ξ ξ') ∧ ∀ x : Pt R, Spread C (x ξ) := by
  obtain ⟨ξ, n, -, h⟩ := Z.exists_params i
  have p j := (h j).1.pos.ne'
  refine ⟨_, _, _, _, (n 2 + 1) / n 1, (h 1).1, (h 2).1, (h 1).2.1, fun x => ?_⟩
  have l j := (h j).1.len_eq x
  generalize Z.depth i x = t at l
  induction t with
  | top => exact .inl (eq_zero_of_forall_le_v fun s => ((h 0).2.2 x).le_v (by simp) (by simp [l, p]))
  | coe t =>
    refine .inr ⟨n 1 * t, by simp [l], ?_⟩
    obtain rfl | q := eq_zero_or_pos t
    · simpa using len_eq_zero_iff.1 (by rw [Pt.len_hom, l 1]; simp : len (x (ξ 1)) = 0)
    refine ((h 1).2.2 x).rks_eq_one ?_
    rw [Pt.len_hom, l, ← NNReal.coe_mul, ← mul_assoc, div_mul_cancel₀ _ (p 1), ENNReal.ofReal_coe_nnreal]
    norm_cast; gcongr; simp

theorem exists_approx_depth (k : Pt.Anchored K) (h : IsProper (Z.spaces K) (Z.depth i) m f) : ∃ A : Z.Approx K i m f, ∃ δ > (0 : ℝ≥0),
    ∀ y ∈ K, ∀ (a : ι → R) (n : ι → ℝ≥0) k, (∀ j, Z.Monic {y} j (n j) (a j)) → a i = A.a k → ∀ᵐ x ∂Z.common y a, δ ≤ Z.depth i x := by
  have := Z.hasConst
  obtain ⟨ξ, ξ', w, w', C, p, p', d, s⟩ := Z.exists_spread i
  obtain ⟨δ, q, M, P, D, ϖ, c, t, r, e⟩ := exists_rows (φ := Z.alg) k (fun _ m => m.1) C.2 s p.pos p.len_eq h
  have := p'.pos
  refine ⟨⟨_, c, _, fun j => ⟨_, ϖ j, D j, p.isPow (e j).2.1 (e j).1, ⟨_, ?_, (e j).2.2⟩, rfl⟩, t, r⟩, δ / w', by positivity, fun y m a n j o l => ?_⟩
  · have := (e j).1; positivity
  have := k.isAnchored m
  filter_upwards [ae_le_len_common o l ((e j).2.2 y m) ((d y).isPow (e j).2.1 (isPow_tensorPower default _ _))] with x b
  rw [x.len_isPow (isPow_tensorPower ..), p'.len_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.mul_le_mul_iff_right (by simpa using (e j).1) (by simp), ENNReal.ofReal_coe_nnreal] at b
  exact ENNReal.coe_div_le.trans (ENNReal.div_le_of_le_mul' b)

theorem exists_approx [k : y.IsAnchored] (h : Z.Proper y i m f) : Nonempty (Z.Approx {y} i m f) := (exists_approx_depth k.out h).nonempty

variable [y.IsAnchored]

open Classical in
variable (Z y) in
def system : System (Pt R) ι (R × ℝ≥0) where
  space := Z.space y
  Mem i n a := ∃ m, Z.Monic {y} i m a.1 ∧ n = a.2 * m
  fn a x := a.2 * x.len a.1
  μ a := (∏ i, (a i).2) • Z.common y fun i => (a i).1
  measurable _ := by fun_prop
  mass h := by choose m h e using h; simp [common_univ h, e, Finset.prod_mul_distrib, ENNReal.smul_def]
  ae_mem h := by choose _ m h _ using h; exact Measure.ae_smul_measure (ae_mem_space_common h) _
  symm {a i _ b} h k := by
    choose _ m h _ using h
    simp only [lintegral_smul_measure, lintegral_const_mul _ (Pt.measurable_len _), common_symm h k.choose_spec.1, ENNReal.smul_def, smul_eq_mul,
      apply_update fun _ => Prod.fst, apply_update fun _ => Prod.snd, ← mul_assoc, ← ENNReal.coe_mul, Finset.prod_update_of_mem (Finset.mem_univ i)]
    congr 2
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]; ring

open Classical in
theorem pairing_system : (Z.system y).pairing ψ u = Z.pairing y ψ u :=
  le_antisymm (iSup₂_le fun a h => le_iSup₂_of_le (fun i => (a i).1) (fun i => (a i).2) <|
      le_iSup_of_le (fun i => ⟨let ⟨_, m, k, _⟩ := h.1 i; ⟨m, k⟩, h.2 i⟩) (lintegral_smul_measure ..).le)
    (iSup₂_le fun a c => iSup_le fun h => le_iSup₂_of_le (fun i => (a i, c i))
      ⟨fun i => let ⟨m, k⟩ := (h i).1; ⟨_, m, k, rfl⟩, fun i => (h i).2⟩ (lintegral_smul_measure (∏ i, c i) u).ge)

open Classical in
theorem Approx.tends (A : Z.Approx {y} i m f) : (Z.system y).Tends i m f fun k => (A.a k, A.c k) :=
  ⟨⟨_, fun k => ⟨_, A.monic k, rfl⟩, A.tendsto⟩, A.rises⟩

omit [y.IsAnchored] in
variable (Z y i u c) in
theorem rises_min_depth : Rises (Z.space y) (fun k x => min (((k : ℝ≥0) + 1 : ℝ≥0) * Z.depth i x) (c + u x)) fun x => u x + c := by
  refine (Rises.min (φ := fun _ => ∞) (fun x m => ⟨fun _ _ l => by dsimp only; gcongr, ?_⟩) .const).congr fun x _ => by simp [add_comm]
  simp [← ENNReal.iSup_mul, ← ENNReal.iSup_add, ENNReal.iSup_natCast, (m.2 i).ne']

open Classical in
theorem test_of_isPot (p : IsPot (Z.space y) u) : (Z.system y).Test u := fun i ε q =>
  ⟨_, Z.rises_min_depth y i ε u, fun k => ⟨_, _, (exists_approx (isProper_min_add (by positivity) q p)).some.tends⟩⟩

namespace Approx

variable (A : ∀ i, Z.Approx {y} i (n i) (ψ i))

def measure (k : ℕ) : Measure (Pt R) := (∏ i, (A i).c k) • Z.common y fun i => (A i).a k

theorem measure_univ (k) : measure A k univ = (∏ i, (A i).c k * (A i).mass k : ℝ≥0) := by
  simp [measure, common_univ fun i => (A i).monic k, Finset.prod_mul_distrib, ENNReal.smul_def]

theorem ae_mem (k) : ∀ᵐ x ∂measure A k, x ∈ Z.space y := Measure.ae_smul_measure (ae_mem_space_common fun i => (A i).monic k) _

open Classical in
theorem monotone (p : IsPot (Z.space y) u) : Monotone fun k => ∫⁻ x, u x ∂measure A k := System.monotone (fun i => (A i).tends) (test_of_isPot p)

open Classical in
theorem tendsto_pairing (p : IsPot (Z.space y) u) : Tendsto (fun k => ∫⁻ x, u x ∂measure A k) atTop (𝓝 (Z.pairing y ψ u)) := by
  have := System.tendsto_pairing (fun i => (A i).tends) (test_of_isPot p)
  rw [pairing_system] at this
  exact this

end Approx
end Variety
end QuaternionForms
