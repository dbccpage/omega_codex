import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.OpenLattices
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.KoszulComplexes
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Koszul

namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory MulOpposite
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H ι : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] {p : Polarisation P Γ} {j k : Cocycle σ P Γ} {ρ τ : σ → H → P → ℝ≥0} {t v w : ℝ}
  [IsLamination P Γ H] {L : Label K P Γ H} {s : L.Fun}

theorem mem_lat_of_exact [LinearOrder ι] {q : ι → L.End} (c : ∀ a b, Commute (q a) (q b))
    (h : ∀ t, KosExact q fun S => L.lat (j * k ^ S.card) (bulk t * ρ * τ ^ S.card)) (m : s ∈ L.lat j (bulk t * ρ))
    (e : ∀ a, q a s ∈ L.lat (j * k) (ρ * τ)) : s ∈ L.lat j ρ := by
  obtain l | l := le_total t 0
  · exact L.lat_bulk_le l m
  simpa using (h t).mem (x := s) (h 0) (fun S x => by simpa only [mul_assoc] using fun m => L.lat_bulk_mono l m) c (by simpa) (by simpa)

namespace BasePointFreeSections
variable (W : BasePointFreeSections P Γ H)

variable (L) in
theorem exact (h : IsGood p j ρ) {w : Fin W.m → ℝ} (pos : ∀ c, 0 < w c) : KosExact (fun c => (W.sect c).scalar L.toCuts (w c))
    fun S => L.lat (j * W.line.cocycle (∑ c ∈ S, w c)) (ρ * W.line.weight (∑ c ∈ S, w c)) := fun x m e => by
  lamination_instances P Γ H
  obtain ⟨δ, o, n⟩ := L.exists_mem_lat m
  have o' : 0 < δ / 8 := by linarith
  obtain ⟨τ, u, k, c⟩ := h _ o'
  have c (v) := c.mul (Akin.refl (W.line.weight v) _ o')
  obtain ⟨y, b, f⟩ := W.koszul L u k pos (f := op (dilate K (δ / 2)) • x) (fun S => ⟨Submodule.smul_mem _ _ (m S).1, by
    have : L.Le _ (bulk (δ / 2) * _) := Cuts.le_dilate.2 ((L.le_of_mem_lat (n S)).close (w := -(δ / 2)) (c _) (by linarith))
    simpa [bulk_bulk] using this⟩) (by rw [kos_smul, e, smul_zero])
  refine ⟨op (dilate K (-(δ / 2))) • y, fun S => L.mem_lat'.2 ⟨Submodule.smul_mem _ _ (b S).1, -(δ / 4), by linarith, ?_⟩, ?_⟩
  · exact Cuts.Le.close (v := -(δ / 2)) (Cuts.le_dilate.2 (b S).2) (c _).symm (by linarith)
  · simp [kos_smul, f, smul_smul, ← op_mul, ← dilate_add]

variable (L) in
theorem exact_pow (h : IsGood p j ρ) (pos : 0 < w) : KosExact (fun c => (W.sect c).scalar L.toCuts w)
    fun S => L.lat (j * W.line.cocycle w ^ S.card) (ρ * W.line.weight w ^ S.card) := (W.exact L h fun _ => pos).congr fun S =>
  L.lat_congr (fun _ => (eventually_exponent_nat_mul S.card w).mono fun _ e => by ext; simp [e, pow_mul'])
    (.of_eq ((eventually_exponent_nat_mul S.card w).mono fun _ e => by simp [Line.weight, e, pow_mul']))

theorem isometry (h : IsGood p j ρ) (pos : 0 < w) (m : s ∈ L.lat j (bulk t * ρ))
    (e : ∀ c, (W.sect c).scalar L.toCuts w s ∈ L.lat (j * W.line.cocycle w) (ρ * W.line.weight w)) : s ∈ L.lat j ρ :=
  mem_lat_of_exact (fun _ _ => Sect.commute _ _ pos pos) (fun t => W.exact_pow L (h.bulk t) pos) m e

theorem onto (h : IsGood p j ρ) (pos : 0 < w) (l : W.m * w ≤ v) (m : s ∈ L.lat (j * W.line.cocycle (v + w)) (ρ * W.line.weight (v + w))) :
    ∃ y : Fin W.m → L.Fun, (∀ c, y c ∈ L.lat (j * W.line.cocycle v) (ρ * W.line.weight v)) ∧ ∑ c, (W.sect c).scalar L.toCuts w (y c) = s := by
  have a : 0 ≤ v + w - W.m * w := by linarith
  have b (S : Finset (Fin W.m)) : 0 ≤ ∑ _ ∈ S, w := by positivity
  have := W.exact L (h.mul (W.nef_line.isFair_of_nef (v + w - W.m * w))) fun _ => pos
  simp only [mul_assoc, ← L.lat_congr (Cocycle.Same.mul (.refl j) (W.line.cocycle_add a (b _)))
    (Akin.mul (.refl ρ) (.of_eq (τ := _ * _) (W.line.weight_add a (b _))))] at this
  refine (this.top (x := s) (by simpa using m)).imp fun y h => ⟨fun c => ?_, h.2⟩
  simpa [Nat.cast_sub c.pos, sub_one_mul] using h.1 c

theorem generate (h : IsGood p j ρ) {M : ℝ → Submodule (UnitBallSubring₆ K) L.Fun} (pos : 0 < v) (b : L.lat (j * W.line.cocycle v) (ρ * W.line.weight v) ≤ M v)
    (e : ∀ t ≥ v, ∀ w > 0, ∀ c, ∀ s ∈ M t, (W.sect c).scalar L.toCuts w s ∈ M (t + w)) (l : v ≤ t) :
    L.lat (j * W.line.cocycle t) (ρ * W.line.weight t) ≤ M t := by
  rw [le_iff_eq_or_lt] at l
  obtain rfl | l := l
  · exact b
  obtain ⟨n, w, o, k, rfl⟩ : ∃ (n : ℕ) (w : ℝ), 0 < w ∧ W.m * w ≤ v ∧ t = v + n * w := by
    obtain ⟨n, k, o⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (W.m * (t - v))).eventually_le_const pos).and (eventually_gt_atTop 0)).exists
    exact ⟨n, (t - v) / n, div_pos (sub_pos.2 l) (mod_cast o), by rwa [← mul_div_assoc], by field_simp; ring⟩
  clear l
  induction n with
  | zero => simpa using b
  | succ n ih =>
    have l : v ≤ v + n * w := le_add_of_nonneg_right (by positivity)
    rw [Nat.cast_succ, add_one_mul, ← add_assoc]
    intro s m
    obtain ⟨y, a, rfl⟩ := W.onto h o (k.trans l) m
    exact sum_mem fun c _ => e _ l w o c _ (ih (a c))

end BasePointFreeSections
end SteinbergRankThree.Bundles
