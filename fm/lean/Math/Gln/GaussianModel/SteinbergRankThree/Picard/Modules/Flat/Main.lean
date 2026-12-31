import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Roots
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.RegularTests
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LineBundleExactness.Main

namespace SteinbergRankThree.Picard.Modules.Flat

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {𝓕 : Family v.variety} {R : ℕ → Frame Ω G P} {φ γ : ℕ → Profile G} {s : IsStem 𝓕 R γ} {Y L L' : ℕ → Sys Ω} {p : ℕ → Sys Ω × ℝ} {h a b k : ℕ}
  {β : Profile G}

omit [IsRich Ω] in
theorem fits_cell (c : IsCell S β) {T u} (m : T ∈ S.frames) (z : 0 ≤ u) (l : u ≤ T.width) : S.Fits T (u • β) :=
  ⟨m, (Divisor.tsupport_smul_subset ..).trans (c.small.trans interior_subset), by
    simp only [Divisor.peak_smul, max_eq_left z]; linarith [mul_le_mul_of_nonneg_left c.wide z]⟩

namespace Rooted

variable (r : Rooted s Y p) (u : Undoes 𝓕 φ L L')
include u

theorem size_le (t : IsThin S φ) (y : Y = L ^ a * L' ^ b) : ∀ᶠ n in 𝓕.𝒰,
    exc (r.root n).source (r.root n).null ≤ (1 + (2 + 2 * (a + b : ℝ)) ^ 2) * (r.root n).unit := by
  have w (m : ℕ) : ∀ᶠ n in 𝓕.𝒰, v.variety.Width (s.copy.sys n * v.pad (R n) (φ n) ^ m) ((2 + 2 * m) * 𝓕.unit n) := by
    filter_upwards [s.hasWidth.width s.thin one_lt_two, s.hasWidth.width t one_lt_two] with n x y
    exact v.variety.width_mono (v.variety.width_mul x (Surface.Var.Width.pow y m)) (by linarith)
  have e := (u.equivalent s.mem (.of_forall s.width)).pow (u.left.mul u.right) (a + b)
  have m (a b) := (u.left.pow a).mul (u.right.pow b)
  have d : 𝓕.dimOf (s.copy.rank * r.copy.rank) (s.copy.mul r.copy).source (s.copy.mul r.copy).kernel ≤ (2 + 2 * (a + b : ℝ)) ^ 2 := by
    have := 𝓕.dimOf_mul (κ := s.copy.rank) (Y := 1) r.off s.copy.on_source s.copy.on_kernel
    simp only [pow_unit, mul_one] at this
    refine this.trans_le ?_
    grw [s.tempered.dimOf_congr r.equivalent, y, s.tempered.dimOf_le_mul (m a b) (m b a),
      show L ^ a * L' ^ b * (L ^ b * L' ^ a) = (L * L') ^ (a + b) by simp only [pow_add, mul_pow]; ac_rfl, s.tempered.dimOf_congr e,
      s.tempered.dimOf_eq e.right, 𝓕.lim_eq (tendsto_const_nhds.congr fun n => (div_self (s.rank_pos n).ne').symm), one_mul]
    exact Family.dim_le fun _ l => Nat.cast_add (R := ℝ) a b ▸ Family.hull_le_of_width (w _) l
  filter_upwards [r.relations.corank 1 one_pos] with n l
  have := r.unit_pos n
  grw [← d, add_mul]
  exact sub_le_iff_le_add.1 l

theorem isFlat [IsAddTorsionFree Ω.M] (𝓛 : LeafFamily v) (c : Cells S φ γ) (e : 𝓕.𝒰 = hyperfilter ℕ) (y : Y = L ^ a * L' ^ b * (L * L') ^ k)
    (l : depth * (a + b) ≤ k) (i : IsCell S β) {T : ℕ → ℕ → Frame Ω G P} (w : ∀ a ≤ h, ∀ n, 𝓕.unit n ≤ (T n a).width)
    (f : ∀ a ≤ h, r.Fills (T · a) (𝓕.unit · • β)) : IsFlat 𝓛 h 𝓕.unit β T r.root := by
  intro X κ t d p size x
  obtain rfl := funext t
  rw [← e] at size x ⊢
  let Z : TestSheafData 𝓕 h R (𝓕.unit · • β) := ⟨X, κ, fun n => (d n).symm.mono_right Set.subset_union_left,
    fun n => fits_cell i (v.subset (s.mem n)) (𝓕.unit_pos n).le (s.width n).ge,
    fun n l => fits_cell i (v.subset (Test.mem ..)) (𝓕.unit_pos n).le (w _ l n), p, size _⟩
  have o : r.copy.Off Z.sites := ⟨r.off.pos, fun n => ((d n).symm.mono_right Set.subset_union_right).union_left (r.off.disjoint n)⟩
  have own : Z.OperatorsFlatHypothesis 𝓛 := fun I b t d k ε p => (x I b t d k ε p).mono fun _ x => x.own
  have nets (a) (l : a ≤ h) : Z.Nets 𝓛 a := fun I b t d k j ε p => (x I b t d k ε p).mono fun _ x => x.leaf j l
  have m : (Z.graded s).Tempered 𝓕 (Z.unit s) := fun _ => Z.tempered s
  have z := (own.stays s c e).cone c.leaf u .one e l m (fun a l => (nets a l).leafy s c e l) (B := ![]) ⟨by simp, by simp⟩ 0
  rw [show (leafSequenceProduct φ (![] : Fin 0 → LeafSequence 𝓕 𝓛) 0).sys = 1 from rfl, one_mul, one_mul, ← y, ← m.acyclic_congr r.equivalent, ← mul_one r.copy.sys,
    ← (Z.graded s).acyclic_mul o, Graded.acyclic_iff (N := fun n a => (X n).space a ⊓ (r.root n).source)
      (Z := fun n a => (X n).rel a ⊔ (r.root n).rootRelations ((X n).frame a) (𝓕.unit n • β)) _ (fun a l => r.gives Z o l (f a l)) r.pos] at z
  convert z using 5 with ε _ n
  · rfl
  simp only [root_unit, Pi.mul_apply, Z]; ring

end Rooted

end SteinbergRankThree.Picard.Modules.Flat
