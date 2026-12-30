import Gln.GaussianModel.SteinbergRankThree.Coordinates.Separation.Basic
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Separation.GenericPeriods

namespace SteinbergRankThree.Coordinates.Pattern
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Separate

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [IsRich K] (p : Pattern K)

theorem _root_.SteinbergRankThree.Coordinates.Separate.site_mul (ζ : Fin 3 → Cl) (a b) : site ζ (a * b) = site (site ζ b) a := by
  ext j; simp only [site_apply, dot_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm

section
variable [Complete K] [AdicAction σ K]

theorem isEquivariant_coord : IsEquivariant Γ fun g : G => p.coord g where
  slow _ := p.isSlow_coord _
  smul γ g z := by rw [Γ.smul_eq_unitMat]; exact p.coord_units γ g z
  continuous g _ ε e := ((continuous_subtype_val.tendsto g).eventually (Metric.equicontinuousAt_iff_right.1 (p.equicontinuous_coord g) ε e)).mono
    fun _ h z _ => (dist_comm ..).trans_le (h z).le

theorem isEquivariant_value (d : D) : IsEquivariant Aff fun (x : AffineTransversal) (y : AffineLeaf) => (p.pull x.1 (addr d * x.2)).value y.1 (site y.2 (matL d)) where
  slow _ := isSlow_value _ (𝕜 := ⊥) isFn_fst (Separate.isFn_site (fun j => (isFn_apply j).comp isFn_snd) _)
  smul a x y := by
    rw [← p.value_rename x.1 _ (d * a.shift), ← value_units _ a.lin y.1, translate_eq_pull _ (h := unitAddr a.lin) (G.modulus (Γ.toG a.lin)), pull_pull]
    congr 1
    · simp [Aff.smul_affineTransversal, Γ.smul_G, mul_add, mul_assoc, add_comm]
    · exact Γ.smul_eq_unitMat ..
    · rw [map_mul, Separate.site_mul, Aff.smul_affineLeaf, add_comm]
      generalize site y.1.vec _ = v
      ext j; simp only [site_apply, dot_apply, Pi.smul_apply, Pi.add_apply, ← Finset.sum_add_distrib, Finset.smul_sum, ← smul_add, smul_comm (matL d j _)]
  continuous x _ ε e := (Metric.equicontinuousAt_iff_right.1 (p.equicontinuous_value continuous_fst.subtype_val
    (continuous_snd.const_mul (addr d)) continuous_zero continuous_zero x) ε e).mono fun _ h y _ => by
      simpa [dist_comm] using (h (y.1, site y.2 (matL d))).le

theorem isClosed_agree : IsClosed {g : Addrˣ × Addrˣ | Agree (p.coord g.1) (p.coord g.2)} :=
  isClosed_iff_frequently.2 fun (g, g') h => agree_iff.2 fun ε e => by
    have c g := Metric.equicontinuousAt_iff_right.1 (p.equicontinuous_coord g) (ε / 3) (by positivity)
    obtain ⟨k, a, b, c⟩ := (h.and_eventually ((c g).prod_nhds (c g'))).exists
    refine (agree_iff.1 a (ε / 3) (by positivity)).mono fun z l => ?_
    linarith [b z, c z, dist_triangle4_right (p.coord g z) (p.coord g' z) (p.coord k.1 z) (p.coord k.2 z)]

theorem agree_mul {g g' : Addrˣ} (h : Agree (p.coord g) (p.coord g')) (x : G) : Agree (p.coord (x * g)) (p.coord (x * g')) := by
  refine Γ.denseRange_toG.induction_on x (p.isClosed_agree.preimage (f := fun x : G => (x * g, x * g')) (by fun_prop)) fun γ => ?_
  refine (Tendsto.comp h (tendsto_generic_smul (Hs.isFn_smul isFn_id) (unitMat γ.1)⁻¹)).congr fun z => ?_
  simp [← p.coord_units γ g, ← p.coord_units γ g']

end

namespace Basic
variable [ValuedField K] [AdicField σ K] {p} (b : p.Basic)
include b

theorem exists_not_agree {g g' : Addrˣ} (n : ∀ e : E, g'.1 ≠ addr (algebraMap E D e) * g) :
    ∃ h u, ¬Agree (((p.pull 1 u).translate h).coord g) (((p.pull 1 u).translate h).coord g') := by
  obtain ⟨x, n⟩ := exists_conj_notMem (h := g' * g⁻¹) fun e h => n e (by simp [← h])
  by_contra! a
  refine n (b.mem_range (p.scale (-Real.log (modulus (x * (g' * g⁻¹) * x.1⁻¹))) 0) (h := x * (g' * g⁻¹) * x.1⁻¹) fun u => ?_)
  have := a (g⁻¹ * x.1⁻¹) u
  rw [← coord_mul, ← coord_mul] at this
  refine Tendsto.congr (fun z => ?_) (agree_mul _ this x)
  simp [-map_mul, coord, translate, pull_pull, pull_scale, mul_assoc]

theorem exists_coord {g g' : Addrˣ} (n : ∀ e : E, g'.1 ≠ addr (algebraMap E D e) * g) : ∃ h u, ∃ r > 0,
    Tendsto (fun z => dist (((p.pull 1 u).translate h).coord g z) (((p.pull 1 u).translate h).coord g' z)) (generic Hs) (𝓝 r) :=
  let ⟨h, u, n⟩ := b.exists_not_agree n
  ⟨h, u, exists_pos (isSlow_coord _ g) (isSlow_coord _ g') n⟩

theorem separated : Separated Hs K Γ G := fun g g' n => by
  obtain ⟨h, u, n⟩ := b.exists_not_agree (g := g) (g' := g') fun e h => n <| by
    have : e ^ 3 = 1 := (algebraMap E Scal).injective (by simpa using congrArg reducedNorm₂ h.symm)
    obtain ⟨v⟩ : Nonempty (NumberField.InfinitePlace E) := inferInstance
    have φ := v.embedding_of_isReal (NumberField.IsTotallyReal.isReal v)
    obtain rfl : e = 1 := φ.injective ((by decide : Odd 3).pow_injective (by simp [← map_pow, this]))
    ext; simp [h]
  exact ⟨_, isEquivariant_coord _, n⟩

theorem separated_aff : Separated AffineLeaf K Aff AffineTransversal := fun (g, u) (g', u') n => by
  by_contra! a
  obtain ⟨h, eh⟩ : ∃ h, g'.1 * g.1⁻¹ = h := ⟨_, rfl⟩
  obtain ⟨t, rfl⟩ : ∃ t, u + t * g.1.1 = u' := ⟨(u' - u) * g.1⁻¹.1, by simp⟩
  have k {d} (n : d ≠ 0) (v) : Agree (fun y : AffineLeaf => (p.pull 1 v).value y.1 y.2) fun y => (p.pull h (v + addr d * t)).value y.1 y.2 := by
    have f d : IsFn ⊥ fun y : AffineLeaf => (y.1, site y.2 (matL d)) := isFn_fst.prodMk (Separate.isFn_site (fun j => (isFn_apply j).comp isFn_snd) _)
    have one (ζ : Fin 3 → Cl) : site ζ 1 = ζ := by ext; simp [site_apply, dot_apply, Matrix.one_apply]
    have i {d} (n : d ≠ 0) (ζ : Fin 3 → Cl) : site (site ζ (matL d⁻¹)) (matL d) = ζ := by simp [← Separate.site_mul, ← map_mul, n, one]
    refine ((a _ ((p.pull g⁻¹ (v - addr d * u * g.1⁻¹.1)).isEquivariant_value d)).comp (tendsto_generic (f d⁻¹) (f d) (by simp [i n])
      (by simpa using fun _ : Hs => i (inv_ne_zero n)))).congr fun y => ?_
    simp [i n, pull_pull, eh, mul_add, add_mul, mul_assoc, add_comm _ (addr d * t)]
  obtain rfl : t = 0 := b.eq_zero fun d => by
    classical
    obtain ⟨e, n⟩ := Infinite.exists_notMem_finset {0, -d}
    refine (k (d := e) (by grind) _).trans ?_
    simpa [add_mul] using (k (d := d + e) (by grind) 0).symm
  simp only [mul_zero, add_zero] at k
  have : h.1 - 1 = 0 := b.eq_zero fun d => (k one_ne_zero _).trans <|
    (Tendsto.comp (k one_ne_zero (-addr d)).symm (tendsto_shift (-matL d))).congr fun y => by
      simp [← p.value_rename _ (-addr d) d, mul_sub, neg_add_eq_sub]
  simp_all [sub_eq_zero, mul_inv_eq_one]

end SteinbergRankThree.Coordinates.Pattern.Basic
