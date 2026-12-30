import Gln.GaussianModel.Ramanujan.HodgeSign.Divisors
import Gln.GaussianModel.Ramanujan.HodgeSign.StringNumbers
import Gln.GaussianModel.Ramanujan.HodgeSign.ChordlessLoop

namespace RamanujanBound.Sign

open Function Variety Covering Test Filter Topology

variable {k : Type} [Field k] [IsGround k] {X : Variety k} [X.Projective] {Γ M S : Type} [Group Γ] [MulAction Γ S] [AddCommGroup M] [Module ℂ M]

structure Sheets (C : X.Covering Γ) (R : S → S → Prop) where
  pt : S → X.Point
  lift : S → Γ
  mem (s) : pt s ∈ C.Z
  pt_smul (γ : Γ) (s) : pt (γ • s) = pt s
  lift_smul (γ : Γ) (s) : lift (γ • s) = γ * lift s
  meets (s t) : Meets C (pt s) (pt t) ((lift t)⁻¹ * lift s) ↔ s = t ∨ R s t
  ne {s t} : R s t → pt s ≠ pt t

namespace Sheets

variable {C : X.Covering Γ} {R : S → S → Prop} (E : Sheets C R) (L : Loop Γ R) {ρ : Representation ℂ Γ M}

theorem point_eq_zero {θ : ℂ} (ne : θ ≠ 1) {g : M} (hg : ρ L.γ g = θ • g) (j : ℕ) : C.point ρ (E.pt (L.z j)) (ρ (E.lift (L.z j))⁻¹ g) = 0 := by
  have same (g : M) (j : ℕ) : C.point ρ (E.pt (L.z j)) (ρ (E.lift (L.z j))⁻¹ g) = C.point ρ (E.pt (L.z 0)) (ρ (E.lift (L.z 0))⁻¹ g) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨y, l, l', e⟩ := (E.meets _ _).2 (.inr (L.adj j))
      rw [← ih]
      convert (point_of_le (ρ := ρ) (E.mem _) l' (ρ (E.lift (L.z j) * C.move (E.pt (L.z j)) y)⁻¹ g)).trans (point_of_le (E.mem _) l _).symm using 2 <;>
        simp [← e]
  have := same (ρ L.γ g) L.b
  rw [← zero_add (L.b : ℤ), L.periodic_one, E.pt_smul, E.lift_smul, mul_inv_rev, map_mul, Module.End.mul_apply, ρ.inv_self_apply, hg, map_smul,
    map_smul] at this
  rw [same]
  exact (smul_eq_zero_iff_right (sub_ne_zero.2 ne)).1 (by rw [sub_smul, ← this]; simp)

variable {p : ℕ} [CharP k p] [Fact p.Prime] [C.Smooth] [X.Integral] (free : ¬ IsOfFinOrder L.γ) {a : ℕ} (total : X.dim = a + 2)
include free total

variable (ρ) in
theorem exists_eigen (div : ∀ s, IsPrimeDivisor C a (E.pt s)) {h : X.G} (ample : X.Ample h) : ∃ μ₀ : ℝ, ∀ᶠ μ : ℝ in 𝓝 μ₀,
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∃ v : Fin L.b → ℂ, v ≠ 0 ∧ ∀ g : M, ρ L.γ g = θ • g →
      Eigen C ρ (fun c : Fin L.b => E.pt (L.z c)) h a μ fun c => v c • ρ (E.lift (L.z c))⁻¹ g := by
  obtain ⟨w, symm, H⟩ := exists_weights C ρ total ample
  choose supp ne formula using fun s t => H _ _ (div s) (div t)
  obtain ⟨μ₀, band⟩ := L.exists_eigenvector_of_mem_interval free (m := fun s t => w (E.pt s) (E.pt t) ((E.lift t)⁻¹ * E.lift s)) (fun s t => by simp [symm (E.pt s)])
    (fun s t n => (E.meets s t).1 (supp s t _ (by simpa using n))) (by simp [E.pt_smul, E.lift_smul, mul_assoc])
    fun j => by simpa using ne _ _ (E.ne (L.adj j)) _ ((E.meets _ _).2 (.inr (L.adj j)))
  refine ⟨μ₀, band.mono fun μ ⟨θ, norm, ne, v, hv, e⟩ => ⟨θ, norm, v, hv, fun g hg => ⟨?_, fun j => ?_⟩⟩⟩
  · refine (map_sum ..).trans (Finset.sum_eq_zero fun c _ => ?_)
    obtain ⟨n, -, e⟩ := exists_degree C ρ ample (E.mem (L.z c)) (div _).dim.le
    rw [← chern_pow_congr ((div (L.z c)).dim ▸ gen_sub_cyc _ _), e, map_smul, E.point_eq_zero L ne hg]; simp
  have hθ : θ ≠ 0 := by rintro rfl; simp at norm
  have pow (n : ℤ) : ρ (L.γ ^ n) g = θ ^ n • g := by
    have inv : ρ L.γ⁻¹ g = θ⁻¹ • g := by rw [ρ.inv_apply_eq_iff, map_smul, hg, inv_smul_smul₀ hθ]
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, zpow_add_one₀ hθ, map_mul, Module.End.mul_apply, hg, map_smul, ih, smul_smul, mul_comm]
    | pred n ih => rw [zpow_sub_one, zpow_sub_one₀ hθ, map_mul, Module.End.mul_apply, inv, map_smul, ih, smul_smul, mul_comm]
  have e := e M (fun δ => ρ (E.lift (L.z j))⁻¹ (ρ δ g)) (by simp [pow]) j
  rw [map_one, Module.End.one_apply, mul_smul] at e
  simp only [← e, map_sum, formula]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← finsum_comp_equiv ((Equiv.mulLeft (E.lift (L.z j))).trans (Equiv.mulRight (E.lift (L.z c))⁻¹)), Finsupp.linearCombination_apply, Finsupp.sum,
    finsum_eq_sum_of_support_subset (s := (w (E.pt (L.z c)) (E.pt (L.z j))).support)]
  · simp [E.pt_smul, E.lift_smul, mul_smul, Int.cast_smul_eq_zsmul]
  · exact fun δ n => Finsupp.mem_support_iff.2 fun z => n (by simp [E.pt_smul, E.lift_smul, z])

omit free total in
theorem _root_.RamanujanBound.Sign.exists_divisor {ι : Type} [Fintype ι] {z : ι → X.Point} (B : BlowUp z) (total : X.dim = a + 2) {i} (hz : z i ∈ C.Z) :
    ∃ e, IsPrimeDivisor (C.comap B.map) a e ∧ B.map.pt e = z i ∧ ∀ y, e ≤ y ↔ z i ≤ B.map.pt y := by
  obtain ⟨F, _, j, o, ker, smooth⟩ : ∃ (F : Variety k) (_ : F.Integral) (j : Map F B.W) (_ : j.Onto), RingHom.ker j.ring = .span {(B.form i).val} ∧
    F.SmoothAlong ⊥ := ⟨_, B.integral i, B.W.cutMap _, inferInstance, Ideal.mk_ker, B.smooth_cut i⟩
  have mem : (B.form i).val ∈ (j.pt F.generic).ideal := Map.Onto.ker_le j _ (ker.ge (Ideal.mem_span_singleton_self _))
  have iff y : j.pt F.generic ≤ y ↔ (B.form i).val ∈ y.ideal := ⟨(· mem), fun m => by
    obtain ⟨y, rfl⟩ := Map.Onto.exists_pt j (x := y) (by simpa [ker]); simp⟩
  have le y := (iff y).trans (B.exceptional i).le_pt.symm
  have pt : B.map.pt (j.pt F.generic) = z i := by
    obtain ⟨y, e⟩ := B.surjective (z i)
    exact ((B.map.pt_mono ((le y).2 e.ge)).trans e.le).antisymm ((le _).1 le_rfl)
  have dvd (y : B.W.Point) t (m : t ∈ (j.pt F.generic).ideal) : ∃ b ∉ y.ideal, b * t ∈ Ideal.span {(B.form i).val} := by
    obtain ⟨s, irr, ne⟩ := y.exists_form
    obtain ⟨n, hn⟩ := o.le_irr (Ideal.mem_map_of_mem _ irr)
    obtain ⟨r, e⟩ := F.generic_ideal.le ((Map.Onto.mem_pt j).1 m) _ hn
    exact ⟨s.val ^ (n * r), mt (y.isPrime.mem_of_pow_mem _) ne, ker.le (by simpa [pow_mul] using e)⟩
  have : B.W.Integral := .of_point (j.pt F.generic)
  have ne := (B.exceptional i).regular.ne_zero
  refine ⟨_, ⟨(C.hom B.map).mem_Z.2 (pt ▸ hz), ?_, fun y _ => ?_, B.form i, ⟨inferInstance, fun y _ => ?_, fun y _ => ?_⟩, iff⟩, pt, le⟩
  · have := Point.dim_of_minimal (x := B.W.generic) (y := j.pt F.generic) (s := B.form i) (by simpa [generic_eq_bot])
      ⟨⟨generic_le _, mem⟩, fun y h _ => (iff y).2 h.2⟩
    rw [dim_generic, B.dim] at this; omega
  · obtain ⟨w, -, e⟩ := Map.Onto.exists_of_le j ((B.W.range_pt_cut _).le ⟨y, rfl⟩)
    rw [Map.Onto.smoothAt_iff (B.W.cutMap _), ← e, show RingHom.ker (B.W.cutMap (j.pt F.generic).ideal).ring = _ from Ideal.mk_ker]
    exact ((Map.Onto.smoothAt_iff j w).1 (smooth w (by simp))).saturate (Map.Onto.ker_le j _) (ker ▸ dvd _)
  · rw [show RingHom.ker (B.W.cutMap (j.pt F.generic).ideal).ring = _ from Ideal.mk_ker, ← Set.image_singleton, ← Ideal.map_span]
    exact (Gysin.map_le_map.2 (dvd y)).antisymm (Ideal.map_mono (by simpa))
  · exact Gysin.isRegular_iff.2 fun c e => ⟨1, y.ideal.one_notMem, by simpa [ne] using e⟩

include p in
theorem exists_interval {Ω : Type} [MeasurableSpace Ω] [MulAction Γ Ω] (𝒞 : Colours Ω) [𝒞.Invariant Γ] [C.IsLamination 𝒞] [Fintype (Set.range E.pt)]
    (B : BlowUp (Subtype.val : Set.range E.pt → _))
    (waves : ∀ θ : ℂ, ‖θ‖ = 1 → ∃ g g', 𝒞.rep Γ L.γ g = θ • g ∧ 𝒞.mean (g * g') ≠ 0) : ∃ x : ℝ, ∀ᶠ y in 𝓝 x, IsNumber k y := by
  choose e div pt le using fun i : Set.range E.pt => exists_divisor (C := C) B total (i := i) (by obtain ⟨_, s, rfl⟩ := i; exact E.mem s)
  let E' : Sheets (C.comap B.map) R :=
    { pt s := e ⟨_, s, rfl⟩, lift := E.lift, mem _ := (div _).mem, pt_smul := by simp [E.pt_smul], lift_smul := E.lift_smul
      meets s t := by simp only [← E.meets, Meets, le, comap_move, pt, B.surjective.exists]
      ne r h := E.ne r (by simpa [pt] using congrArg B.map.pt h) }
  have : B.W.Integral := .of_point (E'.pt (L.z 0))
  have := IsLamination.comap C 𝒞 B.map B.surjective
  obtain ⟨h, ample⟩ := B.W.exists_ample
  obtain ⟨μ₀, band⟩ := E'.exists_eigen L (𝒞.rep Γ) free (B.dim.trans total) (fun _ => div _) ample
  obtain ⟨c, pos, H⟩ := exists_number (C.comap B.map) 𝒞 (z := fun c : Fin L.b => E'.pt (L.z c)) (j := 1) (a := a) (fun _ => E'.mem _)
    (fun _ => (div _).smooth) (fun _ => (div _).dim.trans (add_comm ..)) (by rw [B.dim]; omega) ample
  obtain ⟨μ, band, out⟩ := ((infinite_of_mem_nhds _ band.eventually_nhds).sdiff (Set.toFinite {0, -c})).nonempty
  obtain ⟨n₁, n₂⟩ : μ ≠ 0 ∧ μ + c ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using out
  have n₃ : 1 - μ / (μ + c) ≠ 0 := by field_simp; simp [pos.ne', n₂]
  have : Tendsto (fun l => c * l / (1 - l)) (𝓝 (μ / (μ + c))) (𝓝 μ) := by
    convert ContinuousAt.tendsto (f := fun l => c * l / (1 - l)) (x := μ / (μ + c)) (by fun_prop (disch := assumption)) using 2
    rw [eq_div_iff n₃]; field_simp; ring
  refine ⟨μ / (μ + c), ?_⟩
  filter_upwards [this.eventually band, this.eventually_ne n₁, eventually_ne_nhds (sub_ne_zero.1 n₃).symm] with l ⟨θ, norm, v, hv, eigen⟩ ne one
  obtain ⟨g, g', hg, mean⟩ := waves θ norm
  obtain ⟨i, hi⟩ := ne_iff.1 hv
  have := sub_ne_zero.2 one.symm
  exact H _ l _ (eigen g hg) ne (by field_simp; ring) ⟨i, 𝒞.rep Γ (E'.lift (L.z i))⁻¹ g', by
    rw [smul_mul_assoc, map_smul, ← Colours.rep_mul, Colours.mean_rep]; exact mul_ne_zero hi mean⟩

end Sheets

end RamanujanBound.Sign
