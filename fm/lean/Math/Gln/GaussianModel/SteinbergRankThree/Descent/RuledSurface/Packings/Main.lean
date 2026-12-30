import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.GenericPoints.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.Nagata.Main

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology Finset

theorem exists_tails {c : ℝ} (p : 0 < c) : ∃ T : ℕ → ℝ, T 0 = 1 ∧ Antitone T ∧ Tendsto T atTop (𝓝 0) ∧ ∀ n, 0 < T n ∧ T n - T (n + 1) ≤ (c * T n) ^ 2 := by
  refine ⟨fun n => (1 + c ^ 2 * n)⁻¹, by simp, fun _ _ _ => by dsimp; gcongr,
    (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))).inv_tendsto_atTop, fun n => ⟨by positivity, ?_⟩⟩
  push_cast; field_simp; nlinarith [pow_pos p 4]

theorem exists_thicknesses {a C : ℝ} (a0 : 0 < a) (C0 : 0 ≤ C) : ∃ t : Fin 2 → ℕ → ℝ, (∀ n, t 0 n = 0 ∨ t 1 n = 0) ∧
    ∀ i, 0 ≤ t i ∧ HasSum (t i · ^ 2 * a) 1 ∧ ∀ n, ∑ j ∈ range n, t i j ^ 2 * a + 8 * (C * t i n) < 1 := by
  obtain ⟨c, c0, small⟩ := exists_pos_mul_lt (Real.sqrt_pos.2 a0) (8 * C)
  obtain ⟨T, one, anti, zero, h⟩ := exists_tails c0
  refine ⟨fun i n => √(T ((n + i) / 2) - T ((n + 1 + i) / 2)) / √a, fun n => ?_, fun i => ?_⟩
  · obtain e | e : (n + 1) / 2 = n / 2 ∨ (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
    exacts [.inl (by simp [e]), .inr (by simp only [Fin.val_one, e]; simp)]
  have sum (n) : ∑ j ∈ range n, (√(T ((j + i) / 2) - T ((j + 1 + i) / 2)) / √a) ^ 2 * a = 1 - T ((n + i) / 2) := by
    rw [sum_congr rfl fun j _ => by rw [div_pow, Real.sq_sqrt a0.le, Real.sq_sqrt (sub_nonneg.2 (anti (by omega))), div_mul_cancel₀ _ a0.ne'],
      sum_range_sub' fun j => T ((j + i) / 2), show (0 + i.1) / 2 = 0 by omega, one]
  refine ⟨fun n => by dsimp; positivity, (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).2 ?_, fun n => ?_⟩
  · simpa [sum] using (zero.comp ((Nat.tendsto_div_const_atTop two_ne_zero).comp (tendsto_add_atTop_nat i))).const_sub 1
  obtain ⟨pos, step⟩ := h ((n + i) / 2)
  dsimp only
  grw [sum, ← anti (show (n + 1 + i) / 2 ≤ (n + i) / 2 + 1 by omega), step, Real.sqrt_sq (by positivity)]
  field_simp; nlinarith

theorem summable_of_dot {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [LorentzAxis E] {h : E} [Fact (Timelike h)]
    {e : ℕ → E} {t : ℕ → ℝ} {a : ℝ} (a0 : 0 < a) (he : ∀ n, h ⬝ e n = 0) (ee : ∀ m n, e m ⬝ e n = if m = n then -a else 0) (s : Summable (t · ^ 2 * a)) :
    Summable fun n => t n • e n := by
  have r := Real.sqrt_pos.2 a0
  have o : Orthonormal ℝ fun n => (√a)⁻¹ • Prim.proj h (e n) := orthonormal_iff_ite.2 fun m n => by
    simp only [Prim.inner_eq, map_smul, Prim.val_proj, he, zero_div, zero_smul, sub_zero, smul_dot, dot_smul, ee]
    split_ifs <;> [(field_simp; exact (Real.sq_sqrt a0.le).symm); simp]
  simpa [Prim.val_proj, he, smul_smul, r.ne', Function.comp_def] using
    ((o.orthogonalFamily.summable_iff_norm_sq_summable (t · * √a)).2 (by simpa [mul_pow, a0.le] using s)).mapL Prim.val

namespace Base
open Surface.Var
variable {G : HaarGroup} {A B : Base G}

theorem Flow.Fixes.scales_cell {Φ : B.Flow} {x} {ζ : Profile G} (h : Φ.Fixes x) (small : tsupport ζ ⊆ interior B.S.nhd) : Φ.Scales (B.v.cell x ζ) :=
  fun s => (Φ.fn s).cl_cell h.rational small (Scaling.exp_app s) h.rational small fun T m => ⟨_, (Φ.hom s).mem m, (Φ.hom s).width_eq m, fun ψ =>
    ⟨Map.ofHom_K _ _ m ψ, (Map.ofHom_const _ _ (h.rational T m ψ)).trans (by rw [h.map_K s m, Scaling.exp_app])⟩⟩

theorem Flow.nonempty_packings (Φ : B.Flow) {F : B.S.Ground} [F.Pointed] {z} (l : F.GroundLe B.v.toGround) (f : F.frames = B.v.frames) (i : F.Independent z)
    (fix : ∀ n, Φ.Fixes (z n)) : Nonempty B.Packings := by
  obtain ⟨ζ, ne, -, s⟩ := B.v.tower.exists_cell
  have r (n) := (fix n).rational
  have a0 := Divisor.area_pos.2 ne
  obtain ⟨ee, C, C0, nef⟩ := nagata s l f i r
  have he (n) := H_dot_cell (r n) s
  obtain ⟨t, apart, h⟩ := exists_thicknesses a0 C0
  choose t0 full thin using h
  choose D sum using fun i => summable_of_dot a0 he ee (full i).summable
  have dot (a i) : HasSum (fun n => t i n * (a ⬝ B.v.cell (z n) ζ)) (a ⬝ D i) := by simp only [← dot_smul]; exact (sum i).mapL (form a)
  have HD (i) : B.H ⬝ D i = 0 := (dot _ i).unique (by simp [he])
  have DD (i j) : HasSum (fun n => -(t j n * t i n * ζ.area)) (D i ⬝ D j) := (dot _ j).congr_fun fun n => by
    rw [dot_comm, (dot _ i).unique (hasSum_single n fun m h => by simp [ee, h.symm])]; simp [ee, mul_assoc]
  have mass (i n) : 0 ≤ ∑ j ∈ range n, t i j ^ 2 * ζ.area := by positivity
  have Ct (i n) := mul_nonneg C0 (t0 i n)
  have limit {t : ℕ → ℝ} {D} {w : ℝ} (s : HasSum (fun n => t n • B.v.cell (z n) ζ) D) (p h) : Nef (w • B.H - D) :=
    isClosed_nef.mem_of_tendsto (s.tendsto_sum_nat.const_sub _) (.of_forall (nef t w p h))
  refine ⟨Φ, F, l, f, z, i, fix, ζ, ne, s, _, fun n => isCellClass (r n) s, fun n => cell_nonneg (r n) s, he, ee, t, t0, apart, full, (B.H - D ·),
    fun i => by simpa using sum i, fun i => ⟨?_, ?_, by simp [HD], ?_, fun u => ?_⟩, ?_, 1 / 4, by simp, ?_⟩
  · simpa using limit (w := 1) (sum i) (t0 i) fun n => by nlinarith [thin i n, Ct i n, Real.sq_sqrt (mass i n), sq_nonneg (√(∑ j ∈ range n, t i j ^ 2 * ζ.area) - 1)]
  · simp [dot_comm (D i) B.H, HD, (DD i i).unique (by simpa only [sq] using (full i).neg)]
  · refine sub_le_self _ (ge_of_tendsto' (sum i).tendsto_sum_nat fun n => sum_nonneg fun j _ => smul_nonneg (t0 i j) (cell_nonneg (r j) s))
  · rw [map_sub, smul_sub, ((sum i).mapL (Φ.cl u)).unique (((sum i).const_smul (Real.exp u)).congr_fun fun n => by
      rw [map_smul, (fix n).scales_cell s u, smul_comm])]
    exact congrArg (· - _) ((Φ.fn u).cl_H _)
  · simp [dot_comm (D 0) B.H, HD, (DD 0 1).unique (hasSum_zero.congr_fun fun n => by obtain e | e := apart n <;> simp [e])]
  convert limit (w := 7 / 4) (t := t 0 + t 1) (by simpa only [Pi.add_apply, add_smul] using (sum 0).add (sum 1)) (add_nonneg (t0 0) (t0 1))
    fun n => ?_ using 1
  · module
  have : √(∑ j ∈ range n, (t 0 + t 1) j ^ 2 * ζ.area) ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [sum_congr rfl fun j _ => show _ = t 0 j ^ 2 * ζ.area + t 1 j ^ 2 * ζ.area by obtain e | e := apart j <;> simp [e], sum_add_distrib]
    linarith [thin 0 n, thin 1 n, Ct 0 n, Ct 1 n]⟩
  rw [Pi.add_apply (t 0) (t 1) n]
  linarith [thin 0 n, thin 1 n, mass 0 n, mass 1 n]

theorem Flow.Pointed.exists_packings {Φ : A.Flow} (h : Φ.Pointed) : ∃ (I : Type) (𝒰 : Ultrafilter I) (B : A.Over),
    Unbounded (𝒰 : Filter I) ∧ (∃ (f : B.Hom (A.self.upow 𝒰)) (g : _), f.comp g = (A.self.upow 𝒰).id) ∧ Nonempty B.Packings :=
  let ⟨I, 𝒰, B, u, j, Ψ, _, _, _, l, f, i, x⟩ := h.exists_points; ⟨I, 𝒰, B, u, j, Ψ.nonempty_packings l f i x⟩

end Base
end SteinbergRankThree.Descent
