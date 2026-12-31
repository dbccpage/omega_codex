import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.Defs
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.Gaps

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives Filter Topology

variable [Datum] {p : ℕ} [Fact p.Prime] {s : Split ℚ_[p]} {ι : Qbar →+* PadicAlgCl p} {y y' : CMPoint}

theorem exists_compact_idele (x : Special) : ∃ C : Set Addrˣ, IsCompact C ∧ ∀ t, ∃ a, x.idele (Ideles.diag a * t) ∈ C := by
  have L : 0 < Real.log (Ideles.pnorm x.prime) := Real.log_pos (mod_cast Ideles.one_lt_pnorm _)
  choose C c n using fun t : Ideles.Idele x.F => exists_compact_mem_nhds (x.idele t)
  obtain ⟨T, -, h⟩ := (Ideles.Facts.isCompact_preimage_pos (K := x.F) (isCompact_Icc (a := 0) (b := Real.log (Ideles.pnorm x.prime)))).elim_nhds_subcover
    (fun t => QuotientGroup.mk '' (x.idele ⁻¹' C t.out)) fun t _ => by
      simpa using QuotientGroup.isOpenMap_coe.image_mem_nhds (f := (QuotientGroup.mk : _ → Ideles.Class x.F)) (x.continuous_idele.continuousAt (n t.out))
  refine ⟨⋃ t ∈ T, C t.out, T.isCompact_biUnion fun _ _ => c _, fun t => ?_⟩
  obtain ⟨k, m, -⟩ := existsUnique_add_zsmul_mem_Ico L (Ideles.pos (t : Ideles.Class x.F)) 0
  obtain ⟨i, l, u, v, e⟩ := Set.mem_iUnion₂.1 (@h ((t : Ideles.Class x.F) * Ideles.primeClass x.prime ^ k) (by simpa using Set.Ico_subset_Icc_self m))
  obtain ⟨a, e : Ideles.diag a = (t * Ideles.primeIdele x.prime ^ k)⁻¹ * u⟩ := QuotientGroup.eq.1 e.symm
  have o : x.idele (Ideles.primeIdele x.prime) = 1 := Units.ext (by rw [Special.val_idele, Ideles.primeIdele, Special.proj_atFin]; simp)
  refine ⟨a, Set.mem_iUnion₂.2 ⟨i, l, ?_⟩⟩
  simpa [e, mul_comm _ t, o] using v

theorem exists_compact_weil (o : y.Ordinary ι s) : ∃ C : Set Addrˣ, IsCompact C ∧ ∀ c, ∃ γ : Gt, γ • y = y ∧
    γ.1 * (s.gl (firstGL c))⁻¹ ∈ C ∧ ∀ c, Commute γ.1 (s.gl (firstGL c)) := by
  obtain ⟨g, x, rfl, o⟩ := o
  obtain ⟨j, -, e⟩ := x.exists_padic (s := s) (h := g) fun a => x.matAt_algebraMap (s := s) g a ▸ (o a).1
  replace e (c) : s.gl (firstGL c) = MulAut.conj g.1 (x.idele (padicIdele j c)) := eq_mul_inv_of_mul_eq (e c)
  obtain ⟨C, c, h⟩ := exists_compact_idele x
  refine ⟨(g.1 * · * g.1⁻¹) '' C, c.image (by fun_prop), fun c => ?_⟩
  obtain ⟨a, m⟩ := h (padicIdele j c)⁻¹
  have k : (g * toGt (Units.map x.incl a) * g⁻¹).1 = MulAut.conj g.1 (x.idele (Ideles.diag a)) := by rw [x.idele_diag]; rfl
  refine ⟨g * toGt (Units.map x.incl a) * g⁻¹, ?_, ⟨_, m, ?_⟩, fun c => ?_⟩
  · rw [mul_smul, inv_smul_smul, mul_smul, Special.smul_point_eq_iff.2 ⟨Units.map x.incl a, by simp, rfl⟩]
  · rw [k, e]; simp [mul_assoc]
  · rw [k, e]; exact ((Commute.all _ _).map _).map _

def corner (s : Split ℚ_[p]) : Addr := s.single (Matrix.single 0 0 1)

theorem val_gl_first (c) : (s.gl (firstGL c)).1 = 1 + s.single (Matrix.single 0 0 (c.1 - 1)) := by
  rw [s.val_gl]; congr 2; ext i j
  fin_cases i <;> fin_cases j <;> simp [firstGL]

theorem corner_mul_self : corner s * corner s = corner s := by simp [corner, ← map_mul]

theorem single_mem_lattice (i : s.Integral) {c : ℚ_[p]} (h : ‖c‖ ≤ 1) : s.single (Matrix.single 0 0 c) ∈ Addr.lattice 1 :=
  (i _ _).2 fun a b => by rw [Matrix.single_apply]; split_ifs <;> simp [h]

theorem realMat_gl (i : s.Integral) (m) : realMat (s.gl m).1 = 1 := by simp only [s.val_gl, map_add, realMat_eq_zero.2 (i.single_mem_finite _), map_one, add_zero]

variable {K : Lin} [Tensor K] {𝒞 : Coords K} {P : Val K} {Z : Flow} {W : Weil Z} {σ : Action Z K} {H : Subgroup Z}

theorem Coords.HasLaw.exists_weil (law : 𝒞.HasLaw W σ) (𝒟 : W.Local p H) (i : s.Integral) (f : ∀ z ∈ H, ∀ X : K.Sub Unit, P.red (σ z X) = P.red X)
    (o : y.Ordinary 𝒟.emb s) (o' : y'.Ordinary 𝒟.emb s) : ∃ t h h' γ γ', 𝒞.IsWeil P y (corner s) t h γ ∧ 𝒞.IsWeil P y' (corner s) t h' γ' := by
  have pr : p.Prime := Fact.out
  obtain ⟨z, e⟩ := 𝒟.surjective (.mk0 p (mod_cast pr.ne_zero))
  replace e : ‖(𝒟.val z).1‖ < 1 := e ▸ Padic.norm_p_lt_one
  have z0 : 0 < Z.pos z := by rwa [𝒟.norm_val, inv_lt_one₀ (Z.exp_pos _), Flow.exp, Real.one_lt_exp_iff] at e
  let π (n : ℕ) := s.gl (firstGL (𝒟.val z ^ n))
  have key {y} (o : y.Ordinary 𝒟.emb s) {γ : ℕ → Gt} (x : ∀ n, γ n • y = y) (c : ∀ n m, Commute (γ n).1 (π m)) {φ : ℕ → ℕ} (m : StrictMono φ) {u}
      (l : Tendsto (fun n => (γ (φ n)).1 * (π (φ n))⁻¹) atTop (𝓝 u)) :
      ∃ h γ, 𝒞.IsWeil P y (corner s) (fun n => Z.pos (z.1 ^ (φ (n + n) - φ n))) h γ := by
    let k n := φ (n + n) - φ n
    let δ n := (γ (φ n))⁻¹ * γ (φ (n + n))
    have t : Tendsto k atTop atTop := tendsto_atTop_mono (fun n => Nat.le_sub_of_add_le (m.add_le_nat n n)) tendsto_id
    have x (n) : δ n • y = y := by simp only [δ, mul_smul, inv_smul_eq_iff, x]
    have l : Tendsto (fun n => (δ n).1 * (π (k n))⁻¹) atTop (𝓝 1) := by
      refine inv_mul_cancel u ▸ (l.inv.mul (l.comp (tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id))).congr fun n => ?_
      have : π (φ (n + n)) = π (k n) * π (φ n) := by simp only [π, k, ← map_mul, ← pow_add, Nat.sub_add_cancel (m.monotone (Nat.le_add_right n n))]
      rw [← (show Commute (δ n).1 (π (φ n)) from (c _ _).inv_left.mul_left (c _ _)).symm.mul_inv_cancel]
      simp [this, δ, mul_assoc]
    refine ⟨_, δ, ⟨l, fun a ε q => (l.eventually (law a ε q)).mono fun n h u => ?_⟩, ?_, x, fun n => ?_, ?_⟩
    · have v := (𝒟.moves o (z ^ k n)).mul (show W.Moves (1, (δ n).1) y y by simpa only [x] using Weil.moves_one (W := W) (δ n) y).inv
      rw [← f _ (z ^ k n).2]
      exact le_trans (P.dist_red_le _ _) (by simpa using h (z.1 ^ k n) y y (by simpa [Weil.Local.pair, π] using v) u)
    · simpa using (tendsto_natCast_atTop_atTop.comp t).atTop_mul_const z0
    · simp only [π, ← map_inv s.gl, Units.val_mul, map_mul, realMat_gl i, mul_one]
    · have c : Continuous fun c : ℚ_[p] => 1 + s.single ((c - 1) • Matrix.single 0 0 1) := continuous_const.add (s.continuous_single.comp (by fun_prop))
      convert ((Units.continuous_val.tendsto _).comp l).mul ((c.tendsto _).comp ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one e).comp t)) using 2 with n
      · simp only [Function.comp, Matrix.smul_single, smul_eq_mul, mul_one, ← Units.val_pow_eq_pow_val, ← val_gl_first, π, Units.val_mul, Units.inv_mul_cancel_right]
      · simp only [corner, Units.val_one, one_mul, zero_sub, neg_one_smul, map_neg, ← sub_eq_add_neg]
  obtain ⟨C, c, h⟩ := exists_compact_weil o
  obtain ⟨C', c', h'⟩ := exists_compact_weil o'
  choose γ x m k using fun n : ℕ => h (𝒟.val z ^ n)
  choose γ' x' m' k' using fun n : ℕ => h' (𝒟.val z ^ n)
  obtain ⟨u, -, φ, mono, l⟩ := (c.prod c').tendsto_subseq fun n => Set.mk_mem_prod (m n) (m' n)
  obtain ⟨_, _, a⟩ := key o x (fun n _ => k n _) mono l.fst_nhds
  obtain ⟨_, _, b⟩ := key o' x' (fun n _ => k' n _) mono l.snd_nhds
  exact ⟨_, _, _, _, _, a, b⟩

end SteinbergRankThree.Separation
