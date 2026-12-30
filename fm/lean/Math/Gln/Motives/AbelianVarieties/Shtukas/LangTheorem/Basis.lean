import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.Vectors

noncomputable section
set_option linter.unusedSectionVars false
namespace ShtukaTheory.Lang
open Filter Function Fibre Finset Module

variable {I : Index} {S : I → System} {φ : Fibre I S} {R M Q κ : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q] [Fintype κ] {n t : I → ℕ} {ν T T' : ℝ}
  {Y : ∀ i, (S i).Boxes R M} {g : I → M →ₗ[R] Q} {x : κ → I → M} {τ : κ → ℝ}

theorem exists_inverse {k n m : ℕ} (A : End R (Fin k → R)) (ne : m ≠ 0) (dvd : (Adic.L R * m : R) ∣ (Adic.L R : R) ^ n)
    (h : ∀ y, m • y ∈ (Res.map n A).range) : ∃ C : End R (Fin k → R), A * C = m ∧ C * A = m := by
  obtain ⟨w, hw⟩ := dvd
  have le : LinearMap.range (m : End R (Fin k → R)) ≤ LinearMap.range A := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := .span {(Adic.L R : R)}) (Submodule.fg_range _)
      (have := Adic.complete (R := R); IsAdicComplete.le_jacobson_bot _) ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, e⟩ := h (Res.mk R n y)
    obtain ⟨z, rfl⟩ := Res.mk_surjective z
    obtain ⟨u, e⟩ := (Res.mk_eq_mk (x := m • y) (x' := A z)).1 e.symm
    refine Submodule.mem_sup.2 ⟨_, ⟨z, rfl⟩, _, Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) ⟨w • u, rfl⟩, ?_⟩
    simp only [End.natCast_apply, ← Nat.cast_smul_eq_nsmul R, hw] at e ⊢
    linear_combination (norm := module) e
  choose c hc using fun j => le ⟨Pi.basisFun R (Fin k) j, rfl⟩
  have e : A * (Pi.basisFun R (Fin k)).constr R c = m := (Pi.basisFun R (Fin k)).ext fun j => by
    rw [End.mul_apply, Basis.constr_basis, hc]
  generalize (Pi.basisFun R (Fin k)).constr R c = C at e
  let f := LinearMap.toMatrixAlgEquiv' (R := R) (n := Fin k)
  have reg : IsLeftRegular ((f C).det * (f A).det) := by
    rw [mul_comm, ← Matrix.det_mul, ← map_mul, e, map_natCast, ← Matrix.diagonal_natCast, Matrix.det_diagonal]
    exact (IsRegular.prod fun _ _ => Adic.isRegular_natCast ne).left
  refine ⟨C, e, f.injective ((Matrix.isRegular_of_isLeftRegular_det reg.of_mul).left ?_)⟩
  simp only [← map_mul, ← mul_assoc, e, Nat.cast_comm]

variable [StateTheory] [ElementFunctorNoiseTheory] [Module.Free R M] [Module.Finite R M] [Module.Free R Q] [Module.Finite R Q]

variable (φ Y g) in
def nearPart (n : I → ℕ) (T : ℝ) : AddSubgroup (φ.Hat R M) :=
  φ.ball Y T ⊓ .comap (φ.proj n) ((φ.ball Y T).map (φ.proj n) ⊓ (φ.hom fun i => Res.map (n i) (g i)).ker)

theorem mem_nearPart {y} : y ∈ nearPart φ Y g n T ↔ y ∈ φ.ball Y T ∧ φ.proj n (φ.act g y) = 0 := by
  rw [proj_act]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨y, h.1, rfl⟩, h.2⟩⟩

variable (l : φ.IsLattice Y)
include l

theorem inside_nearPart (hn : I.Modulus n) : φ.Inside Y (nearPart φ Y g n T) :=
  (l.inside T).inf_proj hn (((l.inside T).proj n hn).inf_ker _)

theorem hdim_nearPart_eq_dim_partMod (hn : I.PowSize R n ν) (le : t ≤ n) (ht : I.PowSize R t T) :
    φ.hdim (nearPart φ Y g n T) = dim (φ.partMod Y g n t) := by
  rw [← (inside_nearPart l hn.modulus).dim_proj hn (inf_le_left.trans (l.balls.mono (ht.pow_le hn le))), partMod,
    ← l.balls.map_proj hn.modulus le ht]
  refine congrArg dim ((AddSubgroup.map_le_iff_le_comap.2 inf_le_right).antisymm fun _ h => ?_)
  obtain ⟨y, m, rfl⟩ := h.1
  exact ⟨y, ⟨m, h⟩, rfl⟩

theorem rk_add_dim (hn : I.Modulus n) (le : t ≤ n) (ht : I.PowSize R t T) :
    φ.rk (fun i => Y i (n i) (t i)) (fun i => Res.map (n i) (g i)) + dim (φ.partMod Y g n t) = finrank R M * T := by
  rw [← (l.state hn le).dim_map_N, (l.state hn le).def_N.dim_map, l.dim_N hn le ht]

section
variable (ind : I.Independent R x) (v : ∀ j, φ.Vec Y (x j) (τ j)) (z : ∀ j, ∀ᶠ i in I.𝒰, g i (x j i) = 0)
include v z

theorem spanned_le_nearPart : spanned φ R x (T - τ ·) ≤ nearPart φ Y g n T := fun y m =>
  have h := spanned_le (T := T) l v z (by simp) m
  mem_nearPart.2 ⟨h.1, by rw [AddMonoidHom.mem_ker.1 h.2, map_zero]⟩

include ind

theorem volume_le (lt : ∀ j, τ j ≤ T) (hn : I.PowSize R n ν) (le : t ≤ n) (ht : I.PowSize R t T) :
    ∑ j, (T - τ j) ≤ dim (φ.partMod Y g n t) := by
  rw [← hdim_nearPart_eq_dim_partMod l hn le ht, ← hdim_spanned_eq_sum l v ind fun j => sub_nonneg.2 (lt j)]
  exact (inside_spanned l v _).hatDimension_mono (inside_nearPart l hn.modulus) (spanned_le_nearPart l v z)

theorem spans_of_le (lt : ∀ j, τ j ≤ T) (hn : I.Modulus n) (h : φ.hdim (nearPart φ Y g n T) ≤ ∑ j, (T - τ j)) :
    φ.Spans Y g x τ T := by
  have β := isLattice_β (φ := φ) R
  have e := (inside_spanned l v _).eq_of_le_of_hdim_le (inside_nearPart l hn) (spanned_le_nearPart l v z)
    (h.trans (hdim_spanned_eq_sum l v ind fun j => sub_nonneg.2 (lt j)).ge)
  refine ⟨z, v, ind, fun {T' y} le m k => ?_, direct_of_independent l ind v, n, hn, fun y m k =>
    (spanned_le (T := T) l v z (by simp) (e.ge (mem_nearPart.2 ⟨m, k⟩))).2⟩
  obtain ⟨t, ht⟩ := I.exists_powSize R (sub_nonneg.2 le)
  have s := ht.intSize_pow
  generalize (fun i => (Adic.L R : ℤ) ^ t i) = u at s
  obtain ⟨c, hc, ec⟩ := mem_sup_map.1 (e.ge (mem_nearPart.2 ⟨l.mem_of_le m le, by simp [k]⟩))
  obtain ⟨c', hc', ec'⟩ := mem_sup_map.1 (e.ge (mem_nearPart.2
    ⟨l.mem_of_le (l.smul_mem s.int_sizeLE m) (by simp), by simp [act_smul, k]⟩))
  obtain ⟨a, ha⟩ := Finite.exists_le fun j => T - τ j + (T - T')
  have := direct_of_independent (c := fun j => u • c j - c' j) l ind v
    (fun j => sub_mem (β.mem_of_le (β.smul_mem s.int_sizeLE (hc j)) (ha j)) (β.mem_of_le (hc' j) (by linarith [ha j])))
    (by simp only [map_sub, sum_sub_distrib, act_smul, ← smul_sum, ec, ec', sub_self])
  exact ⟨c, fun j => β.balls.cancel s (hc j) (sub_eq_zero.1 (congrFun this j) ▸ β.mem_of_le (hc' j) (by linarith)), ec⟩

end

omit l in
theorem _root_.ShtukaTheory.Fibre.Spans.mono (h : φ.Spans Y g x τ T) (le : T' ≤ T) (l : φ.IsLattice Y) : φ.Spans Y g x τ T' :=
  ⟨h.mem, h.vec, h.independent, fun k => h.span (k.trans le), h.direct,
    h.stable.imp fun _ k => ⟨k.1, fun y m => k.2 y (l.mem_of_le m le)⟩⟩

theorem size_nonneg (ind : I.Independent R x) (v : ∀ j, φ.Vec Y (x j) (τ j)) (j) : 0 ≤ τ j := by
  classical
  refine le_of_not_gt fun lt => ?_
  simpa using (ind (fun k _ => (Pi.single j 1 : κ → ℤ) k) (fun _ => .const _)
    (((v j).null l lt).of_eq fun i => by rw [sum_eq_single j] <;> simp +contextual) j).exists

variable (onto : ∀ᶠ i in I.𝒰, Surjective (g i)) {k : ℕ} {x : Fin k → I → M} {τ : Fin k → ℝ} (h : φ.Spans Y g x τ T)
  (rank : k + finrank R Q = finrank R M)
include onto h rank

theorem spans_all (lt : ∀ j, τ j ≤ T) (T') : φ.Spans Y g x τ T' := by
  obtain le | le := le_total T' T
  · exact h.mono le l
  obtain ⟨k', hk, f, π, hf⟩ := exists_ker onto
  obtain rfl : k' = k := by omega
  obtain ⟨n, hn, st⟩ := h.stable
  obtain ⟨t, ht⟩ := I.exists_powSize R (sub_nonneg.2 le)
  have hm := hn.add ht.modulus
  refine spans_of_le l h.independent h.vec h.mem (fun j => (lt j).trans le) hm <|
    (growth_mod (inside_nearPart l hm) (inside_spanned l h.vec (T - τ ·)) f ht inf_le_left (fun w m => ?_) fun z hz m => ?_).trans ?_
  · refine hom_exact (g := fun i => Res.map (t i) (g i)) ((hf.and onto).mono fun i ⟨hf, su⟩ => Res.mk_surjective.forall.2 fun y e => ?_)
      ((proj_act ..).symm.trans (proj_eq_zero_of_le hm (fun i => Nat.le_add_left ..) (mem_nearPart.1 m).2))
    obtain ⟨u, e⟩ := Res.mk_eq_zero.1 e
    obtain ⟨u, rfl⟩ := su u
    refine ⟨Res.mk R _ (π i (y - (Adic.L R : R) ^ t i • u)), ?_⟩
    rw [Res.map_mk, hf _ (by rw [map_sub, map_smul, e]; exact sub_self _)]
    exact Res.mk_eq_mk.2 ⟨-u, by simp⟩
  · rw [sub_sub_cancel] at hz
    refine mem_sup_map.2 (h.span le_rfl hz (st z hz ?_))
    have e := (mem_nearPart.1 m).2
    rw [act_smul, Fibre.smul_def, proj_act] at e
    rw [← down_proj hm (n' := n) fun i => Nat.le_add_right ..]
    refine hom_eq_zero_of_ker (.of_forall fun i => Res.mk_surjective.forall.2 fun y e => ?_) e
    rw [Res.down_mk (Nat.le_add_right ..), Submodule.Quotient.mk_eq_zero]
    rw [Res.map_mk, Submodule.Quotient.mk_eq_zero, LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul R] at e
    simpa [pow_smul_mem_mults] using e
  · rw [hdim_spanned_eq_sum l h.vec h.independent fun j => sub_nonneg.2 (lt j)]
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, finrank_fin_fun]
    linarith

theorem inverse : ∃ (m : I → ℤ) (a : ℝ) (c : Fin k → I → M →ₗ[R] R), I.IntSize m a ∧ a ≤ ∑ j, τ j ∧ ∀ᶠ i in I.𝒰,
    (∀ y, g i y = 0 → ∑ j, c j i y • x j i = m i • y) ∧ ∀ j, c j i (x j i) = m i ∧ ∀ k ≠ j, c j i (x k i) = 0 := by
  obtain ⟨k', hk, f, π, hf⟩ := exists_ker onto
  obtain rfl : k = k' := by omega
  obtain ⟨n, ν, hn, big, lτ⟩ := I.exists_large R
    ((eventually_gt_atTop (Adic.L R * ∑ j, τ j)).and (eventually_all.2 fun j => eventually_ge_atTop (τ j)))
  let A i : End R (Fin k → R) := π i ∘ₗ Fintype.linearCombination R (x · i)
  have As (i) (j) : A i (Pi.single j 1) = π i (x j i) := by simp [A]
  have β := isLattice_β (φ := φ) R
  have sm := hn.modulus.sample_res R (Fin k → R)
  have w : φ.State _ := state_whole sm zero_le_one
  have le : ∑ j, (ν - τ j) ≤ φ.rk (fun i => (S i).whole _ (-1)) fun i => Res.map (n i) (A i) := by
    rw [← hdim_spanned_eq_sum l h.vec h.independent fun j => sub_nonneg.2 (lτ j), ← w.dim_map_N,
      ← (inside_spanned l h.vec _).dim_proj hn ((spanned_le l h.vec h.mem (by simp)).trans inf_le_left)]
    refine le_trans (((inside_spanned l h.vec _).proj n hn.modulus).dim_mono ((w.def_N.map _).map _) ?_)
      ((w.def_N.map _).dim_map_le fun i => Res.map (n i) (f i))
    refine AddSubgroup.map_le_iff_le_comap.2 (Finset.sup_le fun j _ => ?_)
    rintro _ ⟨c, hc, rfl⟩
    have b := β.box n n hn.modulus le_rfl
    refine ⟨_, ⟨φ.proj n (times φ R (fun _ => Pi.single j 1) c), ?_, rfl⟩, ?_⟩
    · rw [SetLike.mem_coe, proj_act]
      exact (b.mor_iff w).1 ((whole_mor le_rfl (ray R n fun _ => (Pi.single j 1 : Fin k → R))).comp
        b.mor_whole b.toState (state_whole b.sample zero_le_one) w) _
        (proj_mem_N β hn.modulus le_rfl hn (β.mem_of_le hc (sub_le_self _ (size_nonneg l h.independent h.vec j))))
    · rw [← proj_act, ← proj_act, act_times, act_times, times_congr (z := x j)]
      exact Index.Null.zero.congr ((hf.and (h.mem j)).mono fun i h => by rw [As, h.1 _ h.2, sub_self])
  let m i := (Res.map (n i) (A i)).range.index
  have ne (i) : m i ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  obtain ⟨a, -, ha⟩ := (sm.of_surjective _ fun i => QuotientAddGroup.mk_surjective (s := (Res.map (n i) (A i)).range)).exists_hasSize
  change I.HasSize (fun i => (m i : ℝ)) a at ha
  rw [rk_whole sm, Index.lim_eq (((hn.card_res (Fin k → R)).div ha).cast (fun i => by
    rw [div_eq_iff (Nat.cast_ne_zero.2 (ne i)), ← Nat.cast_mul, AddSubgroup.index_ker, AddSubgroup.card_mul_index]) rfl).tendsto] at le
  have la : a ≤ ∑ j, τ j := by
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, finrank_fin_fun] at le; linarith
  have s : I.IntSize (fun i => m i) a := by simpa [Index.IntSize] using ha
  obtain ⟨e, μ, he, lμ, dvd⟩ := s.exists_dvd_pow R
  obtain ⟨C, hC⟩ := I.skolem <| (dvd.and (he.lt hn (lμ.trans_lt (big.trans_le' (by gcongr))))).mono fun i h =>
    exists_inverse (n := n i) (A i) (ne i) ((mul_dvd_mul_left _ (by simpa using h.1)).trans
      (pow_succ' (Adic.L R : R) _ ▸ pow_dvd_pow _ ((pow_lt_pow_iff_right₀ (Adic.one_lt_real R)).1 h.2))) (AddSubgroup.nsmul_index_mem _)
  refine ⟨_, a, fun j i => .proj j ∘ₗ C i ∘ₗ π i, s, la, ?_⟩
  filter_upwards [hC, hf, eventually_all.2 h.mem] with i ⟨AC, CA⟩ hf z
  have this (j) : C i (π i (x j i)) = m i • Pi.single j 1 := by rw [← As, ← End.mul_apply, CA]; rfl
  refine ⟨fun y e => ?_, fun j => ⟨by simp [this], fun k ne => by simp [this, ne.symm]⟩⟩
  have := congr(f i ($AC (π i y)))
  rwa [End.natCast_apply, map_nsmul, hf y e, End.mul_apply, LinearMap.comp_apply, Fintype.linearCombination_apply,
    hf _ (by simp [z]), ← natCast_zsmul] at this

theorem isBasis (lt : ∀ j, τ j ≤ T) : φ.IsBasis Y g x τ := by
  refine ⟨spans_all l onto h rank lt, inverse l onto h rank, fun {y a} z v => ?_⟩
  have β := isLattice_β (φ := φ) R
  obtain ⟨m, b, c, s, -, hc⟩ := inverse l onto h rank
  choose! C mem sum using fun w (hw : w ∈ unitBall φ R 1) =>
    (spans_all l onto h rank lt _).span le_rfl (Bdd.mem v β l hw) ((act_times ..).trans (times_zero z w))
  have int (u : I → ℤ) (w) : times φ R (fun i => (u i : R)) w = u • w := act_ext (by simp [mul_comm]) w
  have coord (j) (w) (hw : w ∈ unitBall φ R 1) : times φ R (fun i => c j i (y i)) w = m • C w j := by
    rw [← act_times, ← sum w hw, map_sum, sum_eq_single j, act_times, ← int]
    · exact congr($(times_congr (Index.Null.zero.congr (hc.mono fun i h => by rw [(h.2 j).1, sub_self]))) _)
    · exact fun k _ ne => (act_times ..).trans (times_zero (Index.Null.zero.congr (hc.mono fun i h => ((h.2 j).2 k ne).symm)) _)
    · simp
  have this (j) : ∃ d u : I → ℤ, (∀ i, 0 < d i) ∧ I.Negligible (fun i => d i) ∧ I.SizeLE (fun i => u i) (a - τ j) ∧
      ∀ w ∈ unitBall φ R 1, d • C w j = u • w := by
    obtain ⟨e, G, he, bd, eq⟩ := β.exists_bdd_of_div (a := a - τ j) β s one_pos fun w hw =>
      ⟨_, β.mem_of_le (mem w hw j) (by linarith), coord j w hw⟩
    obtain ⟨d, u, pos, sd, su, null⟩ := ElementFunctorNoiseTheory.fraction (x := fun i => G i 1)
      (bd.cast (fun i r => by simpa using (G i).map_smul r 1) le_rfl)
    refine ⟨d * fun i => (Adic.L R : ℤ) ^ e i, u, fun i => mul_pos (pos i) (by simp [Adic.L_pos]),
      by simpa using (sd.int_mul he.intSize_pow).int_sizeLE, su, fun w hw => ?_⟩
    have : (fun i => (Adic.L R : ℤ) ^ e i) • C w j = φ.act G w := smul_injective s <| by
      dsimp only
      rw [smul_comm m, ← coord j w hw, ← act_zsmul, ← act_zsmul, act_congr eq]
    rw [mul_smul, this, ← int u, ← times_congr null, ← act_zsmul]
    exact act_ext (fun i r => by simpa [mul_left_comm r] using congr(d i * $((G i).map_smul r 1))) w
  choose d u pos sd su eq using this
  have neg (s : Finset (Fin k)) : I.Negligible fun i => (∏ j ∈ s, d j) i := by
    simpa using Index.SizeLE.prod (s := s) fun j _ => sd j
  have p (i) : 0 < (∏ j, d j) i := by simpa using prod_pos fun j _ => pos j i
  refine ⟨∏ j, d j, fun j => (∏ k ∈ univ.erase j, d k) * u j, p, (neg _).intSize (.of_forall fun i => (p i).ne'),
    fun j => by simpa using (su j).negligible_mul (neg (univ.erase j)), ?_⟩
  refine ((β.balls.null (f := fun i => (∏ j, d j) i • .toSpanSingleton R M (y i) -
    .toSpanSingleton R M (∑ j, ((∏ k ∈ univ.erase j, d k) * u j) i • x j i)) one_pos fun w hw => ?_).apply fun _ => 1).of_eq
    fun i => by simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.toSpanSingleton_apply_one]
  rw [act_sub, act_zsmul, ← sum w hw, sub_eq_zero, smul_sum]
  refine .trans (sum_congr rfl fun j m => ?_) (times_sum _ x w).symm
  rw [mul_smul, ← eq j w hw, ← mul_smul, prod_erase_mul _ _ m, act_smul]

end ShtukaTheory.Lang
