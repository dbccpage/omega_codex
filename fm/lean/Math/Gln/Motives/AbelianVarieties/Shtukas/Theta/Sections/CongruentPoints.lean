import Gln.Motives.AbelianVarieties.Shtukas.Theta.Sections.DependenceOnConditions
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Theta.Sections
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Finset PadicInt

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {n q : ℕ} {θ η : ℝ}

theorem nonempty_cosets (h : 2 ≤ Fintype.card ι) : Nonempty (Cosets ℓ ι) := by
  obtain ⟨a, b, ab⟩ := Fintype.exists_pair_of_one_lt_card h
  refine ⟨fun j => j.elim (Pi.single a 1 + Pi.single b 1) fun k => Pi.single k 1, ?_, ?_⟩
  · rintro (_ | k) e
    · simpa [ab] using congrFun e a
    · simpa using congrFun e k
  · refine (affineIndependent_iff_of_fintype ..).2 fun w s e => ?_
    rw [weightedVSub_eq_linear_combination _ s, Fintype.sum_option] at e
    have c (k) : w (some k) = -(w none * ((if k = a then 1 else 0) + if k = b then 1 else 0)) := by
      have := congrFun e k
      simp only [Option.elim, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.single_apply, smul_eq_mul] at this
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, Pi.zero_apply] at this
      linear_combination this
    have z : w none = 0 := by
      simp only [Fintype.sum_option, c, sum_neg_distrib, ← mul_sum, sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at s
      linear_combination -s
    rintro (_ | k) <;> simp [c, z]

def onVec {R : Type} [CommRing R] (f : ℤ_[ℓ] →+* R) (B : GL ι ℤ_[ℓ]) : (ι → R) ≃ₗ[R] ι → R :=
  (Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map f B)).toLinearEquiv

theorem onVec_apply {R : Type} [CommRing R] (f : ℤ_[ℓ] →+* R) (B : GL ι ℤ_[ℓ]) (a k) :
    onVec f B a k = ∑ i, f (B.val k i) * a i := rfl

def pull (B : GL ι ℤ_[ℓ]) (m : Cosets ℓ ι) : Cosets ℓ ι where
  a j := (onVec toZMod B).symm (m.a j)
  ne j := by simpa using m.ne j
  indep := m.indep.map' (onVec toZMod B).symm.toAffineMap (onVec toZMod B).symm.injective

theorem dvd_sub_val (B : GL ι ℤ_[ℓ]) (a : Tors ℓ ι n) (k) :
    (ℓ : ℤ_[ℓ]) ^ n ∣ ((onVec (toZModPow n) B a k).val : ℤ_[ℓ]) - ∑ i, B.val k i * (a i).val := by
  rw [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker]
  simp only [map_sub, map_sum, map_mul, map_natCast, ZMod.natCast_zmod_val, onVec_apply, sub_self]

theorem cls_onVec (hn : n ≠ 0) (B : GL ι ℤ_[ℓ]) (a : Tors ℓ ι n) : cls (onVec (toZModPow n) B a) = onVec toZMod B (cls a) := by
  ext k
  have := map_dvd toZMod (dvd_sub_val B a k)
  simp only [map_sub, map_sum, map_mul, map_natCast, map_pow, ZMod.natCast_self, zero_pow hn, zero_dvd_iff, sub_eq_zero] at this
  exact this

variable {W : HeightedPlaceSystem} {I : Index} {Y : Coeff W I ℓ} {i : I}

theorem pow_smul_eq (x : Y.V i) : (ℓ : ℤ_[ℓ]) ^ Y.n i • x = 0 := by
  obtain ⟨r, h⟩ := Y.coords
  obtain ⟨e, -⟩ := h i
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact e.injective (by ext k; rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self]; simp)

variable (Y i) in
def onBig (B : GL ι ℤ_[ℓ]) : Y.Big ι i ≃ Y.Big ι i := (Equiv.refl _).prodCongr (actEquiv _ B).toEquiv

theorem γ_onBig (B : GL ι ℤ_[ℓ]) (a : Tors ℓ ι (Y.n i)) :
    (γ (Y.V i) a).trans (onBig Y i B) = (onBig Y i B).trans (γ (Y.V i) (onVec (toZModPow (Y.n i)) B a)) := by
  refine Equiv.ext fun ⟨x, y⟩ => Prod.ext rfl (funext fun k => ?_)
  change ∑ j, B.val k j • (y j + (a j).val • x) = ∑ j, B.val k j • y j + (onVec (toZModPow (Y.n i)) B a k).val • x
  obtain ⟨c, e⟩ := dvd_sub_val B a k
  simp only [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], sub_eq_iff_eq_add.1 e, add_smul, mul_smul, pow_smul_eq, zero_add, sum_smul,
    smul_add, sum_add_distrib]

variable {m : Cosets ℓ ι} {S : ℕ → W.L (Y.V i)} {P : W.L (Y.Big ι i)}

theorem map_cond (hn : Y.n i ≠ 0) (B : GL ι ℤ_[ℓ]) (a : Tors ℓ ι (Y.n i)) (j) :
    W.map (onBig Y i B) (cond W (pull B m) q θ η S P a j) =
      cond W m q θ η S (W.map (onBig Y i B) P) (onVec (toZModPow (Y.n i)) B a) j := by
  rw [cond, cond, ← W.map_trans, γ_onBig, W.map_trans]
  simp only [cls_onVec hn, pull, LinearEquiv.eq_symm_apply, LinearEquiv.map_eq_zero_iff]
  have t (e : Y.Big ι i ≃ Y.Big ι i) : W.map e ⊤ = ⊤ ∧ W.map e ⊥ = ⊥ := ⟨(W.mapM e).top, (W.mapM e).bot⟩
  split_ifs <;> try simp only [t]
  rw [onBig, W.map_inl, W.map_refl]

variable (ι) in
def diag (g : Y.V i ≃+ Y.V i) : Y.Big ι i ≃ Y.Big ι i := g.toEquiv.prodCongr (.piCongrRight fun _ => g.toEquiv)

theorem normalisedSectionRank_le_map_diag (T : Y.Setup ι) (hq : 0 < q) (g : Y.V i ≃+ Y.V i) :
    normalisedSectionRank T q θ η i S P ≤ normalisedSectionRank T q θ η i (fun j => W.map g.toEquiv (S j)) (W.map (diag ι g) P) := by
  refine div_le_div_of_nonneg_right (((T.K i).gen_map (diag ι g) _ (ok T i hq)).trans_eq ?_) (upos T i).le
  congr 1; ext1 a; ext1 j
  have e : (γ (Y.V i) a).trans (diag ι g) = (diag ι g).trans (γ (Y.V i) a) :=
    Equiv.ext fun ⟨x, y⟩ => Prod.ext rfl <| funext fun k => (map_add g _ _).trans (congrArg _ (map_nsmul g _ x))
  rw [cond, cond, ← W.map_trans, e, W.map_trans]
  have t (e : Y.Big ι i ≃ Y.Big ι i) : W.map e ⊤ = ⊤ ∧ W.map e ⊥ = ⊥ := ⟨(W.mapM e).top, (W.mapM e).bot⟩
  split_ifs <;> try simp only [t]
  rw [diag, W.map_inl]

theorem monotone_cond (a : Tors ℓ ι (Y.n i)) : Monotone (cond W m q θ η (Y.steps q i) P a) := fun j j' h => by
  have le : (j / q : ℝ) ≤ j' / q := by gcongr
  refine (W.mapM _).mono ?_
  by_cases u : cls a = 0 <;> simp only [u, ↓reduceIte]
  · split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | linarith
  · split_ifs with v w w
    · refine (W.inlFlagMap₃ _).mono ((Y.y i).antitone ?_); gcongr
    exacts [le_top, (v ⟨w.1, h.trans_lt w.2⟩).elim, le_rfl]

theorem carry_le {T' T : Y.Setup ι} {ω} {Δ C δ : ℝ} {B : GL ι ℤ_[ℓ]} (hn : Y.n i ≠ 0) (hq : 0 < q) (hΔ : 0 < Δ) (hC : 0 < C)
    (hδ : 0 < δ) (hK : T'.K i = T.K i) (hs : T'.s i = T.s i) (hm : T'.m i = pull B (T.m i)) (hD : (T'.G i).D = (T.G i).D)
    (le : (T.G i).D ≤ C * Fintype.card (Tors ℓ ι (Y.n i))) (r' : (T'.G i).Regular (W.pri ω)) (r : (T.G i).Regular (W.pri ω))
    (t : (T'.G i).Transport (T.G i) (W.pri ω) (padicMatrixToZModPow (Y.n i) B.val).mulVec C δ) :
    normalisedSectionRank T' q θ η i (Y.steps q i) P ≤
      T.sol q θ η i ω Δ (W.map (onBig Y i B) P) + 4 * C ^ 2 * ℓ ^ Fintype.card ι * (Δ / (T.s i * δ)) := by
  have g : grid (T'.G i) q (T.s i) = grid (T.G i) q (T.s i) := by simp only [grid, hD]
  rw [normalisedSectionRank, hK, hs, hm, g]
  refine div_le_add (upos T i) (((T.K i).gen_map (onBig Y i B) _ (ok T i hq)).trans <|
    ((T.K i).gen_le_loc (ω := ω) _ hΔ (ok T i hq)).trans ?_)
  simp only [map_cond hn]
  refine ((T.K i).transport (onVec (toZModPow (Y.n i)) B).toEquiv _ hΔ (ok T i hq) hC hδ r' r t monotone_cond).trans
    (add_le_add le_rfl ?_)
  have := T.s_pos i
  have := hℓ.out.pos
  grw [hD, le]
  exact le_of_eq (by rw [unit]; field_simp; ring)

end ShtukaTheory.Theta.Sections
