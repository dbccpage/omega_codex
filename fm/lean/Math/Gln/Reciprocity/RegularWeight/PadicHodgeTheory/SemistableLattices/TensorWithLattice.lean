import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.FrobeniusFlagSummand
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
section

open scoped Matrix Kronecker
open PadicHodge

namespace SemistableCompatibility
namespace LeftTensorSemistableChain
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n n' : ℕ}
open KroneckerProductRank RestrictedTypeWeight TensorRepresentationFamily

def tensL (σ : LRep p n) (ρ : LRep p n') : LRep p (n * n') := fun g => kroneckerUnit (σ g) (ρ g)

theorem tensL_val_eq_kronecker (σ : LRep p n) (ρ : LRep p n') (g : Γ p) : (tensL σ ρ g).val = reindexedKronecker₂ (σ g).val (ρ g).val := rfl

theorem eq_tensL_of_isTensorOn {σ : LRep p n} {ρ : LRep p n'} {τ : LRep p (n * n')} (h : IsTensorOn Set.univ σ ρ τ) : τ = tensL σ ρ :=
  funext fun g => Units.ext (h g trivial)

theorem coe_mul_smul' (a b : Qp p) : (((a * b : Qp p)) : ℂ_[p]) = a • (b : ℂ_[p]) := by
  rw [mul_comm]; exact coe_mul_smul b a

theorem semistable_and_type_tensL (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ}
    {J' : Matrix (Fin n') (Fin n') ℤ} {K H : Subgroup (Γ p)} (ho : IsOpen (K : Set (Γ p))) (le : K ≤ H)
    {σ : LRep p n} (s : SSt H σ) (tσ : TyL J H σ) {a : LRep p n'} (sa : SSt K a) (ta : TyL J' K a) :
    SSt K (tensL σ a) ∧ TyL (reindexedKronecker₂ J 1 + reindexedKronecker₂ 1 J') K (tensL σ a) := by
  have sK := (localConditions_restrict_subgroup hL ho le).1 s
  obtain ⟨r, hr⟩ := ta
  obtain ⟨r', hr'⟩ := (localConditions_restrict_subgroup hL ho le).2.2.1 _ tσ
  refine ⟨hN.tens n n' K σ a _ (fun g _ => rfl) sK sa, fun g => reindexedKronecker₂ (r' g) (r g), ?_⟩
  rw [map_J2]
  exact hD.tens n n' K σ a _ r' _ r _ (fun g _ => rfl) hr' hr

theorem conj_l (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ}
    {J' : Matrix (Fin n') (Fin n') ℤ} {H : Subgroup (Γ p)} {σ : LRep p n} (s : SSt H σ) (iσ : IsIntegralRepOn H σ)
    (tσ : TyL J H σ) {a b : LRep p n'} (h : AreLatticesInSemistableOfType J' a b) :
    AreLatticesInSemistableOfType (reindexedKronecker₂ J 1 + reindexedKronecker₂ 1 J') (tensL σ a) (tensL σ b) := by
  obtain ⟨H₀, Y, h1, h0, h2, h3, h4⟩ := h
  have ho : IsOpen ((H₀ ⊓ H : Subgroup (Γ p)) : Set (Γ p)) := h1.1.1.inter s.1.1
  have R := localConditions_restrict_subgroup (ρ := a) hL ho inf_le_left
  obtain ⟨s1, t1⟩ := semistable_and_type_tensL hL hN hD ho inf_le_right s tσ (R.1 h1) (R.2.2.1 _ h0)
  refine ⟨H₀ ⊓ H, kroneckerUnit 1 Y, s1, t1, fun g hg i j => norm_kro_le_one (iσ g hg.2) (h2 g hg.1) i j,
    fun g hg i j => norm_kro_le_one (iσ g hg.2) (h3 g hg.1) i j, fun g hg => Units.ext ?_⟩
  simp only [tensL_val_eq_kronecker, Units.val_mul, kroU_val_eq_kro, kroU_inv_val, h4 g hg.1, kronecker_mul_kronecker₃, inv_one, Units.val_one,
    Matrix.mul_one, Matrix.one_mul]

theorem fam_l (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ}
    {J' : Matrix (Fin n') (Fin n') ℤ} {H : Subgroup (Γ p)} {σ : LRep p n} (s : SSt H σ) (_iσ : IsIntegralRepOn H σ)
    (tσ : TyL J H σ) {a b : LRep p n'} (h : AreInIrreducibleFamilyOfType J' a b) :
    AreInIrreducibleFamilyOfType (reindexedKronecker₂ J 1 + reindexedKronecker₂ 1 J') (tensL σ a) (tensL σ b) := by
  obtain ⟨H₀, X, 𝒜, r, M, x, y, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hp : (0 : ℝ) < ‖(p : Qp p)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  obtain ⟨U, u1, u2⟩ := near_one s.1 _ hp
  have ho : IsOpen ((H₀ ⊓ H ⊓ U : Subgroup (Γ p)) : Set (Γ p)) := ((h6 x).1.1.1.inter s.1.1).inter u1
  have kH₀ : H₀ ⊓ H ⊓ U ≤ H₀ := inf_le_left.trans inf_le_left
  have kH : H₀ ⊓ H ⊓ U ≤ H := inf_le_left.trans inf_le_right
  have sK := (localConditions_restrict_subgroup hL ho kH).1 s
  choose Mσ _ hMσ using (isHodgeTateLocal_of_semistable hL hN sK).2
  refine ⟨H₀ ⊓ H ⊓ U, X, 𝒜, fun z => tensL σ (r z), fun γ => (Mσ γ).bind fun c => (M γ).map (c + ·), x, y,
    h1, h2, fun g hg i j => ?_, fun z g hg i j => ?_, fun ε hε => ?_, fun z => ?_,
    congrArg (fun w => tensL σ w) h7, congrArg (fun w => tensL σ w) h8⟩
  · convert 𝒜.smul_mem (h3 g (kH₀ hg) (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2)
      ((σ g).val (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1) using 1
    funext z
    rw [Pi.smul_apply, ← coe_mul_smul']; rfl
  · exact norm_kro_sub_one_le (u2 g hg.2 (kH hg)) (fun c d => int_of_near (h4 z g (kH₀ hg) c d)) (h4 z g (kH₀ hg)) i j
  · obtain ⟨V, v1, v2⟩ := h5 ε hε
    obtain ⟨V', w1, w2⟩ := near_one s.1 ε hε
    exact ⟨V ⊓ V', v1.inter w1, fun g hg hgK z i j => norm_kro_sub_one_le (w2 g hg.2 (kH hgK))
      (fun c d => int_of_near (h4 z g (kH₀ hgK) c d)) (v2 g hg.1 (kH₀ hgK) z) i j⟩
  · have Rz := localConditions_restrict_subgroup (ρ := r z) hL ho kH₀
    obtain ⟨s1, t1⟩ := semistable_and_type_tensL hL hN hD ho kH s tσ (Rz.1 (h6 z).1) (Rz.2.2.1 _ (h6 z).2.1)
    have hz := isHodgeTateLocal_of_semistable hL hN (Rz.1 (h6 z).1)
    refine ⟨s1, t1, hN.dR _ _ _ s1, fun γ => ?_⟩
    exact ((hL.tens n n' _ σ (r z) _ (fun g _ => rfl)).2.2 (isHodgeTateLocal_of_semistable hL hN sK) hz).2 γ _ _ (hMσ γ)
      ((Rz.2.2.2 (isHodgeTateLocal_of_semistable hL hN (h6 z).1)).2 γ _ |>.1 ((h6 z).2.2.2 γ))

theorem tens (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ}
    {J' : Matrix (Fin n') (Fin n') ℤ} {H : Subgroup (Γ p)} {σ : LRep p n} {ρ ρ' : LRep p n'}
    {τ τ' : LRep p (n * n')} (s : SSt H σ) (iσ : IsIntegralRepOn H σ) (tσ : TyL J H σ) (e : IsTensorOn Set.univ σ ρ τ)
    (e' : IsTensorOn Set.univ σ ρ' τ') (h : OrbitConnected J' ρ ρ') : OrbitConnected (reindexedKronecker₂ J 1 + reindexedKronecker₂ 1 J') τ τ' := by
  rw [eq_tensL_of_isTensorOn e, eq_tensL_of_isTensorOn e']
  clear e e'
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    exact ih.tail (h.elim (fun h => .inl (conj_l hL hN hD s iσ tσ h)) fun h => .inr (fam_l hL hN hD s iσ tσ h))
end
end LeftTensorSemistableChain
end SemistableCompatibility
end
section

open scoped Matrix Kronecker
open PadicHodge

namespace SemistableCompatibility
namespace CyclotomicTwistMonodromyType
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
open KroneckerProductRank RestrictedTypeWeight TensorRepresentationFamily

theorem wd_cast {m : ℕ} (e : m = n) {H : Subgroup (Γ p)} {τ : LRep p m} {τ' : LRep p n}
    {r : Γ p → Matrix (Fin m) (Fin m) (Qp p)} {N : Matrix (Fin m) (Fin m) (Qp p)} (h : IsWeilDeligneRepOf H τ r N)
    (hτ : ∀ g, (τ' g).val = Matrix.reindex (finCongr e) (finCongr e) (τ g).val) :
    IsWeilDeligneRepOf H τ' (fun g => Matrix.reindex (finCongr e) (finCongr e) (r g))
      (Matrix.reindex (finCongr e) (finCongr e) N) := by
  subst e
  have : τ' = τ := funext fun g => Units.ext (by rw [hτ]; simp)
  subst this
  simpa using h

theorem fst_cast (e : n * 1 = n) (i : Fin n) : (finProdFinEquiv.symm ((finCongr e).symm i)).1 = i := by
  ext; simp [finProdFinEquiv_symm_apply, Fin.coe_divNat]

theorem reindex_kronecker_fin_one_apply {R : Type} [CommRing R] (e : n * 1 = n) (M : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin 1) (Fin 1) R) (i j : Fin n) :
    Matrix.reindex (finCongr e) (finCongr e) (reindexedKronecker₂ M B) i j = M i j * B 0 0 := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, kro_apply_finProdFinEquiv, fst_cast, fst_cast,
    Subsingleton.elim (finProdFinEquiv.symm ((finCongr e).symm i)).2 0,
    Subsingleton.elim (finProdFinEquiv.symm ((finCongr e).symm j)).2 0]

theorem monodromyType_twist (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hW : PadicHodge.T.WeilDeligneProperties p) (hD : T.WeilDeligneLaws p)
    {J : Matrix (Fin n) (Fin n) ℤ} {H : Subgroup (Γ p)} {ρ : LRep p n} (c : ℤ) (h : TyL J H ρ) :
    TyL J H (twL c ρ) := by
  obtain ⟨r, hr⟩ := h
  have ho : IsOpen (H : Set (Γ p)) := hr.1.1
  have cχ : Crys H (twL c (1 : LRep p 1)) :=
    (hL.twist 1 H 1 _ c fun g _ => tateTwist_val c 1 g).1 (hL.triv 1 H ho).1
  have sχ := hN.cris 1 H _ cχ
  obtain ⟨r₁, J₁, h₁⟩ := hD.ex 1 H H _ sχ.1 le_rfl sχ
  have e0 : J₁.map (Int.castRingHom (Qp p)) = 0 := (hW.cris 1 H _ r₁ _ h₁).1.1 ⟨H, le_rfl, cχ⟩
  rw [e0] at h₁
  have ht := hD.tens n 1 H ρ (twL c 1) (tensorRepRight ρ (twL c 1)) r _ r₁ 0 (fun g _ => rfl) hr h₁
  have hc := wd_cast (Nat.mul_one n) ht (τ' := twL c ρ) fun g => by
    ext i j
    rw [tR_val, reindex_kronecker_fin_one_apply, tateTwist_val, tateTwist_val]
    simp [mul_comm]
  have eN : Matrix.reindex (finCongr (Nat.mul_one n)) (finCongr (Nat.mul_one n))
      (reindexedKronecker₂ (J.map (Int.castRingHom (Qp p))) 1 + reindexedKronecker₂ 1 (0 : Matrix (Fin 1) (Fin 1) (Qp p))) =
      J.map (Int.castRingHom (Qp p)) := by
    ext i j
    rw [kronecker_zero_right₂, add_zero, reindex_kronecker_fin_one_apply]
    simp
  rw [eN] at hc
  exact ⟨_, hc⟩

theorem relTw (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hW : PadicHodge.T.WeilDeligneProperties p) (hD : T.WeilDeligneLaws p) (c : ℤ)
    {J : Matrix (Fin n) (Fin n) ℤ} {ρ ρ' : LRep p n} (h : OrbitConnected J ρ ρ') : OrbitConnected J (twL c ρ) (twL c ρ') := by
  induction h with
  | refl => exact .refl
  | @tail a b _ h ih =>
  refine ih.tail ?_
  rcases h with (⟨H, X, h1, h0, h2, h3, h4⟩ | ⟨H, X, 𝒜, r, M, x, y, h1, h2, h3, h4, h5, h6, rfl, rfl⟩)
  · refine .inl ⟨H, X, (hL.twist n H a _ c fun g _ => tateTwist_val c a g).2.1 h1, monodromyType_twist hL hN hW hD c h0,
      h2.tw c, h3.tw c, fun g hg => Units.ext ?_⟩
    simp only [tateTwist_val, h4 g hg, Units.val_mul, Matrix.mul_smul, Matrix.smul_mul]
  · have hp : (0 : ℝ) < ‖(p : Qp p)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    obtain ⟨U, u1, u2⟩ := eps_near (p := p) c _ hp
    have ho : IsOpen ((H ⊓ U : Subgroup (Γ p)) : Set (Γ p)) := (h6 x).1.1.1.inter u1
    refine .inr ⟨H ⊓ U, X, 𝒜, fun z => twL c (r z), fun γ => (M γ).map (· - c), x, y, h1, h2,
      fun g hg i j => ?_, fun z g hg i j => tw_near c (u2 g hg.2) (h4 z g hg.1 i j), fun ε hε => ?_,
      fun z => ?_, rfl, rfl⟩
    · convert 𝒜.smul_mem (h3 g hg.1 i j) ((epsL g ^ c : (Qp p)ˣ) : Qp p) using 1
      funext z
      simp [tateTwist_val, Algebra.smul_def, PadicComplex.coe_eq]
    · obtain ⟨V, v1, v2⟩ := h5 ε hε
      obtain ⟨V', w1, w2⟩ := eps_near (p := p) c _ hε
      exact ⟨V ⊓ V', v1.inter w1, fun g a b z i j => tw_near c (w2 g a.2) (v2 g a.1 b.1 z i j)⟩
    · obtain ⟨k1, k0, k2, k3⟩ := h6 z
      have R := localConditions_restrict_subgroup (ρ := r z) hL ho inf_le_left
      have Tw := hL.twist n (H ⊓ U) (r z) _ c fun g _ => tateTwist_val c (r z) g
      refine ⟨Tw.2.1 (R.1 k1), monodromyType_twist hL hN hW hD c (R.2.2.1 _ k0), Tw.2.2.1 (R.2.1 k2), fun γ i => ?_⟩
      rw [Tw.2.2.2, ← ((R.2.2.2 (hL.hodgeTateOfDeRham _ _ _ k2)).2 γ (M γ)).1 (k3 γ) (i + c),
        ← Multiset.count_map_eq_count' (· - c) _ (sub_left_injective) (i + c), add_sub_cancel_right]
end
end CyclotomicTwistMonodromyType
end SemistableCompatibility
end
section

open scoped Matrix Kronecker Nat
open Matrix PadicHodge BreuilKisin

namespace SemistableCompatibility
namespace CopiesMonodromyType
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open KroneckerProductRank

section lin
variable {R : Type} [CommRing R]

theorem reindex_pow {m m' : Type} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] (e : m ≃ m')
    (X : Matrix m m R) (i : ℕ) : reindex e e X ^ i = reindex e e (X ^ i) := by
  induction i with
  | zero => simp [reindex_apply, submatrix_one_equiv]
  | succ i ih => rw [pow_succ, ih, pow_succ, reindex_apply, reindex_apply, reindex_apply,
      submatrix_mul_equiv]

theorem kron_pow_one {n a : ℕ} (X : Matrix (Fin n) (Fin n) R) (i : ℕ) :
    (X ⊗ₖ (1 : Matrix (Fin a) (Fin a) R)) ^ i = (X ^ i) ⊗ₖ 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, ih, ← mul_kronecker_mul, mul_one, pow_succ]

theorem copies_mul {n a m : ℕ} (e : Fin n × Fin a ≃ Fin m) (X Y : Matrix (Fin n) (Fin n) R) :
    reindexKroneckerOne e X * reindexKroneckerOne e Y = reindexKroneckerOne e (X * Y) := by
  simp only [reindexKroneckerOne, reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul, mul_one]

theorem copies_one {n a m : ℕ} (e : Fin n × Fin a ≃ Fin m) : reindexKroneckerOne e (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  simp only [reindexKroneckerOne, reindex_apply, one_kronecker_one, submatrix_one_equiv]

theorem copies_map₂ {S : Type} [CommRing S] (f : R →+* S) {n a m : ℕ} (e : Fin n × Fin a ≃ Fin m)
    (X : Matrix (Fin n) (Fin n) R) : (reindexKroneckerOne e X).map f = reindexKroneckerOne e (X.map f) := by
  ext i j; simp [reindexKroneckerOne, one_apply]; split_ifs <;> simp

theorem nat_smul_map {S : Type} [CommRing S] (f : R →+* S) {n : ℕ} (k : ℕ) (X : Matrix (Fin n) (Fin n) R) :
    ((k : R) • X).map f = (k : S) • X.map f := by
  ext i j; simp

theorem map_intCast_map {S : Type} [CommRing S] (f : R →+* S) {n : ℕ} (J : Matrix (Fin n) (Fin n) ℤ) :
    (J.map (Int.castRingHom R)).map f = J.map (Int.castRingHom S) := by
  ext i j; simp
end lin

section rank
variable {n : ℕ}

theorem rank_zero_iff {F : Type} [Field F] (X : Matrix (Fin n) (Fin n) F) : X.rank = 0 ↔ X = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ rank_zero⟩
  rw [rank_eq_finrank_span_cols, Submodule.finrank_eq_zero] at h
  ext i j
  have := Submodule.subset_span (R := F) (Set.mem_range_self (f := X.col) j)
  rw [h, SetLike.mem_coe, Submodule.mem_bot] at this
  simpa using congrFun this i

theorem rkLeft (n n' : ℕ) (J : Matrix (Fin n) (Fin n) ℤ) (i : ℕ) :
    rkJ (reindexedKronecker₂ J (1 : Matrix (Fin n') (Fin n') ℤ)) i = n' * rkJ J i := by
  rw [rkJ, rkJ, kronecker_map, Matrix.map_one _ (map_zero _) (map_one _), kronecker_one_right_pow, reindexedKronecker₂, rank_reindex,
    rank_kron_one]

theorem rkRight (n n' : ℕ) (J : Matrix (Fin n') (Fin n') ℤ) (i : ℕ) :
    rkJ (reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) ℤ) J) i = n * rkJ J i := by
  rw [rkJ, rkJ, kronecker_map, Matrix.map_one _ (map_zero _) (map_one _), kronecker_one_left_pow, reindexedKronecker₂, rank_reindex,
    rank_one_kron]

theorem rkCopy (n a m : ℕ) (e : Fin n × Fin a ≃ Fin m) (J : Matrix (Fin n) (Fin n) ℤ) (i : ℕ) :
    rkJ (reindexKroneckerOne e J) i = a * rkJ J i := by
  rw [rkJ, rkJ, copies_map₂, reindexKroneckerOne, reindex_pow, rank_reindex, kron_pow_one, rank_kron_one]

theorem nilRk (n : ℕ) (J : Matrix (Fin n) (Fin n) ℤ) : IsNilpotent J ↔ ∃ i, rkJ J i = 0 := by
  have inj : Function.Injective fun X : Matrix (Fin n) (Fin n) ℤ => X.map (Int.castRingHom ℚ) :=
    fun X Y h => by ext i j; simpa using congrFun (congrFun h i) j
  simp only [rkJ, rank_zero_iff, ← Matrix.map_pow]
  refine ⟨fun ⟨i, h⟩ => ⟨i, by rw [h]; simp⟩, fun ⟨i, h⟩ => ⟨i, inj ?_⟩⟩
  exact h.trans (Matrix.map_zero _ (map_zero _)).symm
end rank

section mon
variable {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']

theorem sig_x (x : A →ₐ[ℤ_[p]] A') (g : Γ p) (y : BmaxPlusWithCoefficients p A) :
    (mσ A' g).B ((mx x).B y) = (mx x).B ((mσ A g).B y) :=
  (Mor.sq (mx x) (mσ A' g) (mσ A g) (mx x) (fun _ => rfl) (fun _ => rfl)).2.2.1 y

theorem phi_x (x : A →ₐ[ℤ_[p]] A') (y : BmaxPlusWithCoefficients p A) : fB A' ((mx x).B y) = (mx x).B (fB A y) :=
  (Mor.sq (mx x) (mφ p A') (mφ p A) (mx x) (fun _ => rfl) (fun _ => rfl)).2.2.1 y

theorem mon_map {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {lam : Sg E → Fin n → ℕ}
    {o : OE E →ₐ[ℤ_[p]] A} {o' : OE E →ₐ[ℤ_[p]] A'} (x : A →ₐ[ℤ_[p]] A') {δ : Dat lam o}
    {δ' : Dat lam o'} {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (e : δ'.A0.val = δ.A0.val.map (mx x).B) (h : IsMon δ N) : IsMon δ' (N.map (mx x).B) where
  nil := h.nil.map (RingHom.mapMatrix (mx x).B)
  sm i j := by
    obtain ⟨H, ho, hH⟩ := h.sm i j
    exact ⟨H, ho, fun g hg => by simp only [Matrix.map_apply]; rw [sig_x]; exact congrArg _ (hH g hg)⟩
  rel := by
    have := congrArg (·.map (mx x).B) h.rel
    simp only [Matrix.map_mul, nat_smul_map] at this
    rw [e, this]
    congr 2
    ext i j
    simp [phi_x]

theorem tymap {n : ℕ} (x : A →ₐ[ℤ_[p]] A') (J : Matrix (Fin n) (Fin n) ℤ) (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A))
    (h : TyN J N) : TyN J (N.map (mx x).B) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨Matrix.GeneralLinearGroup.map (mx x).B u, ?_⟩
  have := congrArg (·.map (mx x).B) hu
  simp only [Matrix.map_mul, map_intCast_map] at this
  exact this

variable (A) in
theorem unit_int (hE : T.NilpotentExpLaws p) (y : ℤ) (hy : y ≠ 0) : IsUnit ((y : BmaxPlusWithCoefficients p A)) := by
  have hn : ∀ m : ℕ, m ≠ 0 → IsUnit ((m : BmaxPlusWithCoefficients p A)) := fun m hm => by
    have := (hE.facB A m).1
    rw [← Nat.mul_factorial_pred hm, Nat.cast_mul] at this
    exact isUnit_of_mul_isUnit_left this
  rcases Int.natAbs_eq y with e | e <;> rw [e] <;> simp only [Int.cast_natCast, Int.cast_neg]
  · exact hn _ (Int.natAbs_ne_zero.2 hy)
  · exact (hn _ (Int.natAbs_ne_zero.2 hy)).neg

variable (A) in
def ratCastPeriodRing (hE : T.NilpotentExpLaws p) : ℚ →+* BmaxPlusWithCoefficients p A :=
  IsLocalization.lift (M := nonZeroDivisors ℤ) (S := ℚ) (g := Int.castRingHom (BmaxPlusWithCoefficients p A))
    fun y => unit_int A hE y (nonZeroDivisors.ne_zero y.2)

theorem nilpotentType_of_rank_eq (hE : T.NilpotentExpLaws p) (hD : T.WeilDeligneLaws p) {n : ℕ} (J J' : Matrix (Fin n) (Fin n) ℤ)
    (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (hJ : IsNilpotent J) (hr : ∀ i, rkJ J i = rkJ J' i)
    (h : TyN J N) : TyN J' N := by
  obtain ⟨u, hu⟩ := h
  have j := hD.jordanForm ℚ n (J.map (Int.castRingHom ℚ)) (J'.map (Int.castRingHom ℚ))
    (hJ.map (RingHom.mapMatrix (Int.castRingHom ℚ)))
  obtain ⟨Y, hY⟩ := j.2.1 fun i => by rw [(j.2.2 J).2 i, (j.2.2 J').2 i, hr]
  have hf : ∀ K : Matrix (Fin n) (Fin n) ℤ, (K.map (Int.castRingHom ℚ)).map (ratCastPeriodRing A hE) =
      K.map (Int.castRingHom _) := fun K => by ext i j; simp
  let Z := Matrix.GeneralLinearGroup.map (ratCastPeriodRing A hE) Y
  have e1 : J'.map (Int.castRingHom (BmaxPlusWithCoefficients p A)) * Z.val = Z.val * J.map (Int.castRingHom _) := by
    have := congrArg (·.map (ratCastPeriodRing A hE)) hY
    simp only [Matrix.map_mul, hf] at this
    exact this
  have key : J.map (Int.castRingHom (BmaxPlusWithCoefficients p A)) * Z⁻¹.val = Z⁻¹.val * J'.map (Int.castRingHom _) := by
    calc J.map (Int.castRingHom (BmaxPlusWithCoefficients p A)) * Z⁻¹.val
        = Z⁻¹.val * (Z.val * J.map (Int.castRingHom _)) * Z⁻¹.val := by
          rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = Z⁻¹.val * J'.map (Int.castRingHom _) := by rw [← e1]; simp [Matrix.mul_assoc]
  refine ⟨u * Z⁻¹, ?_⟩
  rw [Units.val_mul, ← Matrix.mul_assoc, hu, Matrix.mul_assoc, key, Matrix.mul_assoc]

theorem nilpotentType_kronecker_sum {n n' : ℕ} (J : Matrix (Fin n) (Fin n) ℤ) (J' : Matrix (Fin n') (Fin n') ℤ)
    (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (N' : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p A)) (h : TyN J N)
    (h' : TyN J' N') : TyN (reindexedKronecker₂ J 1 + reindexedKronecker₂ 1 J') (reindexedKronecker₂ N 1 + reindexedKronecker₂ 1 N') := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  refine ⟨kroneckerUnit u v, ?_⟩
  rw [kroU_val_eq_kro, Matrix.map_add _ (map_add _), kronecker_map, kronecker_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_one _ (map_zero _) (map_one _)]
  rw [Matrix.add_mul, Matrix.mul_add, kronecker_mul_kronecker₃, kronecker_mul_kronecker₃, kronecker_mul_kronecker₃, kronecker_mul_kronecker₃, hu, hv]
  simp only [Matrix.one_mul, Matrix.mul_one]

def copiesUnit {n a m : ℕ} (e : Fin n × Fin a ≃ Fin m) (u : GL (Fin n) (BmaxPlusWithCoefficients p A)) : GL (Fin m) (BmaxPlusWithCoefficients p A) :=
  ⟨reindexKroneckerOne e u.val, reindexKroneckerOne e u⁻¹.val, by rw [copies_mul, Units.mul_inv, copies_one],
    by rw [copies_mul, Units.inv_mul, copies_one]⟩

theorem nilpotentType_copies {n a m : ℕ} (e : Fin n × Fin a ≃ Fin m) (J : Matrix (Fin n) (Fin n) ℤ)
    (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (h : TyN J N) : TyN (reindexKroneckerOne e J) (reindexKroneckerOne e N) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨copiesUnit e u, ?_⟩
  change reindexKroneckerOne e N * reindexKroneckerOne e u.val = reindexKroneckerOne e u.val * (reindexKroneckerOne e J).map _
  rw [copies_map₂, copies_mul, copies_mul, hu]
end mon

theorem monodromyTypeBasicLaws_of (hE : T.NilpotentExpLaws p) (hD : T.WeilDeligneLaws p) : T.MonodromyTypeBasicLaws p where
  map _ _ _ _ _ _ _ _ _ _ _ _ x _ _ _ e h := mon_map x e h
  tymap _ _ _ _ _ _ _ x J N h := tymap x J N h
  typeRank _ _ _ _ J J' N hJ hr h := nilpotentType_of_rank_eq hE hD J J' N hJ hr h
  tykro _ _ _ _ _ J J' N N' h h' := nilpotentType_kronecker_sum J J' N N' h h'
  tycpy _ _ _ e _ _ _ J N h := nilpotentType_copies e J N h
  rkl := rkLeft
  rankRightBlock := rkRight
  rkc := rkCopy
  nil := nilRk
end
end CopiesMonodromyType
end SemistableCompatibility
end
section

open PadicHodge

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem orbitConnectedBasicLaws_holds (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hW : PadicHodge.T.WeilDeligneProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) : T.OrbitConnectedBasicLaws p where
  symm _ _ _ _ h := RestrictedTypeWeight.symm hL h
  cris _ _ _ h := RestrictedTypeWeight.cris hN hW hD h
  ty _ _ _ _ _ hJ hr h := RestrictedTypeWeight.relTy hD hJ hr h
  tens _ _ _ _ _ _ _ _ _ _ s i t e e' h := TensorRepresentationFamily.tens hL hN hD s i t e e' h
  wt _ _ _ _ _ s t i h := RestrictedTypeWeight.relWt hL hN s t i h

theorem orbitConnectedTensorTwistLaws_holds (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hW : PadicHodge.T.WeilDeligneProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) : T.OrbitConnectedTensorTwistLaws p where
  tens _ _ _ _ _ _ _ _ _ _ s i t e e' h := LeftTensorSemistableChain.tens hL hN hD s i t e e' h
  tyw _ _ _ _ c h := CyclotomicTwistMonodromyType.monodromyType_twist hL hN hW hD c h
  tw _ _ _ _ c h := CyclotomicTwistMonodromyType.relTw hL hN hW hD c h

theorem monodromyTypeBasicLaws_holds (hE : T.NilpotentExpLaws p) (hD : T.WeilDeligneLaws p) : T.MonodromyTypeBasicLaws p := CopiesMonodromyType.monodromyTypeBasicLaws_of hE hD
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def SLc {n n' : ℕ} (a : ℕ) (H : Subgroup (Γ p)) (r : LRep p n) (B : LRep p n') (J : Matrix (Fin n) (Fin n) ℤ) :
    Prop :=
  ∃ (H' : Subgroup (Γ p)) (χ : Fin n → Γ p → (Qp p)ˣ) (ψ : Fin n' → Γ p → (Qp p)ˣ) (G₀ : ℕ), H' ≤ H ∧
    Crys H' (dgL χ) ∧ IsIntegralRepOn H' (dgL χ) ∧ Crys H' (dgL ψ) ∧ IsIntegralRepOn H' (dgL ψ) ∧
    (∀ γ M, HasHT H' r γ M ↔ HasHT H' (dgL χ) γ M) ∧ (∀ γ M, HasHT H' B γ M ↔ HasHT H' (dgL ψ) γ M) ∧
    ∀ G ≥ G₀, Even G → ∃ (H'' : Subgroup (Γ p)) (c : Fin (a * n) → Γ p → (Qp p)ˣ), H'' ≤ H' ∧
      Crys H'' (dgL c) ∧ IsIntegralRepOn H'' (dgL c) ∧
      (∀ γ, HasHT H'' (dgL c) γ (Finset.univ.val.map fun i : Fin (a * n) => ((i.val * G : ℕ) : ℤ))) ∧
      ∀ (rc : LRep p (n * (a * n))) (xc : LRep p (n * (a * n))) (τ τ' : LRep p (n * (a * n) * n')),
        IsTensorOn Set.univ r (dgL c) rc → IsTensorOn Set.univ rc (dgL ψ) τ →
        IsTensorOn Set.univ (dgL χ) (dgL c) xc → IsTensorOn Set.univ xc B τ' → OrbitConnected (reindexedKronecker₂ (reindexedKronecker₂ J 1) 1) τ τ'

namespace T
variable (p)
def SemistableSwapBoundedWeights : Prop := ∀ (n n' a b h : ℕ) (H : Subgroup (Γ p)) (r : LRep p n) (B : LRep p n') J J',
  SWt H r (Set.Icc 0 h) → SWt H B (Set.Icc 0 h) → IsIntegralRepOn H r → IsIntegralRepOn H B → TyL J H r → TyL J' H B →
  0 < a * n → (∀ i, a * rkJ J i = b * rkJ J' i) → SLc a H r B J
def SemistableSwapAllWeights : Prop := ∀ (n n' a b : ℕ) (H : Subgroup (Γ p)) (r : LRep p n) (B : LRep p n') J J',
  SSt H r → SSt H B → IsIntegralRepOn H r → IsIntegralRepOn H B → TyL J H r → TyL J' H B → 0 < a * n →
  (∀ i, a * rkJ J i = b * rkJ J' i) → SLc a H r B J
end T

namespace AttachedMonodromyNilpotent
variable {R : Type} [CommRing R] {n n' : ℕ}
theorem zero_kronecker_eq_zero (M : Matrix (Fin n') (Fin n') R) : reindexedKronecker₂ (0 : Matrix (Fin n) (Fin n) R) M = 0 := by
  ext i j; simp [reindexedKronecker₂]
theorem kronecker_zero_eq_zero (M : Matrix (Fin n) (Fin n) R) : reindexedKronecker₂ M (0 : Matrix (Fin n') (Fin n') R) = 0 := by
  ext i j; simp [reindexedKronecker₂]
theorem map_kronecker_eq {S : Type} [CommRing S] (f : R →+* S) (M : Matrix (Fin n) (Fin n) R)
    (M' : Matrix (Fin n') (Fin n') R) : (reindexedKronecker₂ M M').map f = reindexedKronecker₂ (M.map f) (M'.map f) := by
  ext i j; simp [reindexedKronecker₂]
theorem copies_map₂ {S : Type} [CommRing S] (f : R →+* S) {a m : ℕ} (e : Fin n × Fin a ≃ Fin m)
    (M : Matrix (Fin n) (Fin n) R) : (reindexKroneckerOne e M).map f = reindexKroneckerOne e (M.map f) := by
  ext i j; simp [reindexKroneckerOne, Matrix.one_apply]; split_ifs <;> simp
theorem sLc_iff : T.SemistableLinkPotentiallyDiagonalizable p ↔ T.SemistableSwapAllWeights p := Iff.rfl

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {A : Type} [CommRing A]
  [Algebra ℤ_[p] A] {o : OE E →ₐ[ℤ_[p]] A}
theorem isMon_zero (δ : Dat lam o) : IsMon δ 0 :=
  ⟨IsNilpotent.zero, fun i j => ⟨⊤, isOpen_univ, fun g _ => by simp⟩, by simp⟩
theorem zero_hasType_zero : TyN (0 : Matrix (Fin n) (Fin n) ℤ) (0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) :=
  ⟨1, by simp⟩
theorem isAttachedWithMonodromy_of_rkJ_eq (hR : T.OrbitConnectedBasicLaws p) {E' : PadicCoeffField p} {o : OE E →ₐ[ℤ_[p]] OE E'} {δ : Dat lam o} {N : _}
    {J J' : Matrix (Fin n) (Fin n) ℤ} {ρ : LRep p n} (hJ : IsNilpotent J) (hr : ∀ i, rkJ J i = rkJ J' i)
    (h : IsAttachedWithMonodromy J δ N ρ) : IsAttachedWithMonodromy J' δ N ρ := fun κ m => by
  obtain ⟨δ', H, ρ', a, b, c, d⟩ := h κ m
  exact ⟨δ', H, ρ', a, b, c, hR.ty n J J' _ _ hJ hr d⟩
theorem isNilpotent_of_monodromyType (hW : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ} {H : Subgroup (Γ p)} {ρ : LRep p n}
    (h : TyL J H ρ) : IsNilpotent J := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨k, hk⟩ := (hW.str n H ρ r _ hr).1
  refine ⟨k, Matrix.map_injective (f := Int.castRingHom (Qp p)) (Int.cast_injective) ?_⟩
  show (J ^ k).map (Int.castRingHom (Qp p)) = (0 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom (Qp p))
  rw [Matrix.map_pow, hk, Matrix.map_zero _ (map_zero _)]
end AttachedMonodromyNilpotent
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace CopiesHodgeTateIntegral
variable {R : Type} [CommRing R] {n a m : ℕ}
theorem rank_pow_zero_eq (J : Matrix (Fin n) (Fin n) ℤ) : rkJ J 0 = n := by
  simp [rkJ, Matrix.rank_one]
theorem copies_mul (e : Fin n × Fin a ≃ Fin m) (X Y : Matrix (Fin n) (Fin n) R) :
    reindexKroneckerOne e (X * Y) = reindexKroneckerOne e X * reindexKroneckerOne e Y := by
  have : (X * Y) ⊗ₖ (1 : Matrix (Fin a) (Fin a) R) = (X ⊗ₖ (1 : Matrix (Fin a) (Fin a) R)) * (Y ⊗ₖ 1) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp only [reindexKroneckerOne, this, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
theorem copies_one (e : Fin n × Fin a ≃ Fin m) : reindexKroneckerOne e (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  simp [reindexKroneckerOne]
theorem reindexKroneckerOne_pow (e : Fin n × Fin a ≃ Fin m) (X : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    reindexKroneckerOne e (X ^ k) = reindexKroneckerOne e X ^ k := by
  induction k with
  | zero => simp [copies_one]
  | succ k ih => rw [pow_succ, copies_mul, ih, pow_succ]
theorem reindexKroneckerOne_zero (e : Fin n × Fin a ≃ Fin m) : reindexKroneckerOne e (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  ext i j; simp [reindexKroneckerOne]
theorem reindexKroneckerOne_smul (e : Fin n × Fin a ≃ Fin m) (c : R) (X : Matrix (Fin n) (Fin n) R) :
    reindexKroneckerOne e (c • X) = c • reindexKroneckerOne e X := by
  ext i j; simp [reindexKroneckerOne, Matrix.smul_kronecker]
theorem isNilpotent_reindexKroneckerOne (e : Fin n × Fin a ≃ Fin m) {X : Matrix (Fin n) (Fin n) R} (h : IsNilpotent X) :
    IsNilpotent (reindexKroneckerOne e X) := by
  obtain ⟨k, hk⟩ := h; exact ⟨k, by rw [← reindexKroneckerOne_pow, hk, reindexKroneckerOne_zero]⟩
def copiesGL (e : Fin n × Fin a ≃ Fin m) (X : GL (Fin n) R) : GL (Fin m) R :=
  ⟨reindexKroneckerOne e X.val, reindexKroneckerOne e X⁻¹.val, by rw [← copies_mul, X.mul_inv, copies_one], by rw [← copies_mul, X.inv_mul, copies_one]⟩
theorem reindexKroneckerOne_apply (e : Fin n × Fin a ≃ Fin m) (X : Matrix (Fin n) (Fin n) R) (i j : Fin m) :
    reindexKroneckerOne e X i j = X (e.symm i).1 (e.symm j).1 * (1 : Matrix (Fin a) (Fin a) R) (e.symm i).2 (e.symm j).2 := by
  simp [reindexKroneckerOne, Matrix.kroneckerMap_apply]
theorem isSmoothMatrix_reindexKroneckerOne {A : Type} [CommRing A] [Algebra ℤ_[p] A] (e : Fin n × Fin a ≃ Fin m)
    {X : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (h : ∀ i j, Smooth (fun g => (mσ A g).B) (X i j)) : IsSmoothMatrix (reindexKroneckerOne e X) := by
  intro i j
  rw [reindexKroneckerOne_apply]
  by_cases hij : (e.symm i).2 = (e.symm j).2
  · rw [hij, Matrix.one_apply_eq, mul_one]; exact h _ _
  · rw [Matrix.one_apply_ne hij, mul_zero]; exact ⟨⊤, isOpen_univ, fun g _ => map_zero _⟩
theorem hasHodgeTateWeights_iff_of_common {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} {γ : Γ p} {M₀ : Multiset ℤ}
    (h : HasHT H ρ γ M₀) (h' : HasHT H ρ' γ M₀) (M : Multiset ℤ) : HasHT H ρ γ M ↔ HasHT H ρ' γ M := by
  have k : ∀ {σ : LRep p n}, HasHT H σ γ M₀ → (HasHT H σ γ M ↔ M = M₀) := fun {σ} hs =>
    ⟨fun hm => Multiset.ext.2 fun i => (hm i).trans (hs i).symm, fun e => e ▸ hs⟩
  rw [k h, k h']
theorem integralRep_mono {H H' : Subgroup (Γ p)} {ρ : LRep p n} (h : IsIntegralRepOn H ρ) (le : H' ≤ H) : IsIntegralRepOn H' ρ :=
  fun g hg => h g (le hg)
end CopiesHodgeTateIntegral
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Polynomial
open PadicHodge PadicHodge.Z BreuilKisin Polynomial

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
abbrev FinSubsetsOfCard (m i : ℕ) : Type := {s : Finset (Fin m) // s.card = i}
def compoundMatrix₂ {R : Type} [CommRing R] {m : ℕ} (i : ℕ) (M : Matrix (Fin m) (Fin m) R) : Matrix (FinSubsetsOfCard m i) (FinSubsetsOfCard m i) R :=
  fun s u => (M.submatrix (fun a => s.1.orderEmbOfFin s.2 a) (fun a => u.1.orderEmbOfFin u.2 a)).det
def cmpDer {R : Type} [CommRing R] {m : ℕ} (i : ℕ) (M : Matrix (Fin m) (Fin m) R) : Matrix (FinSubsetsOfCard m i) (FinSubsetsOfCard m i) R :=
  (compoundMatrix₂ i ((1 : Matrix (Fin m) (Fin m) R[X]) + (X : R[X]) • M.map C)).map fun f => f.coeff 1
def initialSegmentSubset (m i : ℕ) (h : i ≤ m) : FinSubsetsOfCard m i :=
  ⟨Finset.univ.map (Fin.castLEEmb h), by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩
structure GenericSemistableDatum {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} (lam : Sg E → Fin m → ℕ)
    (δ : Dat lam (inc (le_refl E))) (N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))) (F : ℕ) [NeZero F]
    (ε : ZMod F → AinfWithCoefficients p (OE E)) (α : ZMod F → Fin m → OE E) (ν : ZMod F → Matrix (Fin m) (Fin m) (OE E))
    (cs : Sg E → ∀ i : ℕ, i ≤ m → FinSubsetsOfCard m i) : Prop where
  eps : Eps E F ε
  A0 : δ.A0.val = ∑ ψ, rB p _ (ε ψ) • Matrix.diagonal (fun l => aB _ (α ψ l))
  mon : N = ∑ ψ, rB p _ (ε ψ) • (ν ψ).map (aB _)
  ismon : IsMon δ N
  upper : ∀ ψ a b, b ≤ a → ν ψ a b = 0
  g1 : ∀ (i : ℕ) (hi : i ≤ m) (x : FinSubsetsOfCard m i → OE E),
    (∀ s, x s ≠ 0 → ∏ ψ, ∏ l ∈ s.1, α ψ l = ∏ ψ, ∏ l ∈ (initialSegmentSubset m i hi).1, α ψ l) →
    cmpDer i (ν 0) *ᵥ x = 0 → ∀ s, s ≠ initialSegmentSubset m i hi → x s = 0
  g2 : ∀ (k : ℕ) (Y : Matrix (Fin m) (Fin m) (Qp p)), 0 < k →
    Y * (Matrix.diagonal fun l => ((∏ ψ, α ψ l : OE E) : Qp p)) ^ k =
      ((p : Qp p) ^ (F * k))⁻¹ • ((Matrix.diagonal fun l => ((∏ ψ, α ψ l : OE E) : Qp p)) ^ k * Y) →
    Y * (ν 0).map (fun x : OE E => (x : Qp p)) = (ν 0).map (fun x : OE E => (x : Qp p)) * Y → Y = 0
  g3 : ∀ σ (i : ℕ) (hi : i ≤ m), ∀ d : BdRPlusWithCoefficients p (OE E), eS E σ *
    (δ.γ⁻¹.val.submatrix (fun a => (cs σ i hi).1.orderEmbOfFin (cs σ i hi).2 a)
      (fun a => (initialSegmentSubset m i hi).1.orderEmbOfFin (initialSegmentSubset m i hi).2 a)).det ≠ eS E σ * (xiD p _ * d)
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def IsRealisedByMonodromyDatum {m : ℕ} (H : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ) : Prop :=
  SSt H C ∧ IsIntegralRepOn H C ∧ TyL J H C ∧
  ∃ (E : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E) (lam : Sg E → Fin m → ℕ) (δ : Dat lam (inc (le_refl E)))
    (N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))) (F : ℕ) (_ : NeZero F) (ε : ZMod F → AinfWithCoefficients p (OE E))
    (α : ZMod F → Fin m → OE E) (ν : ZMod F → Matrix (Fin m) (Fin m) (OE E))
    (cs : Sg E → ∀ i : ℕ, i ≤ m → FinSubsetsOfCard m i) (blk lev : Fin m → ℕ) (β : ℕ → Qp p),
    GenericSemistableDatum lam δ N F ε α ν cs ∧ TyN J N ∧ IsAttachedWithMonodromy J δ N C ∧ (∀ h ∈ H, ∀ ψ, (mσ _ h).R (ε ψ) = ε ψ) ∧
    (∀ σ, Finset.univ.val.map (lam σ) = Finset.univ.val.map fun i : Fin m => i.val * G) ∧
    (∀ σ i hi, ∀ l ∈ (cs σ i hi).1, ∀ l' ∉ (cs σ i hi).1, lam σ l < lam σ l') ∧
    (∃ ρ₀ : Γ p → GL (Fin m) (OE E), GalN δ N H ρ₀ ∧ ∀ g ∈ H, C g = toL ρ₀ g) ∧
    (∀ l, ((∏ ψ, α ψ l : OE E) : Qp p) = β (blk l) * (p : Qp p) ^ (F * lev l)) ∧
    (∀ a, β a ≠ 0) ∧
    (∀ (e : ℕ →₀ ℤ) (k : ℕ) (j : ℤ), 0 < k → ∏ a ∈ e.support, β a ^ (e a * k) = (p : Qp p) ^ j → e = 0) ∧
    (∀ a b, ν 0 a b ≠ 0 ↔ blk a = blk b ∧ lev a + 1 = lev b) ∧ (∀ j j', blk j = blk j' → j < j' → lev j < lev j') ∧
    Monotone blk

namespace T
variable (p)
def ExistsMonodromyDatumBase : Prop := ∀ (n n' a b : ℕ) (H : Subgroup (Γ p)) (r : LRep p n) (B : LRep p n') J J',
  SSt H r → SSt H B → IsIntegralRepOn H r → IsIntegralRepOn H B → TyL J H r → TyL J' H B → 0 < a * n →
  (∀ i, a * rkJ J i = b * rkJ J' i) →
  ∃ (H' : Subgroup (Γ p)) (χ : Fin n → Γ p → (Qp p)ˣ) (ψ : Fin n' → Γ p → (Qp p)ˣ) (G₀ : ℕ), H' ≤ H ∧
    Crys H' (dgL χ) ∧ IsIntegralRepOn H' (dgL χ) ∧ Crys H' (dgL ψ) ∧ IsIntegralRepOn H' (dgL ψ) ∧
    (∀ γ M, HasHT H' r γ M ↔ HasHT H' (dgL χ) γ M) ∧ (∀ γ M, HasHT H' B γ M ↔ HasHT H' (dgL ψ) γ M) ∧
    ∀ G ≥ G₀, Even G → ∃ (H'' : Subgroup (Γ p)) (c : Fin (a * n) → Γ p → (Qp p)ˣ) (C : LRep p (a * n))
      (Jm : Matrix (Fin (a * n)) (Fin (a * n)) ℤ), H'' ≤ H' ∧
      Crys H'' (dgL c) ∧ IsIntegralRepOn H'' (dgL c) ∧
      (∀ γ, HasHT H'' (dgL c) γ (Finset.univ.val.map fun i : Fin (a * n) => ((i.val * G : ℕ) : ℤ))) ∧
      IsRealisedByMonodromyDatum H'' C Jm G ∧ (∀ i, rkJ Jm i = a * rkJ J i) ∧
      (∀ (rc : LRep p (n * (a * n))) (xC : LRep p (n * (a * n))) (τ τ' : LRep p (n * (a * n) * n')),
        IsTensorOn Set.univ r (dgL c) rc → IsTensorOn Set.univ rc (dgL ψ) τ →
        IsTensorOn Set.univ (dgL χ) C xC → IsTensorOn Set.univ xC (dgL ψ) τ' → OrbitConnected (reindexedKronecker₂ (reindexedKronecker₂ J 1) 1) τ τ') ∧
      ∀ (χ' : Fin n → Γ p → (Qp p)ˣ) (H₁ : Subgroup (Γ p)), Crys H₁ (dgL χ') → IsIntegralRepOn H₁ (dgL χ') →
        ∀ (xc : LRep p (n * (a * n))) (xC : LRep p (n * (a * n))) (τ τ' : LRep p (n * (a * n) * n')),
        IsTensorOn Set.univ (dgL χ') (dgL c) xc → IsTensorOn Set.univ xc B τ →
        IsTensorOn Set.univ (dgL χ') C xC → IsTensorOn Set.univ xC (dgL ψ) τ' → OrbitConnected (reindexedKronecker₂ (reindexedKronecker₂ J 1) 1) τ τ'
end T
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
structure CurveOfData (E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E'] (m : ℕ) (lam : Sg E' → Fin m → ℕ) where
  A : Type
  [cr : CommRing A]
  [al : Algebra ℤ_[p] A]
  S : Dom E' A
  δ : Dat lam S.o
  CurveMatrix : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A)
  δ₀ : Dat lam (inc (S.le S.x0))
  k : BmaxPlusWithCoefficients p (OE (S.fld S.x1))
  c : GL (Fin m) (BmaxPlusWithCoefficients p (OE (S.fld S.x0)))
  u : GL (Fin m) (BdRPlusWithCoefficients p (OE (S.fld S.x0)))
  u' : GL (Fin m) (BdRPlusWithCoefficients p (OE (S.fld S.x0)))
  hu : Del lam (inc (S.le S.x0)) * u.val = u'.val * Del lam (inc (S.le S.x0))
instance CurveOfData.instCommRing {E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] {m : ℕ} {lam : Sg E' → Fin m → ℕ}
    (cv : CurveOfData E' m lam) : CommRing cv.A := cv.cr
instance CurveOfData.instAlgebra {E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] {m : ℕ} {lam : Sg E' → Fin m → ℕ}
    (cv : CurveOfData E' m lam) : Algebra ℤ_[p] cv.A := cv.al
def CurveOfData.Close {E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] {m : ℕ} {lam : Sg E' → Fin m → ℕ} (cv : CurveOfData E' m lam)
    (δh : Dat lam (inc (le_refl E'))) (κ μ : ℕ) : Prop :=
  ∀ i j, IsSmallInDeRham p (OE (cv.S.fld cv.S.x0)) κ μ
    ((cv.c.val.map (iota p (OE (cv.S.fld cv.S.x0))) * cv.δ₀.γ.val * cv.u.val -
      δh.γ.val.map (xD (inc (cv.S.le cv.S.x0)))) i j)
namespace T
variable (p)
set_option maxHeartbeats 1000000 in
def ExistsCommonModuleCurves : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m : ℕ) (J : Matrix (Fin m) (Fin m) ℤ)
  (ι : Type) [Fintype ι] (A₀ : ι → GL (Fin m) (BmaxPlusWithCoefficients p (OE E))) (N : ι → Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))),
  0 < m → IsNilpotent J → (∀ k, IsSmoothMatrix (A₀ k).val) → (∀ k, IsSmoothMatrix (N k)) →
  (∀ k, N k * (A₀ k).val = (p : BmaxPlusWithCoefficients p (OE E)) • ((A₀ k).val * (N k).map (fB _))) → (∀ k, TyN J (N k)) →
  ∃ (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (le : E ≤ E') (G₀ : ℕ), ∀ G, G₀ ≤ G → Even G →
    ∃ (lam : Sg E' → Fin m → ℕ) (Ah : GL (Fin m) (BmaxPlusWithCoefficients p (OE E'))) (Nh : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E'))),
    (∀ σ, Finset.univ.val.map (lam σ) = Finset.univ.val.map fun i : Fin m => i.val * G) ∧ TyN J Nh ∧
    ∃ cv : ι → CurveOfData E' m lam,
    (∀ s, IsMon (cv s).δ (cv s).CurveMatrix ∧ TyN J (cv s).CurveMatrix ∧ Over ((cv s).S.pt (cv s).S.x0) (cv s).δ (cv s).δ₀ ∧
        IsSmoothMatrix (cv s).c.val ∧
        (cv s).c.val * (cv s).δ₀.A0.val = Ah.val.map (mx (inc ((cv s).S.le (cv s).S.x0))).B * (cv s).c.val.map (fB _) ∧
        (cv s).c.val * (cv s).CurveMatrix.map (mx ((cv s).S.pt (cv s).S.x0)).B =
          Nh.map (mx (inc ((cv s).S.le (cv s).S.x0))).B * (cv s).c.val ∧
        IsSmoothlyIsomorphicPhiN ((cv s).δ.A0.val.map (mx ((cv s).S.pt (cv s).S.x1)).B) ((cv s).CurveMatrix.map (mx ((cv s).S.pt (cv s).S.x1)).B)
          ((cv s).k • (A₀ s).val.map (mx (inc (le.trans ((cv s).S.le (cv s).S.x1)))).B)
          ((N s).map (mx (inc (le.trans ((cv s).S.le (cv s).S.x1)))).B)) ∧
    ∀ κ μ : ℕ, ∃ (δh : Dat lam (inc (le_refl E'))) (F : ℕ) (_ : NeZero F) (ε : ZMod F → AinfWithCoefficients p (OE E'))
      (α : ZMod F → Fin m → OE E') (ν : ZMod F → Matrix (Fin m) (Fin m) (OE E'))
      (cs : Sg E' → ∀ i : ℕ, i ≤ m → FinSubsetsOfCard m i) (blk lev : Fin m → ℕ) (β : ℕ → Qp p),
      δh.A0 = Ah ∧ GenericSemistableDatum lam δh Nh F ε α ν cs ∧
      (∀ σ i hi, ∀ l ∈ (cs σ i hi).1, ∀ l' ∉ (cs σ i hi).1, lam σ l < lam σ l') ∧
      (∃ (H : Subgroup (Γ p)) (ρ₀ : Γ p → GL (Fin m) (OE E')), GalN δh Nh H ρ₀) ∧
      (∀ l, ((∏ ψ, α ψ l : OE E') : Qp p) = β (blk l) * (p : Qp p) ^ (F * lev l)) ∧ (∀ a, β a ≠ 0) ∧
      (∀ (e : ℕ →₀ ℤ) (k : ℕ) (j : ℤ), 0 < k → ∏ a ∈ e.support, β a ^ (e a * k) = (p : Qp p) ^ j → e = 0) ∧
      (∀ a b, ν 0 a b ≠ 0 ↔ blk a = blk b ∧ lev a + 1 = lev b) ∧ (∀ j j', blk j = blk j' → j < j' → lev j < lev j') ∧
      Monotone blk ∧
      ∀ s, (cv s).Close δh κ μ
def AttachedBasisChange : Prop := ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (n : ℕ) (lam : Sg E → Fin n → ℕ)
  (δ δ' : Dat lam (inc h)) N N' J ρ (c : GL (Fin n) (BmaxPlusWithCoefficients p (OE E'))),
  FiniteDimensional ℚ_[p] E' → IsSmoothMatrix c.val → c.val * δ'.A0.val = δ.A0.val * c.val.map (fB _) →
  c.val * N' = N * c.val → c.val.map (iota p _) * δ'.γ.val = δ.γ.val → IsMon δ N → TyN J N →
  IsAttachedWithMonodromy J δ N ρ → IsAttachedWithMonodromy J δ' N' ρ
def AttachedSameLattice : Prop := ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (n : ℕ) (lam : Sg E → Fin n → ℕ)
  (δ : Dat lam (inc h)) (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E'))) (J : Matrix (Fin n) (Fin n) ℤ)
  (u u' : GL (Fin n) (BdRPlusWithCoefficients p (OE E'))), FiniteDimensional ℚ_[p] E' →
  Del lam (inc h) * u.val = u'.val * Del lam (inc h) → IsMon δ N → TyN J N →
  ∃ δ' : Dat lam (inc h), δ'.A0 = δ.A0 ∧ δ'.γ = δ.γ * u ∧ ∀ ρ : LRep p n, IsAttachedWithMonodromy J δ N ρ ↔ IsAttachedWithMonodromy J δ' N ρ
def DatBas : Prop := ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (n : ℕ) (lam : Sg E → Fin n → ℕ)
  (δ' : Dat lam (inc h)) (c : GL (Fin n) (BmaxPlusWithCoefficients p (OE E'))), FiniteDimensional ℚ_[p] E' → IsSmoothMatrix c.val →
  ∃ δ : Dat lam (inc h), c.val * δ'.A0.val = δ.A0.val * c.val.map (fB _) ∧ c.val.map (iota p _) * δ'.γ.val = δ.γ.val
def AttachedCloseLattices : Prop := ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (n : ℕ) (lam : Sg E → Fin n → ℕ)
  (δ : Dat lam (inc h)) N J, FiniteDimensional ℚ_[p] E' → IsMon δ N → TyN J N → ∃ κ μ : ℕ,
  ∀ (δ' : Dat lam (inc h)) (ρ : LRep p n), δ'.A0 = δ.A0 → (∀ i j, IsSmallInDeRham p _ κ μ ((δ'.γ.val - δ.γ.val) i j)) →
    (IsAttachedWithMonodromy J δ N ρ ↔ IsAttachedWithMonodromy J δ' N ρ)
def TwoFactorSwap : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (n : ℕ)
  (A₁ N₁ AC NC : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (k : BmaxPlusWithCoefficients p A), IsSmoothlyIsomorphicPhiN AC NC (k • A₁) N₁ →
  IsSmoothlyIsomorphicPhiN (reindexedKronecker₂ A₁ AC) (reindexedKronecker₂ 1 NC) (reindexedKronecker₂ A₁ AC) (reindexedKronecker₂ N₁ 1)
def BaseL2 : Prop := ∀ (ι : Type) [Fintype ι] (n : ℕ) (H : Subgroup (Γ p)) (r : ι → LRep p n)
  (J : Matrix (Fin n) (Fin n) ℤ), 0 < n → IsNilpotent J → (∀ k, SSt H (r k) ∧ IsIntegralRepOn H (r k) ∧ TyL J H (r k)) →
  ∃ (H' : Subgroup (Γ p)) (χ : ι → Fin n → Γ p → (Qp p)ˣ) (G₀ : ℕ), H' ≤ H ∧
    (∀ k, Crys H' (dgL (χ k)) ∧ IsIntegralRepOn H' (dgL (χ k)) ∧ ∀ γ M, HasHT H' (r k) γ M ↔ HasHT H' (dgL (χ k)) γ M) ∧
    ∀ G ≥ G₀, Even G → ∃ (H'' : Subgroup (Γ p)) (c : Fin n → Γ p → (Qp p)ˣ) (C : LRep p n)
      (J' : Matrix (Fin n) (Fin n) ℤ), H'' ≤ H' ∧ Crys H'' (dgL c) ∧ IsIntegralRepOn H'' (dgL c) ∧
      (∀ γ, HasHT H'' (dgL c) γ (Finset.univ.val.map fun i : Fin n => ((i.val * G : ℕ) : ℤ))) ∧
      IsRealisedByMonodromyDatum H'' C J' G ∧ (∀ i, rkJ J' i = rkJ J i) ∧
      ∀ k (τ τ' : LRep p (n * n)), IsTensorOn Set.univ (r k) (dgL c) τ → IsTensorOn Set.univ (dgL (χ k)) C τ' →
        OrbitConnected (reindexedKronecker₂ J 1) τ τ'
end T
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace CrystallineCharacterDatum
open AttachedMonodromyNilpotent CopiesHodgeTateIntegral
variable {n : ℕ}
theorem isMon_of_A0 {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E']
    {lam : Sg E → Fin n → ℕ} {lam' : Sg E' → Fin n → ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    {o : OE E →ₐ[ℤ_[p]] A} {o' : OE E' →ₐ[ℤ_[p]] A} {δ : Dat lam o} {δ' : Dat lam' o'} {N : _}
    (e : δ'.A0.val = δ.A0.val) (h : IsMon δ N) : IsMon δ' N :=
  ⟨h.nil, h.sm, e ▸ h.rel⟩

set_option maxHeartbeats 1600000 in
theorem rebase (hRb : T.Reb p) (hA : T.AttachedDatumLaws p) (hMo : T.MonodromyTypeBasicLaws p) {E₀ E'' : PadicCoeffField p}
    [FiniteDimensional ℚ_[p] E₀] [FiniteDimensional ℚ_[p] E''] (h : E₀ ≤ E'') {lam : Sg E₀ → Fin n → ℕ}
    (δ : Dat lam (inc (le_refl E₀))) :
    ∃ δ'' : Dat (fun σ : Sg E'' => lam (σ.comp (IntermediateField.inclusion h))) (inc (le_refl E'')),
      δ''.A0.val = δ.A0.val.map (mx (inc h)).B ∧ δ''.γ.val = δ.γ.val.map (xD (inc h)) ∧
      ∀ N J ρ, IsMon δ N → TyN J N → IsAttachedWithMonodromy J δ N ρ →
        IsAttachedWithMonodromy J δ'' (N.map (mx (inc h)).B) ρ ∧ IsMon δ'' (N.map (mx (inc h)).B) ∧ TyN J (N.map (mx (inc h)).B) := by
  have hB := PadicHodge.bas p
  have c0 := (hB.N.fin E₀ inferInstance).1
  obtain ⟨δ₁, o1, -⟩ := (hB.L _ E₀ n lam _ δ c0).map (OE E'') (inc h) (inc ((le_refl E₀).trans h))
    (hB.N.fin _ inferInstance).1 rfl
  obtain ⟨δ'', e1, e2, e3⟩ := hRb E₀ E'' E'' h (le_refl E'') n lam δ₁ inferInstance
  refine ⟨δ'', by rw [e1]; exact o1.2.1, by rw [e2]; exact o1.2.2, fun N J ρ hm ht ha => ?_⟩
  have step := (hA.ext E₀ E₀ E'' (le_refl E₀) h n lam δ δ₁ N J inferInstance hm ht o1 ρ).1 ha
  have m1 := hMo.map E₀ n lam (OE E₀) (OE E'') _ _ (inc h) δ δ₁ N o1.2.1 hm
  exact ⟨e3 _ _ _ step, isMon_of_A0 (congrArg Units.val e1) m1, hMo.tymap n _ _ (inc h) J N ht⟩

theorem exists_crystalline_diagonal_attached (hA : T.AttachedDatumLaws p) (hR : T.OrbitConnectedBasicLaws p) {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
    [FiniteDimensional ℚ_[p] E'] (hE : E ≤ E') {lam : Sg E → Fin n → ℕ} (δ : Dat lam (inc hE)) :
    ∃ (χ : Fin n → Γ p → (Qp p)ˣ) (H : Subgroup (Γ p)), Crys H (dgL χ) ∧ IsIntegralRepOn H (dgL χ) ∧
      IsAttachedWithMonodromy 0 δ 0 (dgL χ) := by
  obtain ⟨ρ, hρ⟩ := hA.ex E E' hE n lam δ 0 0 inferInstance (isMon_zero δ) zero_hasType_zero
  obtain ⟨H₁, -, ⟨r, hr⟩, i1, -⟩ := hA.real E E' hE n lam δ 0 0 ρ inferInstance zero_hasType_zero hρ
  rw [Matrix.map_zero _ (map_zero _)] at hr
  obtain ⟨H₂, le2, c2⟩ := ((PadicHodge.weilDeligne_laws (p := p)).cris n H₁ ρ r 0 hr).1.2 rfl
  obtain ⟨χ, H, c, i, rel⟩ := PadicHodge.localPotDiagonalizable_of_EG p (BreuilKisin.eg p) n H₂ ρ c2 (integralRep_mono i1 le2)
  exact ⟨χ, H, c, i, hA.left E E' hE n lam δ 0 0 _ _ hρ
    (hR.symm n 0 _ _ (hR.cris n _ _ rel))⟩
end CrystallineCharacterDatum
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace TripleTensorAttached
open AttachedMonodromyNilpotent CopiesHodgeTateIntegral CrystallineCharacterDatum
theorem matrix_map_periodRing_comp {A A' A'' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
    [CommRing A''] [Algebra ℤ_[p] A''] (x : A →ₐ[ℤ_[p]] A') (y : A' →ₐ[ℤ_[p]] A'') {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) (BmaxPlusWithCoefficients p A)) : (M.map (mx x).B).map (mx y).B = M.map (mx (y.comp x)).B := by
  ext i j; exact mx_B_mx_B_eq_comp x y _
theorem matrix_map_deRham_comp {A A' A'' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
    [CommRing A''] [Algebra ℤ_[p] A''] (x : A →ₐ[ℤ_[p]] A') (y : A' →ₐ[ℤ_[p]] A'') {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) (BdRPlusWithCoefficients p A)) : (M.map (xD x)).map (xD y) = M.map (xD (y.comp x)) := by
  ext i j; exact xD_xD_eq_comp x y _
theorem comp_inc_refl {E : PadicCoeffField p} {A : Type} [CommRing A] [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A) :
    o.comp (inc (le_refl E)) = o := AlgHom.ext fun a => congrArg o (Subtype.ext rfl)

variable {E F : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n₁ n₂ n₃ : ℕ}
  {l₁ : Sg E → Fin n₁ → ℕ} {l₂ : Sg E → Fin n₂ → ℕ} {l₃ : Sg E → Fin n₃ → ℕ}
theorem t3 (hT : T.DatumTensorProducts p) (h : E ≤ F) [FiniteDimensional ℚ_[p] F] (δ₁ : Dat l₁ (inc h)) (δ₂ : Dat l₂ (inc h))
    (δ₃ : Dat l₃ (inc h)) (d : Dat (tensorProductWeights₂ (tensorProductWeights₂ l₁ l₂) l₃) (inc h)) (N₁ N₂ N₃ : _) (J₁ J₂ J₃ : _)
    (ρ₁ : LRep p n₁) (ρ₂ : LRep p n₂) (ρ₃ : LRep p n₃) (ρ₁₂ : LRep p (n₁ * n₂)) (τ : LRep p (n₁ * n₂ * n₃))
    (eA : d.A0.val = reindexedKronecker₂ (reindexedKronecker₂ δ₁.A0.val δ₂.A0.val) δ₃.A0.val)
    (eγ : d.γ.val = reindexedKronecker₂ (reindexedKronecker₂ δ₁.γ.val δ₂.γ.val) δ₃.γ.val)
    (t₁ : TyN J₁ N₁) (t₂ : TyN J₂ N₂) (t₃ : TyN J₃ N₃)
    (a₁ : IsAttachedWithMonodromy J₁ δ₁ N₁ ρ₁) (a₂ : IsAttachedWithMonodromy J₂ δ₂ N₂ ρ₂) (a₃ : IsAttachedWithMonodromy J₃ δ₃ N₃ ρ₃)
    (i₁ : IsTensorOn Set.univ ρ₁ ρ₂ ρ₁₂) (i₂ : IsTensorOn Set.univ ρ₁₂ ρ₃ τ) (hMo : T.MonodromyTypeBasicLaws p) :
    IsAttachedWithMonodromy (reindexedKronecker₂ (reindexedKronecker₂ J₁ 1 + reindexedKronecker₂ 1 J₂) 1 + reindexedKronecker₂ 1 J₃) d (reindexedKronecker₂ (reindexedKronecker₂ N₁ 1 + reindexedKronecker₂ 1 N₂) 1 + reindexedKronecker₂ 1 N₃) τ := by
  have cF := ((PadicHodge.bas p).N.fin F inferInstance).1
  obtain ⟨d₁₂, e1, e2⟩ := hT.ex E n₁ n₂ l₁ l₂ (OE F) (inc h) δ₁ δ₂ cF
  have a₁₂ := hT.attachedTensor₂ E F h n₁ n₂ l₁ l₂ δ₁ δ₂ d₁₂ N₁ N₂ J₁ J₂ ρ₁ ρ₂ ρ₁₂ inferInstance e1 e2 t₁ t₂ a₁ a₂ i₁
  exact hT.attachedTensor₂ E F h (n₁ * n₂) n₃ (tensorProductWeights₂ l₁ l₂) l₃ d₁₂ δ₃ d _ N₃ _ J₃ ρ₁₂ ρ₃ τ inferInstance
    (by rw [eA, e1]) (by rw [eγ, e2]) (hMo.tykro _ _ _ _ _ _ _ t₁ t₂) t₃ a₁₂ a₃ i₂
end TripleTensorAttached
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace DatumOnCurveAndPoint
open AttachedMonodromyNilpotent CopiesHodgeTateIntegral CrystallineCharacterDatum TripleTensorAttached

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem atPt (S : Dom E A) {n : ℕ} {lam : Sg E → Fin n → ℕ} (δ : Dat lam S.o) (x : S.X) :
    ∃ δx : Dat lam (inc (S.le x)), Over (S.pt x) δ δx := by
  have hB := PadicHodge.bas p
  obtain ⟨δx, o1, -⟩ := (hB.L _ E n lam _ δ S.coef).map _ (S.pt x) (inc (S.le x))
    (hB.N.fin _ (S.fin x)).1 (S.pt_o x)
  exact ⟨δx, o1⟩
theorem toCurve (S : Dom E A) {n : ℕ} {lam : Sg E → Fin n → ℕ} (δ : Dat lam (inc (le_refl E))) :
    ∃ δA : Dat lam S.o, Over S.o δ δA := by
  have hB := PadicHodge.bas p
  obtain ⟨δA, o1, -⟩ := (hB.L _ E n lam _ δ (hB.N.fin E inferInstance).1).map _ S.o S.o S.coef
    (comp_inc_refl S.o)
  exact ⟨δA, o1⟩
theorem toPt {F : PadicCoeffField p} [FiniteDimensional ℚ_[p] F] (h : E ≤ F) {n : ℕ} {lam : Sg E → Fin n → ℕ}
    (δ : Dat lam (inc (le_refl E))) : ∃ δx : Dat lam (inc h), Over (inc h) δ δx := by
  have hB := PadicHodge.bas p
  obtain ⟨δx, o1, -⟩ := (hB.L _ E n lam _ δ (hB.N.fin E inferInstance).1).map _ (inc h) (inc h)
    (hB.N.fin F inferInstance).1 (comp_inc_refl _)
  exact ⟨δx, o1⟩
end
end DatumOnCurveAndPoint
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace AttachedDatumChain
open AttachedMonodromyNilpotent CopiesHodgeTateIntegral CrystallineCharacterDatum TripleTensorAttached DatumOnCurveAndPoint

set_option maxHeartbeats 4000000 in
theorem chain (hA : T.AttachedDatumLaws p) (hR : T.OrbitConnectedBasicLaws p) (hT : T.DatumTensorProducts p) (hM : T.Move p) (hW : T.KroneckerSwaps p) (hMo : T.MonodromyTypeBasicLaws p)
    {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S : Dom E A)
    {n n' a b m : ℕ} (e : Fin n × Fin a ≃ Fin m) (e' : Fin n' × Fin b ≃ Fin m)
    {lr : Sg E → Fin n → ℕ} {lB : Sg E → Fin n' → ℕ} {lC : Sg E → Fin m → ℕ}
    (δr : Dat lr (inc (le_refl E))) (δB : Dat lB (inc (le_refl E))) (δC : Dat lC S.o)
    (Nr : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))) (NB : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p (OE E)))
    (NC : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A)) (J : Matrix (Fin n) (Fin n) ℤ) (J' : Matrix (Fin n') (Fin n') ℤ)
    (Jm : Matrix (Fin m) (Fin m) ℤ) (mr : IsMon δr Nr) (mB : IsMon δB NB) (mC : IsMon δC NC)
    (tr : TyN J Nr) (tB : TyN J' NB) (tC : TyN Jm NC)
    (nF : IsNilpotent (reindexedKronecker₂ (reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) ℤ) Jm) (1 : Matrix (Fin n') (Fin n') ℤ)))
    (nB : IsNilpotent (reindexedKronecker₂ (1 : Matrix (Fin (n * m)) (Fin (n * m)) ℤ) J'))
    (rkF : ∀ i, rkJ (reindexedKronecker₂ (reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) ℤ) Jm) (1 : Matrix (Fin n') (Fin n') ℤ)) i =
      rkJ (reindexedKronecker₂ (reindexedKronecker₂ J (1 : Matrix (Fin m) (Fin m) ℤ)) (1 : Matrix (Fin n') (Fin n') ℤ)) i)
    (rkB : ∀ i, rkJ (reindexedKronecker₂ (1 : Matrix (Fin (n * m)) (Fin (n * m)) ℤ) J') i =
      rkJ (reindexedKronecker₂ (reindexedKronecker₂ J (1 : Matrix (Fin m) (Fin m) ℤ)) (1 : Matrix (Fin n') (Fin n') ℤ)) i)
    (k₀ : BmaxPlusWithCoefficients p (OE (S.fld S.x0))) (k₁ : BmaxPlusWithCoefficients p (OE (S.fld S.x1)))
    (iso0 : IsSmoothlyIsomorphicPhiN (δC.A0.val.map (mx (S.pt S.x0)).B) (NC.map (mx (S.pt S.x0)).B)
      (k₀ • reindexKroneckerOne e (δr.A0.val.map (mx (inc (S.le S.x0))).B)) (reindexKroneckerOne e (Nr.map (mx (inc (S.le S.x0))).B)))
    (iso1 : IsSmoothlyIsomorphicPhiN (δC.A0.val.map (mx (S.pt S.x1)).B) (NC.map (mx (S.pt S.x1)).B)
      (k₁ • reindexKroneckerOne e' (δB.A0.val.map (mx (inc (S.le S.x1))).B)) (reindexKroneckerOne e' (NB.map (mx (inc (S.le S.x1))).B)))
    (r : LRep p n) (B : LRep p n') (χ : Fin n → Γ p → (Qp p)ˣ) (ψ : Fin n' → Γ p → (Qp p)ˣ)
    (ar : IsAttachedWithMonodromy J δr Nr r) (aB : IsAttachedWithMonodromy J' δB NB B) (aχ : IsAttachedWithMonodromy 0 δr 0 (dgL χ)) (aψ : IsAttachedWithMonodromy 0 δB 0 (dgL ψ))
    (c : Fin m → Γ p → (Qp p)ˣ) (δC0 : Dat lC (inc (S.le S.x0))) (ov0 : Over (S.pt S.x0) δC δC0)
    (ac : IsAttachedWithMonodromy 0 δC0 0 (dgL c)) (rc : LRep p (n * m)) (xc : LRep p (n * m)) (τ τ' : LRep p (n * m * n'))
    (i1 : IsTensorOn Set.univ r (dgL c) rc) (i2 : IsTensorOn Set.univ rc (dgL ψ) τ)
    (i3 : IsTensorOn Set.univ (dgL χ) (dgL c) xc) (i4 : IsTensorOn Set.univ xc B τ') :
    OrbitConnected (reindexedKronecker₂ (reindexedKronecker₂ J (1 : Matrix (Fin m) (Fin m) ℤ)) (1 : Matrix (Fin n') (Fin n') ℤ)) τ τ' := by
  classical
  have := S.fin S.x0
  have := S.fin S.x1
  have hB := PadicHodge.bas p
  obtain ⟨δr0, or0⟩ := toPt (S.le S.x0) δr
  obtain ⟨δr1, or1⟩ := toPt (S.le S.x1) δr
  obtain ⟨δB0, oB0⟩ := toPt (S.le S.x0) δB
  obtain ⟨δB1, oB1⟩ := toPt (S.le S.x1) δB
  obtain ⟨δC1, ov1⟩ := atPt S δC S.x1
  obtain ⟨δrA, orA⟩ := toCurve S δr
  obtain ⟨δBA, oBA⟩ := toCurve S δB
  obtain ⟨dA12, eA12, gA12⟩ := hT.ex E n m lr lC A S.o δrA δC S.coef
  obtain ⟨dA, eA, gA⟩ := hT.ex E (n * m) n' (tensorProductWeights₂ lr lC) lB A S.o dA12 δBA S.coef
  obtain ⟨d0, od0⟩ := atPt S dA S.x0
  obtain ⟨d1, od1⟩ := atPt S dA S.x1
  have key : ∀ x (δrx : Dat lr (inc (S.le x))) (δCx : Dat lC (inc (S.le x))) (δBx : Dat lB (inc (S.le x)))
      (dx : Dat (tensorProductWeights₂ (tensorProductWeights₂ lr lC) lB) (inc (S.le x))), Over (inc (S.le x)) δr δrx → Over (S.pt x) δC δCx →
      Over (inc (S.le x)) δB δBx → Over (S.pt x) dA dx →
      dx.A0.val = reindexedKronecker₂ (reindexedKronecker₂ δrx.A0.val δCx.A0.val) δBx.A0.val ∧
      dx.γ.val = reindexedKronecker₂ (reindexedKronecker₂ δrx.γ.val δCx.γ.val) δBx.γ.val := by
    intro x δrx δCx δBx dx o1 o2 o3 o4
    constructor
    · rw [o4.2.1, eA, eA12, map_kronecker_eq, map_kronecker_eq, o1.2.1, o2.2.1, o3.2.1, orA.2.1, oBA.2.1, matrix_map_periodRing_comp,
        matrix_map_periodRing_comp, S.pt_o]
    · rw [o4.2.2, gA, gA12, map_kronecker_eq, map_kronecker_eq, o1.2.2, o2.2.2, o3.2.2, orA.2.2, oBA.2.2, matrix_map_deRham_comp,
        matrix_map_deRham_comp, S.pt_o]
  have k0 := key S.x0 δr0 δC0 δB0 d0 or0 ov0 oB0 od0
  have k1 := key S.x1 δr1 δC1 δB1 d1 or1 ov1 oB1 od1
  have a_r0 : IsAttachedWithMonodromy J δr0 (Nr.map (mx (inc (S.le S.x0))).B) r :=
    (hA.ext E E (S.fld S.x0) (le_refl E) (S.le S.x0) n lr δr δr0 Nr J inferInstance mr tr or0 r).1 ar
  have a_ψ0 : IsAttachedWithMonodromy 0 δB0 0 (dgL ψ) := by
    have := (hA.ext E E (S.fld S.x0) (le_refl E) (S.le S.x0) n' lB δB δB0 0 0 inferInstance (isMon_zero _)
      zero_hasType_zero oB0 _).1 aψ
    rwa [Matrix.map_zero _ (map_zero _)] at this
  have t_r0 := hMo.tymap n _ _ (inc (S.le S.x0)) J Nr tr
  have L0 := t3 hT (S.le S.x0) δr0 δC0 δB0 d0 (Nr.map (mx (inc (S.le S.x0))).B) 0 0 J 0 0 r (dgL c) (dgL ψ)
    rc τ k0.1 k0.2 t_r0 zero_hasType_zero zero_hasType_zero a_r0 ac a_ψ0 i1 i2 hMo
  simp only [zero_kronecker_eq_zero, kronecker_zero_eq_zero, add_zero] at L0
  have iso0' : IsSmoothlyIsomorphicPhiN δC0.A0.val (NC.map (mx (S.pt S.x0)).B) (k₀ • reindexKroneckerOne e δr0.A0.val)
      (reindexKroneckerOne e (Nr.map (mx (inc (S.le S.x0))).B)) := by rw [ov0.2.1, or0.2.1]; exact iso0
  have sw0 := hW.one (OE (S.fld S.x0)) n a m n' e δr0.A0.val (Nr.map (mx (inc (S.le S.x0))).B) δC0.A0.val
    (NC.map (mx (S.pt S.x0)).B) δB0.A0.val k₀ iso0'
  rw [← k0.1] at sw0
  have c0 := (hB.N.fin (S.fld S.x0) inferInstance).1
  obtain ⟨d12, e12, -⟩ := hT.ex E n m lr lC _ (inc (S.le S.x0)) δr0 δC0 c0
  have m_r0 : IsMon δr0 (Nr.map (mx (inc (S.le S.x0))).B) :=
    hMo.map E n lr _ _ _ _ (inc (S.le S.x0)) δr δr0 Nr or0.2.1 mr
  have mo1 := hT.mon E n m lr lC _ _ δr0 δC0 d12 _ 0 e12 m_r0 (isMon_zero _)
  have mo2 := hT.mon E (n * m) n' (tensorProductWeights₂ lr lC) lB _ _ d12 δB0 d0 _ 0 (by rw [k0.1, e12]) mo1 (isMon_zero _)
  simp only [zero_kronecker_eq_zero, kronecker_zero_eq_zero, add_zero] at mo2
  have ty0 := hMo.tykro _ _ _ _ _ _ _ (hMo.tykro _ _ _ _ _ _ _ t_r0 (zero_hasType_zero (n := m))) (zero_hasType_zero (n := n'))
  simp only [zero_kronecker_eq_zero, kronecker_zero_eq_zero, add_zero] at ty0
  have M0 := (hM E (S.fld S.x0) (S.le S.x0) (n * m * n') _ d0 _ _ _ τ inferInstance mo2 ty0 sw0).2 L0
  have mA1 := hT.mon E n m lr lC A S.o δrA δC dA12 0 NC eA12 (isMon_zero _) mC
  have mA := hT.mon E (n * m) n' (tensorProductWeights₂ lr lC) lB A S.o dA12 δBA dA _ 0 eA mA1 (isMon_zero _)
  simp only [zero_kronecker_eq_zero, kronecker_zero_eq_zero, zero_add, add_zero] at mA
  have tA := hMo.tykro _ _ _ _ _ _ _ (hMo.tykro _ _ _ _ _ _ _ (zero_hasType_zero (n := n)) tC) (zero_hasType_zero (n := n'))
  simp only [zero_kronecker_eq_zero, kronecker_zero_eq_zero, zero_add, add_zero] at tA
  have tA' := hMo.typeRank _ A _ _ _ nF rkF tA
  have F1 := hA.fam E (n * m * n') _ A S dA _ _ S.x0 S.x1 d0 d1 mA tA' od0 od1 τ (by
    simpa only [map_kronecker_eq, Matrix.map_one _ (map_zero _) (map_one _)] using M0)
  simp only [map_kronecker_eq, Matrix.map_one _ (map_zero _) (map_one _)] at F1
  have iso1' : IsSmoothlyIsomorphicPhiN δC1.A0.val (NC.map (mx (S.pt S.x1)).B) (k₁ • reindexKroneckerOne e' δB1.A0.val)
      (reindexKroneckerOne e' (NB.map (mx (inc (S.le S.x1))).B)) := by rw [ov1.2.1, oB1.2.1]; exact iso1
  have sw1 := hW.two (OE (S.fld S.x1)) n b m n' e' δr1.A0.val δC1.A0.val (NC.map (mx (S.pt S.x1)).B)
    δB1.A0.val (NB.map (mx (inc (S.le S.x1))).B) k₁ iso1'
  rw [← k1.1] at sw1
  have c1 := (hB.N.fin (S.fld S.x1) inferInstance).1
  obtain ⟨d12', e12', -⟩ := hT.ex E n m lr lC _ (inc (S.le S.x1)) δr1 δC1 c1
  have m_B1 : IsMon δB1 (NB.map (mx (inc (S.le S.x1))).B) :=
    hMo.map E n' lB _ _ _ _ (inc (S.le S.x1)) δB δB1 NB oB1.2.1 mB
  have mo1' := hT.mon E n m lr lC _ _ δr1 δC1 d12' 0 0 e12' (isMon_zero _) (isMon_zero _)
  have mo2' := hT.mon E (n * m) n' (tensorProductWeights₂ lr lC) lB _ _ d12' δB1 d1 _ _ (by rw [k1.1, e12']) mo1' m_B1
  simp only [zero_kronecker_eq_zero, kronecker_zero_eq_zero, add_zero, zero_add] at mo2'
  have t_B1 := hMo.tymap n' _ _ (inc (S.le S.x1)) J' NB tB
  have ty1 := hMo.tykro _ _ _ _ _ _ _ (hMo.tykro _ _ _ _ _ _ _ (zero_hasType_zero (n := n)) (zero_hasType_zero (n := m))) t_B1
  simp only [zero_kronecker_eq_zero, kronecker_zero_eq_zero, add_zero, zero_add] at ty1
  have ty1' := hMo.typeRank _ _ _ _ _ nB rkB ty1
  have M1 := (hM E (S.fld S.x1) (S.le S.x1) (n * m * n') _ d1 _ _ _ τ inferInstance mo2' ty1' sw1).1 F1
  have a_χ1 : IsAttachedWithMonodromy 0 δr1 0 (dgL χ) := by
    have := (hA.ext E E (S.fld S.x1) (le_refl E) (S.le S.x1) n lr δr δr1 0 0 inferInstance (isMon_zero _)
      zero_hasType_zero or1 _).1 aχ
    rwa [Matrix.map_zero _ (map_zero _)] at this
  have a_B1 : IsAttachedWithMonodromy J' δB1 (NB.map (mx (inc (S.le S.x1))).B) B :=
    (hA.ext E E (S.fld S.x1) (le_refl E) (S.le S.x1) n' lB δB δB1 NB J' inferInstance mB tB oB1 B).1 aB
  have a_c1 : IsAttachedWithMonodromy 0 δC1 0 (dgL c) := by
    have := hA.fam E m lC A S δC 0 0 S.x0 S.x1 δC0 δC1 (isMon_zero _) zero_hasType_zero ov0 ov1 (dgL c) (by
      rwa [Matrix.map_zero _ (map_zero _)])
    rwa [Matrix.map_zero _ (map_zero _)] at this
  have R1 := t3 hT (S.le S.x1) δr1 δC1 δB1 d1 0 0 (NB.map (mx (inc (S.le S.x1))).B) 0 0 J' (dgL χ) (dgL c) B
    xc τ' k1.1 k1.2 zero_hasType_zero zero_hasType_zero t_B1 a_χ1 a_c1 a_B1 i3 i4 hMo
  simp only [zero_kronecker_eq_zero, kronecker_zero_eq_zero, add_zero, zero_add] at R1
  have R1' := isAttachedWithMonodromy_of_rkJ_eq (p := p) hR nB rkB R1
  exact hA.uq E (S.fld S.x1) (S.le S.x1) (n * m * n') _ d1 _ _ τ τ' inferInstance ty1' M1 R1'
end AttachedDatumChain
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace RestrictionCrystallineCopies
open AttachedMonodromyNilpotent CopiesHodgeTateIntegral CrystallineCharacterDatum TripleTensorAttached DatumOnCurveAndPoint AttachedDatumChain
variable {n : ℕ}
theorem htRes (hN : T.SemistableRepLaws p) {H H' : Subgroup (Γ p)} {ρ : LRep p n} (hs : SSt H ρ) (le : H' ≤ H)
    (ho : IsOpen (H' : Set (Γ p))) {γ : Γ p} {M : Multiset ℤ} (h : HasHT H ρ γ M) : HasHT H' ρ γ M := by
  have hL := PadicHodge.local_admissibility_laws (p := p)
  have e := hL.res n H H' ρ ρ 1 1 ho (fun g hg => by simpa using le hg) (fun g _ => by simp)
  exact ((e.2.2.2.1 (hL.hodgeTateOfDeRham n H ρ (hN.dR n H ρ hs))).2 γ M).1 (by simpa using h)
theorem crysRes {H H' : Subgroup (Γ p)} {ρ : LRep p n} (hc : Crys H ρ) (le : H' ≤ H)
    (ho : IsOpen (H' : Set (Γ p))) : Crys H' ρ :=
  crys_conj (PadicHodge.local_admissibility_laws (p := p)) 1 ho le (fun g _ => by simp) hc
theorem reindexKroneckerOne_monodromy_frobenius {A : Type} [CommRing A] [Algebra ℤ_[p] A] {a m : ℕ} (e : Fin n × Fin a ≃ Fin m)
    {N A0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (h : N * A0 = (p : BmaxPlusWithCoefficients p A) • (A0 * N.map (fB A))) :
    reindexKroneckerOne e N * reindexKroneckerOne e A0 = (p : BmaxPlusWithCoefficients p A) • (reindexKroneckerOne e A0 * (reindexKroneckerOne e N).map (fB A)) := by
  rw [← copies_mul, h, reindexKroneckerOne_smul, copies_map₂, copies_mul]
end RestrictionCrystallineCopies
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace BoundedWeightSwap
open AttachedMonodromyNilpotent CopiesHodgeTateIntegral CrystallineCharacterDatum TripleTensorAttached DatumOnCurveAndPoint AttachedDatumChain RestrictionCrystallineCopies

set_option maxHeartbeats 4000000 in
theorem semistableSwapBoundedWeights_of_laws (hS : T.StartN p) (hRb : T.Reb p) (hA : T.AttachedDatumLaws p) (hT : T.DatumTensorProducts p) (hM : T.Move p)
    (hW : T.KroneckerSwaps p) (hTri : T.Tri p) (hMo : T.MonodromyTypeBasicLaws p) (hR : T.OrbitConnectedBasicLaws p) (hWD : T.WeilDeligneLaws p) (hN : T.SemistableRepLaws p) :
    T.SemistableSwapBoundedWeights p := by
  intro n n' a b h H r B J J' wr wB ir iB tr tB han hab
  classical
  have nJ := isNilpotent_of_monodromyType hWD tr
  have nJ' := isNilpotent_of_monodromyType hWD tB
  have hm : a * n = b * n' := by simpa [rank_pow_zero_eq] using hab 0
  obtain ⟨Er, _, lr, δr, Nr, mr, tNr, ar⟩ := hS n h H r J wr ir tr
  obtain ⟨EB, _, lB, δB, NB, mB, tNB, aB⟩ := hS n' h H B J' wB iB tB
  have h1 : Er ≤ Er ⊔ EB := le_sup_left
  have h2 : EB ≤ Er ⊔ EB := le_sup_right
  obtain ⟨δr0, er0, -, fr0⟩ := rebase hRb hA hMo h1 δr
  obtain ⟨δB0, eB0, -, fB0⟩ := rebase hRb hA hMo h2 δB
  obtain ⟨ar0, mr0, tr0⟩ := fr0 Nr J r mr tNr ar
  obtain ⟨aB0, mB0, tB0⟩ := fB0 NB J' B mB tNB aB
  obtain ⟨χ, Hχ, cχ, iχ, aχ⟩ := exists_crystalline_diagonal_attached hA hR (le_refl _) δr0
  obtain ⟨ψ, Hψ, cψ, iψ, aψ⟩ := exists_crystalline_diagonal_attached hA hR (le_refl _) δB0
  obtain ⟨Hr, sr, -, -, htr⟩ := hA.real _ _ (le_refl _) n _ δr0 _ J r inferInstance tr0 ar0
  obtain ⟨Hr', sr', -, -, htr'⟩ := hA.real _ _ (le_refl _) n _ δr0 0 0 (dgL χ) inferInstance zero_hasType_zero aχ
  obtain ⟨Hb, sb, -, -, htb⟩ := hA.real _ _ (le_refl _) n' _ δB0 _ J' B inferInstance tB0 aB0
  obtain ⟨Hb', sb', -, -, htb'⟩ := hA.real _ _ (le_refl _) n' _ δB0 0 0 (dgL ψ) inferInstance zero_hasType_zero aψ
  let H' : Subgroup (Γ p) := H ⊓ Hχ ⊓ Hψ ⊓ Hr ⊓ Hr' ⊓ Hb ⊓ Hb'
  have oH' : IsOpen (H' : Set (Γ p)) :=
    ((((((wr.1.1.1.inter cχ.1.1).inter cψ.1.1).inter sr.1.1).inter sr'.1.1).inter sb.1.1).inter sb'.1.1)
  have le1 : H' ≤ H := fun g hg => hg.1.1.1.1.1.1
  have leχ : H' ≤ Hχ := fun g hg => hg.1.1.1.1.1.2
  have leψ : H' ≤ Hψ := fun g hg => hg.1.1.1.1.2
  have ler : H' ≤ Hr := fun g hg => hg.1.1.1.2
  have ler' : H' ≤ Hr' := fun g hg => hg.1.1.2
  have leb : H' ≤ Hb := fun g hg => hg.1.2
  have leb' : H' ≤ Hb' := fun g hg => hg.2
  let m := a * n
  let e : Fin n × Fin a ≃ Fin m := finProdFinEquiv.trans (finCongr (Nat.mul_comm n a))
  let e' : Fin n' × Fin b ≃ Fin m := finProdFinEquiv.trans (finCongr (by show n' * b = a * n; rw [hm, Nat.mul_comm]))
  have nm : IsNilpotent (reindexKroneckerOne e J) := isNilpotent_reindexKroneckerOne e nJ
  have tN' : TyN (reindexKroneckerOne e J) (reindexKroneckerOne e' (NB.map (mx (inc h2)).B)) :=
    hMo.typeRank _ _ _ _ _ (isNilpotent_reindexKroneckerOne e' nJ') (fun i => by rw [hMo.rkc, hMo.rkc, hab i]) (hMo.tycpy _ _ _ e' _ J' (NB.map (mx (inc h2)).B) tB0)
  obtain ⟨E'', _, le, A, _, _, S, G₀, hG⟩ := hTri (Er ⊔ EB) m (reindexKroneckerOne e J) (copiesGL e δr0.A0) (copiesGL e' δB0.A0)
    (reindexKroneckerOne e (Nr.map (mx (inc h1)).B)) (reindexKroneckerOne e' (NB.map (mx (inc h2)).B)) (by simpa [m] using han) nm (isSmoothMatrix_reindexKroneckerOne e δr0.sm) (isSmoothMatrix_reindexKroneckerOne e' δB0.sm)
    (isSmoothMatrix_reindexKroneckerOne e mr0.sm) (isSmoothMatrix_reindexKroneckerOne e' mB0.sm) (reindexKroneckerOne_monodromy_frobenius e mr0.rel) (reindexKroneckerOne_monodromy_frobenius e' mB0.rel)
    (hMo.tycpy _ _ _ e _ J (Nr.map (mx (inc h1)).B) tr0) tN'
  refine ⟨H', χ, ψ, G₀, le1, crysRes cχ leχ oH', integralRep_mono iχ leχ, crysRes cψ leψ oH', integralRep_mono iψ leψ,
    fun γ M => hasHodgeTateWeights_iff_of_common (htRes hN sr ler oH' (htr γ)) (htRes hN sr' ler' oH' (htr' γ)) M,
    fun γ M => hasHodgeTateWeights_iff_of_common (htRes hN sb leb oH' (htb γ)) (htRes hN sb' leb' oH' (htb' γ)) M, fun G hGe hev => ?_⟩
  obtain ⟨lC, δC, NC, k₀, k₁, hlam, mC, tC, iso0, iso1⟩ := hG G hGe hev
  obtain ⟨δC0, ov0⟩ := atPt S δC S.x0
  have := S.fin S.x0
  obtain ⟨c, Hc, cc, ic, ac⟩ := exists_crystalline_diagonal_attached hA hR (S.le S.x0) δC0
  obtain ⟨Hc2, sc2, -, -, htc⟩ := hA.real _ _ (S.le S.x0) m _ δC0 0 0 (dgL c) inferInstance zero_hasType_zero ac
  let H'' : Subgroup (Γ p) := Hc ⊓ Hc2 ⊓ H'
  have oH'' : IsOpen (H'' : Set (Γ p)) := (cc.1.1.inter sc2.1.1).inter oH'
  have l1 : H'' ≤ H' := fun g hg => (Subgroup.mem_inf.1 hg).2
  have l2 : H'' ≤ Hc := fun g hg => (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hg).1).1
  have l3 : H'' ≤ Hc2 := fun g hg => (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hg).1).2
  refine ⟨H'', c, l1, crysRes cc l2 oH'', integralRep_mono ic l2,
    fun γ => ?_, ?_⟩
  · have k := htRes hN sc2 l3 oH'' (htc γ)
    have e2 := congrArg (Multiset.map (fun k : ℕ => (k : ℤ))) (hlam ((γ⁻¹ : Γ p).toAlgHom.comp E''.val))
    simp only [Multiset.map_map, Function.comp_def] at e2
    rw [e2] at k
    exact k
  · intro rc xc τ τ' i1 i2 i3 i4
    obtain ⟨δr'', er'', -, fr''⟩ := rebase hRb hA hMo le δr0
    obtain ⟨δB'', eB'', -, fB''⟩ := rebase hRb hA hMo le δB0
    obtain ⟨ar'', mr'', tr''⟩ := fr'' _ J r mr0 tr0 ar0
    obtain ⟨aB'', mB'', tB''⟩ := fB'' _ J' B mB0 tB0 aB0
    have aχ'' : IsAttachedWithMonodromy 0 δr'' 0 (dgL χ) := by
      have k := (fr'' 0 0 (dgL χ) (isMon_zero _) zero_hasType_zero aχ).1
      rwa [Matrix.map_zero _ (map_zero _)] at k
    have aψ'' : IsAttachedWithMonodromy 0 δB'' 0 (dgL ψ) := by
      have k := (fB'' 0 0 (dgL ψ) (isMon_zero _) zero_hasType_zero aψ).1
      rwa [Matrix.map_zero _ (map_zero _)] at k
    obtain ⟨i₀, hi₀⟩ := (hMo.nil _ _).1 nm
    obtain ⟨i₁, hi₁⟩ := (hMo.nil _ _).1 nJ'
    refine chain hA hR hT hM hW hMo S e e' δr'' δB'' δC _ _ NC J J' (reindexKroneckerOne e J) mr'' mB'' mC tr'' tB'' tC
      ((hMo.nil _ _).2 ⟨i₀, by rw [hMo.rkl, hMo.rankRightBlock, hi₀]; simp⟩)
      ((hMo.nil _ _).2 ⟨i₁, by rw [hMo.rankRightBlock, hi₁]; simp⟩)
      (fun i => by simp only [hMo.rkl, hMo.rankRightBlock, hMo.rkc]; ring)
      (fun i => by
        simp only [hMo.rkl, hMo.rankRightBlock, hMo.rkc]
        have h3 := hab i
        dsimp only [m]
        zify at h3 hm ⊢
        linear_combination (-(n : ℤ) * n') * h3 + ((n : ℤ) * rkJ J' i) * hm)
      k₀ k₁ ?_ ?_ r B χ ψ ar'' aB'' aχ'' aψ'' c δC0 ov0 ac rc xc τ τ' i1 i2 i3 i4
    · rw [er'', matrix_map_periodRing_comp, matrix_map_periodRing_comp, ← copies_map₂, ← copies_map₂]
      exact iso0
    · rw [eB'', matrix_map_periodRing_comp, matrix_map_periodRing_comp, ← copies_map₂, ← copies_map₂]
      exact iso1
end BoundedWeightSwap
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace AttachedDatumChainTwo
open AttachedMonodromyNilpotent CopiesHodgeTateIntegral CrystallineCharacterDatum TripleTensorAttached DatumOnCurveAndPoint

set_option maxHeartbeats 4000000 in
theorem chain2 (hA : T.AttachedDatumLaws p) (hR : T.OrbitConnectedBasicLaws p) (hT : T.DatumTensorProducts p) (hM : T.Move p) (hW : T.TwoFactorSwap p) (hMo : T.MonodromyTypeBasicLaws p)
    {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S : Dom E A) {n : ℕ}
    {lr lC : Sg E → Fin n → ℕ} (δr : Dat lr (inc (le_refl E))) (δ : Dat lC S.o) (δ₀ : Dat lC (inc (S.le S.x0)))
    (Nr : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))) (NC : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A))
    (J : Matrix (Fin n) (Fin n) ℤ) (nJ : IsNilpotent J) (mr : IsMon δr Nr) (mC : IsMon δ NC)
    (tr : TyN J Nr) (tC : TyN J NC) (o₀ : Over (S.pt S.x0) δ δ₀) (k : BmaxPlusWithCoefficients p (OE (S.fld S.x1)))
    (iso : IsSmoothlyIsomorphicPhiN (δ.A0.val.map (mx (S.pt S.x1)).B) (NC.map (mx (S.pt S.x1)).B)
      (k • δr.A0.val.map (mx (inc (S.le S.x1))).B) (Nr.map (mx (inc (S.le S.x1))).B))
    (r C : LRep p n) (χ c : Fin n → Γ p → (Qp p)ˣ) (ar : IsAttachedWithMonodromy J δr Nr r) (aχ : IsAttachedWithMonodromy 0 δr 0 (dgL χ))
    (ac0 : IsAttachedWithMonodromy 0 δ₀ 0 (dgL c)) (aC0 : IsAttachedWithMonodromy J δ₀ (NC.map (mx (S.pt S.x0)).B) C) (τ τ' : LRep p (n * n))
    (i1 : IsTensorOn Set.univ r (dgL c) τ) (i2 : IsTensorOn Set.univ (dgL χ) C τ') :
    OrbitConnected (reindexedKronecker₂ J (1 : Matrix (Fin n) (Fin n) ℤ)) τ τ' := by
  classical
  have := S.fin S.x0
  have := S.fin S.x1
  obtain ⟨δr0, or0⟩ := toPt (S.le S.x0) δr
  obtain ⟨δr1, or1⟩ := toPt (S.le S.x1) δr
  obtain ⟨δx1, ox1⟩ := atPt S δ S.x1
  obtain ⟨δrA, orA⟩ := toCurve S δr
  obtain ⟨dA, eA, gA⟩ := hT.ex E n n lr lC A S.o δrA δ S.coef
  obtain ⟨d0, od0⟩ := atPt S dA S.x0
  obtain ⟨d1, od1⟩ := atPt S dA S.x1
  have key : ∀ x (δrx : Dat lr (inc (S.le x))) (δCx : Dat lC (inc (S.le x)))
      (dx : Dat (tensorProductWeights₂ lr lC) (inc (S.le x))), Over (inc (S.le x)) δr δrx → Over (S.pt x) δ δCx →
      Over (S.pt x) dA dx → dx.A0.val = reindexedKronecker₂ δrx.A0.val δCx.A0.val ∧ dx.γ.val = reindexedKronecker₂ δrx.γ.val δCx.γ.val := by
    intro x δrx δCx dx o1 o2 o4
    constructor
    · rw [o4.2.1, eA, map_kronecker_eq, o1.2.1, o2.2.1, orA.2.1, matrix_map_periodRing_comp, S.pt_o]
    · rw [o4.2.2, gA, map_kronecker_eq, o1.2.2, o2.2.2, orA.2.2, matrix_map_deRham_comp, S.pt_o]
  have k0 := key S.x0 δr0 δ₀ d0 or0 o₀ od0
  have k1 := key S.x1 δr1 δx1 d1 or1 ox1 od1
  have ac1 : IsAttachedWithMonodromy 0 δx1 0 (dgL c) := by
    have h' := hA.fam E n lC A S δ 0 0 S.x0 S.x1 δ₀ δx1 (isMon_zero _) zero_hasType_zero o₀ ox1 (dgL c) (by
      rwa [Matrix.map_zero _ (map_zero _)])
    rwa [Matrix.map_zero _ (map_zero _)] at h'
  have ar1 : IsAttachedWithMonodromy J δr1 (Nr.map (mx (inc (S.le S.x1))).B) r :=
    (hA.ext E E (S.fld S.x1) (le_refl E) (S.le S.x1) n lr δr δr1 Nr J inferInstance mr tr or1 r).1 ar
  have tr1 := hMo.tymap n _ _ (inc (S.le S.x1)) J Nr tr
  have L1 := hT.attachedTensor₂ E (S.fld S.x1) (S.le S.x1) n n lr lC δr1 δx1 d1 _ 0 J 0 r (dgL c) τ inferInstance k1.1 k1.2
    tr1 zero_hasType_zero ar1 ac1 i1
  simp only [kronecker_zero_eq_zero, add_zero] at L1
  have iso' : IsSmoothlyIsomorphicPhiN δx1.A0.val (NC.map (mx (S.pt S.x1)).B) (k • δr1.A0.val) (Nr.map (mx (inc (S.le S.x1))).B) := by
    rw [ox1.2.1, or1.2.1]; exact iso
  have sw := hW (OE (S.fld S.x1)) n δr1.A0.val (Nr.map (mx (inc (S.le S.x1))).B) δx1.A0.val
    (NC.map (mx (S.pt S.x1)).B) k iso'
  rw [← k1.1] at sw
  have mr1 : IsMon δr1 (Nr.map (mx (inc (S.le S.x1))).B) :=
    hMo.map E n lr _ _ _ _ (inc (S.le S.x1)) δr δr1 Nr or1.2.1 mr
  have mo1 := hT.mon E n n lr lC _ _ δr1 δx1 d1 _ 0 k1.1 mr1 (isMon_zero _)
  simp only [kronecker_zero_eq_zero, add_zero] at mo1
  have ty1 := hMo.tykro _ _ _ _ _ _ _ tr1 (zero_hasType_zero (n := n))
  simp only [kronecker_zero_eq_zero, add_zero] at ty1
  have M1 := (hM E (S.fld S.x1) (S.le S.x1) (n * n) _ d1 _ _ _ τ inferInstance mo1 ty1 sw).2 L1
  have mA := hT.mon E n n lr lC A S.o δrA δ dA 0 NC eA (isMon_zero _) mC
  simp only [zero_kronecker_eq_zero, zero_add] at mA
  have tA := hMo.tykro _ _ _ _ _ _ _ (zero_hasType_zero (n := n)) tC
  simp only [zero_kronecker_eq_zero, zero_add] at tA
  have nK : IsNilpotent (reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) ℤ) J) := by
    obtain ⟨i₀, hi₀⟩ := (hMo.nil _ _).1 nJ
    exact (hMo.nil _ _).2 ⟨i₀, by rw [hMo.rankRightBlock, hi₀]; simp⟩
  have rk : ∀ i, rkJ (reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) ℤ) J) i = rkJ (reindexedKronecker₂ J (1 : Matrix (Fin n) (Fin n) ℤ)) i :=
    fun i => by rw [hMo.rankRightBlock, hMo.rkl]
  have tA' := hMo.typeRank _ A _ _ _ nK rk tA
  have F0 := hA.fam E (n * n) _ A S dA _ _ S.x1 S.x0 d1 d0 mA tA' od1 od0 τ (by
    simpa only [map_kronecker_eq, Matrix.map_one _ (map_zero _) (map_one _)] using M1)
  simp only [map_kronecker_eq, Matrix.map_one _ (map_zero _) (map_one _)] at F0
  have aχ0 : IsAttachedWithMonodromy 0 δr0 0 (dgL χ) := by
    have h' := (hA.ext E E (S.fld S.x0) (le_refl E) (S.le S.x0) n lr δr δr0 0 0 inferInstance (isMon_zero _)
      zero_hasType_zero or0 _).1 aχ
    rwa [Matrix.map_zero _ (map_zero _)] at h'
  have tC0 := hMo.tymap n _ _ (S.pt S.x0) J NC tC
  have R0 := hT.attachedTensor₂ E (S.fld S.x0) (S.le S.x0) n n lr lC δr0 δ₀ d0 0 _ 0 J (dgL χ) C τ' inferInstance k0.1 k0.2
    zero_hasType_zero tC0 aχ0 aC0 i2
  simp only [zero_kronecker_eq_zero, zero_add] at R0
  have R0' := isAttachedWithMonodromy_of_rkJ_eq (p := p) hR nK rk R0
  have ty1' := hMo.tykro _ _ _ _ _ _ _ (zero_hasType_zero (n := n)) tC0
  simp only [zero_kronecker_eq_zero, zero_add] at ty1'
  have ty0 := hMo.typeRank _ _ _ _ _ nK rk ty1'
  exact hA.uq E (S.fld S.x0) (S.le S.x0) (n * n) _ d0 _ _ τ τ' inferInstance ty0 F0 R0'
end AttachedDatumChainTwo
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
namespace T
variable (p : ℕ) [Fact p.Prime]
def BaseL3 : Prop := ∀ (ι : Type) [Fintype ι] (n : ℕ) (H : Subgroup (Γ p)) (r : ι → LRep p n)
  (J : Matrix (Fin n) (Fin n) ℤ), 0 < n → IsNilpotent J → IsOpen (H : Set (Γ p)) →
  (∀ k, SSt H (r k) ∧ IsIntegralRepOn H (r k) ∧ TyL J H (r k)) →
  ∃ (H' : Subgroup (Γ p)) (χ : ι → Fin n → Γ p → (Qp p)ˣ) (G₀ : ℕ), H' ≤ H ∧
    (∀ k, Crys H' (dgL (χ k)) ∧ IsIntegralRepOn H' (dgL (χ k)) ∧ ∀ γ M, HasHT H' (r k) γ M ↔ HasHT H' (dgL (χ k)) γ M) ∧
    ∀ G ≥ G₀, Even G → ∃ (H'' : Subgroup (Γ p)) (c : Fin n → Γ p → (Qp p)ˣ) (C : LRep p n)
      (J' : Matrix (Fin n) (Fin n) ℤ), H'' ≤ H' ∧ Crys H'' (dgL c) ∧ IsIntegralRepOn H'' (dgL c) ∧
      (∀ γ, HasHT H'' (dgL c) γ (Finset.univ.val.map fun i : Fin n => ((i.val * G : ℕ) : ℤ))) ∧
      IsRealisedByMonodromyDatum H'' C J' G ∧ (∀ i, rkJ J' i = rkJ J i) ∧
      ∀ k (τ τ' : LRep p (n * n)), IsTensorOn Set.univ (r k) (dgL c) τ → IsTensorOn Set.univ (dgL (χ k)) C τ' →
        OrbitConnected (reindexedKronecker₂ J 1) τ τ'
end T
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace T
variable (p)
def WeilDeligneOfDiagonalFrobenius : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m : ℕ) (lam : Sg E → Fin m → ℕ)
  (δ : Dat lam (inc (le_refl E))) (N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))) (F : ℕ) [NeZero F]
  (ε : ZMod F → AinfWithCoefficients p (OE E)) (α : ZMod F → Fin m → OE E) (ν : ZMod F → Matrix (Fin m) (Fin m) (OE E))
  (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin m) (OE E)) (f : ℕ), Eps E F ε →
  δ.A0.val = ∑ ψ, rB p _ (ε ψ) • Matrix.diagonal (fun l => aB _ (α ψ l)) →
  N = ∑ ψ, rB p _ (ε ψ) • (ν ψ).map (aB _) → (∀ h ∈ H, ∀ ψ, (mσ _ h).R (ε ψ) = ε ψ) → GalN δ N H ρ →
  EichlerShimuraIwahori.ResidueFieldDegreeDivides H f → F ∣ f ∧ ∃ (r : Γ p → Matrix (Fin m) (Fin m) (Qp p)) (N₀ : Matrix (Fin m) (Fin m) (Qp p))
    (Y : GL (Fin m) (Qp p)), IsWeilDeligneRepOf H (toL ρ) r N₀ ∧
    (∀ g ∈ H, Deg g 0 f → Y⁻¹.val * r g * Y.val =
      (Matrix.diagonal fun l => ((∏ ψ, α ψ l : OE E) : Qp p)) ^ (f / F)) ∧
    Y⁻¹.val * N₀ * Y.val = (ν 0).map fun x : OE E => (x : Qp p)
end T
end
end SemistableCompatibility
end
