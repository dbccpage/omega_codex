import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ClosedAndOpen
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodRingInjectivity
section

open scoped Matrix
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace FirstBlockPeriod
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def blk {A : Type} [CommRing A] [Algebra ℤ_[p] A] {m m' : ℕ} (ρ : Γ p → Matrix (Fin m) (Fin m) A)
    (ρ' : Γ p → Matrix (Fin m') (Fin m') A) (j : ℤ) (h : Γ p) : Matrix (Fin (m + m')) (Fin (m + m')) A :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (ρ h) 0 0 (cyclotomicTwist₂ j ρ' h))

def emb {m m' i : ℕ} (s : Sub m i) : Sub (m + m') i :=
  ⟨s.1.map (Fin.castAddEmb m'), by rw [Finset.card_map]; exact s.2⟩

theorem emb_inj {m m' i : ℕ} : Function.Injective (emb (m' := m') (m := m) (i := i)) := by
  intro s u h
  apply Subtype.ext
  have := congrArg Subtype.val h
  exact Finset.map_injective _ this

theorem orderEmbedding_emb {m m' i : ℕ} (s : Sub m i) (a : Fin i) :
    (emb (m' := m') s).1.orderEmbOfFin (emb (m' := m') s).2 a = Fin.castAdd m' (s.1.orderEmbOfFin s.2 a) := by
  have := Finset.orderEmbOfFin_unique (emb (m' := m') s).2 (f := fun a => Fin.castAdd m' (s.1.orderEmbOfFin s.2 a))
    (fun x => by
      simp only [emb, Finset.mem_map]
      exact ⟨_, Finset.orderEmbOfFin_mem _ _ _, rfl⟩)
    (fun a b hab => by
      simp only [Fin.lt_def, Fin.val_castAdd]
      exact (s.1.orderEmbOfFin s.2).strictMono hab)
  rw [← this]

theorem blk_cast {A : Type} [CommRing A] [Algebra ℤ_[p] A] {m m' : ℕ} (ρ : Γ p → Matrix (Fin m) (Fin m) A)
    (ρ' : Γ p → Matrix (Fin m') (Fin m') A) (j : ℤ) (h : Γ p) (a b : Fin m) :
    blk ρ ρ' j h (Fin.castAdd m' a) (Fin.castAdd m' b) = ρ h a b := by
  simp [blk, Matrix.reindex_apply, Matrix.submatrix_apply]

theorem cmp_blk {A : Type} [CommRing A] [Algebra ℤ_[p] A] {m m' i : ℕ} (ρ : Γ p → Matrix (Fin m) (Fin m) A)
    (ρ' : Γ p → Matrix (Fin m') (Fin m') A) (j : ℤ) (h : Γ p) (s u : Sub m i) :
    cmp i (blk ρ ρ' j h) (emb s) (emb u) = cmp i (ρ h) s u := by
  unfold cmp
  congr 1
  ext a b
  simp only [Matrix.submatrix_apply, orderEmbedding_emb, blk_cast]

theorem emb_of {m m' i : ℕ} (t : Sub (m + m') i) (ht : ¬ ∃ a ∈ t.1, m ≤ a.val) : ∃ s : Sub m i, emb s = t := by
  simp only [not_exists, not_and, not_le] at ht
  have key : (Finset.univ.filter fun a : Fin m => Fin.castAdd m' a ∈ t.1).map (Fin.castAddEmb m') = t.1 := by
    ext b
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hb
      refine ⟨⟨b.val, ht b hb⟩, ?_, ?_⟩
      · have : Fin.castAdd m' (⟨b.val, ht b hb⟩ : Fin m) = b := Fin.ext rfl
        rw [this]; exact hb
      · exact Fin.ext rfl
  refine ⟨⟨_, ?_⟩, Subtype.ext key⟩
  have := congrArg Finset.card key
  rw [Finset.card_map] at this
  exact this.trans t.2

theorem per_res {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {m m' i g : ℕ}
    (ρ : Γ p → Matrix (Fin m) (Fin m) (OE E)) (ρ' : Γ p → Matrix (Fin m') (Fin m') (OE E))
    (η : Γ p → (OE E)ˣ) (k : Sg E → ℕ) (j : ℤ) (x : Sub (m + m') i → BmaxPlusWithCoefficients p (OE E))
    (hx : Per H (twistedExteriorPower₂ i (blk ρ ρ' j) η) (AlgHom.id ℤ_[p] (OE E)) g k x)
    (h0 : ∀ s : Sub (m + m') i, (∃ a ∈ s.1, m ≤ a.val) → x s = 0) :
    Per H (twistedExteriorPower₂ i ρ η) (AlgHom.id ℤ_[p] (OE E)) g k (fun s => x (emb s)) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨fun s => h1 _, fun h hh => ?_, fun σ s => h3 σ _⟩
  funext s
  have e := congrFun (h2 h hh) (emb s)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply] at e ⊢
  rw [← e]
  refine Fintype.sum_of_injective (emb (m' := m')) emb_inj _ _ ?_ ?_
  · intro t ht
    have : ∃ a ∈ t.1, m ≤ a.val := by
      by_contra hc
      obtain ⟨s', hs'⟩ := emb_of t hc
      exact ht ⟨s', hs'⟩
    rw [h0 t this, map_zero, mul_zero]
  · intro u
    simp only [twistedExteriorPower₂, Matrix.smul_apply, cmp_blk]

theorem per_res_ne {E : PadicCoeffField p} {m m' i : ℕ} (x : Sub (m + m') i → BmaxPlusWithCoefficients p (OE E)) (hx : x ≠ 0)
    (h0 : ∀ s : Sub (m + m') i, (∃ a ∈ s.1, m ≤ a.val) → x s = 0) : (fun s : Sub m i => x (emb s)) ≠ 0 := by
  intro hz
  apply hx
  funext t
  by_cases ht : ∃ a ∈ t.1, m ≤ a.val
  · exact h0 t ht
  · obtain ⟨s, rfl⟩ := emb_of t ht
    exact congrFun hz s


section
variable {A : Type} [CommRing A] {ι : Type} [DecidableEq ι]

theorem dvd_iff_map (c : A) (M : Matrix ι ι A) :
    (∀ a b, c ∣ (M - 1) a b) ↔ M.map (Ideal.Quotient.mk (Ideal.span {c})) = 1 := by
  have e : M.map (Ideal.Quotient.mk (Ideal.span {c})) = 1 ↔
      (M - 1).map (Ideal.Quotient.mk (Ideal.span {c})) = 0 := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), sub_eq_zero]
  rw [e]
  constructor
  · intro h
    ext a b
    simp only [Matrix.map_apply, Matrix.zero_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (h a b))
  · intro h a b
    have := congrFun (congrFun h a) b
    simp only [Matrix.map_apply, Matrix.zero_apply] at this
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 this)

theorem dvd_iff_one (c x : A) : c ∣ x - 1 ↔ Ideal.Quotient.mk (Ideal.span {c}) x = 1 := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {c})), ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

theorem dvd_iff_unit (c : A) (u : Aˣ) : c ∣ (u : A) - 1 ↔ Ideal.Quotient.mk (Ideal.span {c}) (u : A) = 1 := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {c})), ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

end

theorem chr_of {A : Type} [CommRing A] {H : Subgroup (Γ p)} {η : Γ p → Aˣ}
    (h : Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((η h : Aˣ) : A))) :
    η 1 = 1 ∧ (∀ a ∈ H, ∀ b ∈ H, η (a * b) = η a * η b) ∧
      ∀ k : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H → (p : A) ^ k ∣ ((η g : Aˣ) : A) - 1 := by
  refine ⟨Units.ext ?_, fun a ha b hb => Units.ext ?_, fun k => ?_⟩
  · have := congrFun (congrFun h.one 0) 0
    simpa using this
  · have := congrFun (congrFun (h.mul a ha b hb) 0) 0
    simpa [Matrix.diagonal_mul_diagonal] using this
  · obtain ⟨U, hU, hg⟩ := h.cts k
    exact ⟨U, hU, fun g hg1 hg2 => by simpa using hg g hg1 hg2 0 0⟩

theorem isContinuousRep_exteriorPowerTwist {A : Type} [CommRing A] {H : Subgroup (Γ p)} {m : ℕ} (i : ℕ) {V : Γ p → Matrix (Fin m) (Fin m) A}
    {η : Γ p → Aˣ} (hV : Rp H V) (hη : Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((η h : Aˣ) : A))) :
    Rp H (twistedExteriorPower₂ i V η) := by
  obtain ⟨e1, e2, e3⟩ := chr_of hη
  refine ⟨hV.op, ?_, fun a ha b hb => ?_, fun k => ?_⟩
  · simp only [twistedExteriorPower₂, e1, hV.one, inv_one, Units.val_one, one_smul, compound_laws.one]
  · simp only [twistedExteriorPower₂, e2 a ha b hb, hV.mul a ha b hb, compound_laws.mul, mul_inv_rev, Units.val_mul]
    rw [smul_mul_smul_comm, mul_comm]
  · obtain ⟨U1, o1, h1⟩ := hV.cts k
    obtain ⟨U2, o2, h2⟩ := e3 k
    refine ⟨U1 ⊓ U2, by rw [Subgroup.coe_inf]; exact o1.inter o2, fun g hg hgH => ?_⟩
    have m1 := (dvd_iff_map _ _).1 (h1 g hg.1 hgH)
    have m2 := (dvd_iff_unit _ _).1 (h2 g hg.2 hgH)
    apply (dvd_iff_map _ _).2
    set q := Ideal.Quotient.mk (Ideal.span {(p : A) ^ k})
    have m3 : q (((η g)⁻¹ : Aˣ) : A) = 1 := by
      have : q (((η g)⁻¹ : Aˣ) : A) * q ((η g : Aˣ) : A) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      rwa [m2, mul_one] at this
    have m4 := compound_laws.map A _ q m i (V g)
    rw [m1, compound_laws.one] at m4
    ext s u
    have := congrFun (congrFun m4 s) u
    simp only [Matrix.map_apply] at this ⊢
    simp only [twistedExteriorPower₂, Matrix.smul_apply, smul_eq_mul, map_mul, m3, one_mul]
    rw [← this, Matrix.one_apply]

theorem cyclotomicCharacterUnit_one : chU (1 : Γ p) = 1 := map_one (cyclotomicCharacter (Qp p) p)

theorem cyclotomicCharacterUnit_mul₂ (a b : Γ p) : chU (a * b) = chU a * chU b :=
  map_mul (cyclotomicCharacter (Qp p) p) a.toRingEquiv b.toRingEquiv

theorem continuous_cyclotomicCharacterUnit : Continuous (fun g : Γ p => chU g) := by
  have := cyclotomicCharacter.continuous p ℚ_[p] (Qp p)
  convert this using 1
  funext g
  show cyclotomicCharacter (Qp p) p g.toRingEquiv = cyclotomicCharacter (Qp p) p (MulSemiringAction.toRingAut _ _ g)
  congr 1

theorem exists_open_p_pow_dvd_cyclotomicCharacter_zpow_sub_one (j : ℤ) (k : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, (p : ℤ_[p]) ^ k ∣ ((chU g ^ j : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
  have hf : Continuous (fun g : Γ p => ((chU g ^ j : ℤ_[p]ˣ) : ℤ_[p])) :=
    Units.continuous_val.comp ((continuous_zpow j).comp continuous_cyclotomicCharacterUnit)
  have h1 : ((chU (1 : Γ p) ^ j : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by rw [cyclotomicCharacterUnit_one, one_zpow, Units.val_one]
  have hr : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hn := hf.continuousAt (x := 1) |>.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr)
  obtain ⟨K, hK, hsub⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hn
  refine ⟨K.fixingSubgroup, K.fixingSubgroup_isOpen, fun g hg => ?_⟩
  have := hsub hg
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, h1] at this
  exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ k).1 this)

section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem cyclotomicTwist_one {ι : Type} [DecidableEq ι] [Fintype ι] (j : ℤ) (V : Γ p → Matrix ι ι A) (h1 : V 1 = 1) :
    cyclotomicTwist₂ j V 1 = 1 := by
  simp [cyclotomicTwist₂, cyclotomicCharacterUnit_one, h1]

theorem cyclotomicTwist_mul {ι : Type} [Fintype ι] (j : ℤ) (V : Γ p → Matrix ι ι A) (a b : Γ p) (h : V (a * b) = V a * V b) :
    cyclotomicTwist₂ j V (a * b) = cyclotomicTwist₂ j V a * cyclotomicTwist₂ j V b := by
  simp only [cyclotomicTwist₂, cyclotomicCharacterUnit_mul₂, mul_zpow, Units.val_mul, map_mul, h]
  rw [smul_mul_smul_comm]

theorem isContinuousRep_blockSum_twist {H : Subgroup (Γ p)} {m m' : ℕ} {ρ : Γ p → Matrix (Fin m) (Fin m) A}
    {ρ' : Γ p → Matrix (Fin m') (Fin m') A} (j : ℤ) (hρ : Rp H ρ) (hρ' : Rp H ρ') : Rp H (FirstBlockPeriod.blk ρ ρ' j) := by
  refine ⟨hρ.op, ?_, fun a ha b hb => ?_, fun k => ?_⟩
  · simp only [FirstBlockPeriod.blk, hρ.one, cyclotomicTwist_one j ρ' hρ'.one, Matrix.fromBlocks_one]
    simp
  · simp only [FirstBlockPeriod.blk, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
      hρ.mul a ha b hb, cyclotomicTwist_mul j ρ' a b (hρ'.mul a ha b hb)]
    simp
  · obtain ⟨U1, o1, h1⟩ := hρ.cts k
    obtain ⟨U2, o2, h2⟩ := hρ'.cts k
    obtain ⟨U3, o3, h3⟩ := exists_open_p_pow_dvd_cyclotomicCharacter_zpow_sub_one (p := p) j k
    refine ⟨U1 ⊓ U2 ⊓ U3, by simp only [Subgroup.coe_inf]; exact (o1.inter o2).inter o3, fun g hg hgH => ?_⟩
    have m1 := (dvd_iff_map _ _).1 (h1 g hg.1.1 hgH)
    have m2 := (dvd_iff_map _ _).1 (h2 g hg.1.2 hgH)
    have m3 : Ideal.Quotient.mk (Ideal.span {(p : A) ^ k}) (algebraMap ℤ_[p] A ((chU g ^ j : ℤ_[p]ˣ) : ℤ_[p])) = 1 := by
      apply (dvd_iff_one _ _).1
      have := map_dvd (algebraMap ℤ_[p] A) (h3 g hg.2)
      simpa using this
    apply (dvd_iff_map _ _).2
    have m4 : (cyclotomicTwist₂ j ρ' g).map (Ideal.Quotient.mk (Ideal.span {(p : A) ^ k})) = 1 := by
      ext a b
      have := congrFun (congrFun m2 a) b
      simp only [Matrix.map_apply] at this ⊢
      simp only [cyclotomicTwist₂, Matrix.smul_apply, smul_eq_mul, map_mul, m3, one_mul, this]
    have e : (FirstBlockPeriod.blk ρ ρ' j g).map (Ideal.Quotient.mk (Ideal.span {(p : A) ^ k})) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks
          ((ρ g).map (Ideal.Quotient.mk (Ideal.span {(p : A) ^ k}))) 0 0
          ((cyclotomicTwist₂ j ρ' g).map (Ideal.Quotient.mk (Ideal.span {(p : A) ^ k})))) := by
      ext a b
      obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
      obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
      rcases a with a | a <;> rcases b with b | b <;> simp [FirstBlockPeriod.blk]
    rw [e, m1, m4, Matrix.fromBlocks_one]
    simp

end

theorem isContinuousRep_map {A B : Type} [CommRing A] [CommRing B] {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)}
    {V : Γ p → Matrix ι ι A} (f : A →+* B) (hV : Rp H V) : Rp H (fun h => (V h).map f) := by
  refine ⟨hV.op, by simp [hV.one], fun a ha b hb => by simp [hV.mul a ha b hb, Matrix.map_mul], fun k => ?_⟩
  obtain ⟨U, o, h⟩ := hV.cts k
  refine ⟨U, o, fun g hg hgH a b => ?_⟩
  have := map_dvd f (h g hg hgH a b)
  simpa [Matrix.sub_apply, Matrix.one_apply, apply_ite f] using this

theorem per_mono {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι A} {o : OE E →ₐ[ℤ_[p]] A}
    {g : ℕ} {k k' : Sg E → ℕ} {x : ι → BmaxPlusWithCoefficients p A} (hx : Per H V o g k x) (hk : ∀ σ, k' σ ≤ k σ) :
    Per H V o g k' x :=
  ⟨hx.1, hx.2.1, fun σ i => (pow_dvd_pow _ (hk σ)).trans (hx.2.2 σ i)⟩

end
end FirstBlockPeriod
end PeriodModule
end
section

open scoped Matrix Topology
open PadicHodge

namespace PeriodModule
namespace WedgeCloseness
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem isRepL_congr {H : Subgroup (Γ p)} {ρ₁ ρ₂ : LRep p n} (he : ∀ g ∈ H, ρ₁ g = ρ₂ g) (h : IsRepL H ρ₁) :
    IsRepL H ρ₂ := by
  refine ⟨h.1, fun a ha b hb => ?_, h.2.2.congr fun g hg => by simp only [he g hg]⟩
  rw [← he _ (H.mul_mem ha hb), ← he a ha, ← he b hb]
  exact h.2.1 a ha b hb

theorem crys_congr {H : Subgroup (Γ p)} {ρ₁ ρ₂ : LRep p n} (he : ∀ g ∈ H, ρ₁ g = ρ₂ g) (h : Crys H ρ₁) :
    Crys H ρ₂ := by
  obtain ⟨W, hW⟩ := h.2
  refine ⟨isRepL_congr he h.1, W, fun g hg => ?_⟩
  have := hW g hg
  simp only [act, he g hg] at this ⊢
  exact this

theorem frobeniusMatrix_congr₄ {H : Subgroup (Γ p)} {ρ₁ ρ₂ : LRep p n} {f : ℕ} {A : Matrix (Fin n) (Fin n) (Qp p)}
    (he : ∀ g ∈ H, ρ₁ g = ρ₂ g) (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ₁ f A) : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ₂ f A := by
  obtain ⟨W, hW, h2⟩ := h
  refine ⟨W, fun g hg => ?_, h2⟩
  have := hW g hg
  simp only [act, he g hg] at this ⊢
  exact this

theorem deRhamBasis_congr_of_eqOn {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {ρ₁ ρ₂ : LRep p n} {δ : Γ p} {w : Fin n → ℤ}
    (he : ∀ g ∈ H, ρ₁ g = ρ₂ g) (h : PhiModuleTheory.T.DBs ρ₁ δ w) : PhiModuleTheory.T.DBs ρ₂ δ w := by
  obtain ⟨U, M, hU, hM⟩ := h
  refine ⟨U ⊓ H, M, by rw [Subgroup.coe_inf]; exact hU.inter hH, fun g hg => ?_⟩
  rw [← he g hg.2]
  exact hM g hg.1

section lift
open scoped Classical
variable {H : Subgroup (Γ p)} (r : LRep p n) (F : PadicCoeffField p)

def lm (hE : ∀ g ∈ H, ∀ a b, (r g).val a b ∈ F) (hn : ∀ g ∈ H, ∀ a b, ‖(r g).val a b‖ ≤ 1) (g : Γ p) :
    Matrix (Fin n) (Fin n) (OE F) :=
  fun a b => if h : g ∈ H then ⟨(r g).val a b, hE g h a b, hn g h a b⟩ else (1 : Matrix (Fin n) (Fin n) (OE F)) a b

variable {r F}

theorem lm_val (hE : ∀ g ∈ H, ∀ a b, (r g).val a b ∈ F) (hn : ∀ g ∈ H, ∀ a b, ‖(r g).val a b‖ ≤ 1) {g : Γ p}
    (hg : g ∈ H) : (lm r F hE hn g).map (OE F).val = (r g).val := by
  ext a b
  simp [lm, hg]

theorem r_one (hr : IsRepL H r) : r 1 = 1 := by
  have := hr.2.1 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem map_inj' {A B : Matrix (Fin n) (Fin n) (OE F)} (h : A.map (OE F).val = B.map (OE F).val) : A = B :=
  Matrix.map_injective Subtype.val_injective h

theorem map_mul' (A B : Matrix (Fin n) (Fin n) (OE F)) :
    (A * B).map (OE F).val = A.map (OE F).val * B.map (OE F).val := by
  ext a b
  simp [Matrix.mul_apply]

theorem lm_mul (hr : IsRepL H r) (hE : ∀ g ∈ H, ∀ a b, (r g).val a b ∈ F) (hn : ∀ g ∈ H, ∀ a b, ‖(r g).val a b‖ ≤ 1)
    {a b : Γ p} (ha : a ∈ H) (hb : b ∈ H) : lm r F hE hn (a * b) = lm r F hE hn a * lm r F hE hn b := by
  apply map_inj'
  rw [map_mul', lm_val hE hn (H.mul_mem ha hb), lm_val hE hn ha, lm_val hE hn hb, hr.2.1 a ha b hb, Units.val_mul]

theorem lm_one (hr : IsRepL H r) (hE : ∀ g ∈ H, ∀ a b, (r g).val a b ∈ F) (hn : ∀ g ∈ H, ∀ a b, ‖(r g).val a b‖ ≤ 1) :
    lm r F hE hn 1 = 1 := by
  apply map_inj'
  rw [lm_val hE hn H.one_mem, r_one hr, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]

def lg (hr : IsRepL H r) (hE : ∀ g ∈ H, ∀ a b, (r g).val a b ∈ F) (hn : ∀ g ∈ H, ∀ a b, ‖(r g).val a b‖ ≤ 1)
    (g : Γ p) : GL (Fin n) (OE F) :=
  if h : g ∈ H then
    ⟨lm r F hE hn g, lm r F hE hn g⁻¹,
      by rw [← lm_mul hr hE hn h (H.inv_mem h), mul_inv_cancel, lm_one hr hE hn],
      by rw [← lm_mul hr hE hn (H.inv_mem h) h, inv_mul_cancel, lm_one hr hE hn]⟩
  else 1

theorem lg_val_eq_lm (hr : IsRepL H r) (hE : ∀ g ∈ H, ∀ a b, (r g).val a b ∈ F)
    (hn : ∀ g ∈ H, ∀ a b, ‖(r g).val a b‖ ≤ 1) {g : Γ p} (hg : g ∈ H) : (lg hr hE hn g).val = lm r F hE hn g := by
  simp [lg, hg]

theorem toQpBarRep_integralModel (hr : IsRepL H r) (hE : ∀ g ∈ H, ∀ a b, (r g).val a b ∈ F)
    (hn : ∀ g ∈ H, ∀ a b, ‖(r g).val a b‖ ≤ 1) : ∀ g ∈ H, toL (lg hr hE hn) g = r g := by
  intro g hg
  apply Units.ext
  change (lg hr hE hn g).val.map (OE F).val = _
  rw [lg_val_eq_lm hr hE hn hg, lm_val hE hn hg]

theorem rp_lg_val (hr : IsRepL H r) (hE : ∀ g ∈ H, ∀ a b, (r g).val a b ∈ F)
    (hn : ∀ g ∈ H, ∀ a b, ‖(r g).val a b‖ ≤ 1) : Rp H (fun g => (lg hr hE hn g).val) := by
  refine ⟨hr.1, by rw [lg_val_eq_lm hr hE hn H.one_mem, lm_one hr hE hn], fun a ha b hb => ?_, fun k => ?_⟩
  · simp only [lg_val_eq_lm hr hE hn (H.mul_mem ha hb), lg_val_eq_lm hr hE hn ha, lg_val_eq_lm hr hE hn hb, lm_mul hr hE hn ha hb]
  · have hc : ContinuousAt (fun g => (r g).val) 1 := hr.2.2.continuousAt (hr.1.mem_nhds H.one_mem)
    have r1 : (r 1).val = 1 := by rw [r_one hr, Units.val_one]
    have hev : ∀ᶠ g in 𝓝 (1 : Γ p), ∀ a b, ‖(r g).val a b - (r 1).val a b‖ ≤ ‖(p : ℂ_[p])‖ ^ k := by
      rw [Filter.eventually_all]; intro a
      rw [Filter.eventually_all]; intro b
      have hab : ContinuousAt (fun g => (r g).val a b) 1 := (continuous_id.matrix_elem a b).continuousAt.comp hc
      have := hab.preimage_mem_nhds (Metric.closedBall_mem_nhds ((r 1).val a b) (pow_pos (norm_p_padicComplex_pos (p := p)) k))
      filter_upwards [this] with g hg
      simpa [dist_eq_norm] using hg
    obtain ⟨K, hK, hsub⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hev
    refine ⟨K.fixingSubgroup, K.fixingSubgroup_isOpen, fun g hg hgH a b => (p_pow_dvd_integers_iff_norm_le F k _).2 ?_⟩
    have := hsub hg a b
    rw [r1] at this
    have e1 : (((lg hr hE hn g).val - 1) a b : Qp p) = (r g).val a b - (1 : Matrix (Fin n) (Fin n) (Qp p)) a b := by
      rw [lg_val_eq_lm hr hE hn hgH, Matrix.sub_apply]
      have := congrFun (congrFun (lm_val hE hn hgH) a) b
      simp only [Matrix.map_apply] at this
      rw [Subalgebra.coe_sub, ← this, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [e1]
    exact this

end lift


theorem mul_close {x y x' y' : Qp p} {ε : ℝ} (hx : ‖x‖ ≤ 1) (hy' : ‖y'‖ ≤ 1) (h1 : ‖x - x'‖ ≤ ε)
    (h2 : ‖y - y'‖ ≤ ε) : ‖x * y - x' * y'‖ ≤ ε := by
  have e : x * y - x' * y' = x * (y - y') + (x - x') * y' := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    calc ‖x‖ * ‖y - y'‖ ≤ 1 * ε := mul_le_mul hx h2 (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε
  · rw [norm_mul]
    calc ‖x - x'‖ * ‖y'‖ ≤ ε * 1 := mul_le_mul h1 hy' (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = ε := mul_one ε

theorem prod_close {ι : Type} (s : Finset ι) (f g : ι → Qp p) {ε : ℝ} (hε : 0 ≤ ε) (hf : ∀ a, ‖f a‖ ≤ 1)
    (hg : ∀ a, ‖g a‖ ≤ 1) (h : ∀ a, ‖f a - g a‖ ≤ ε) : ‖∏ a ∈ s, f a - ∏ a ∈ s, g a‖ ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine mul_close (hf a) ?_ (h a) ih
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun b _ => hg b

theorem det_close {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι (Qp p)) {ε : ℝ} (hε : 0 ≤ ε)
    (hX : ∀ a b, ‖X a b‖ ≤ 1) (hY : ∀ a b, ‖Y a b‖ ≤ 1) (h : ∀ a b, ‖X a b - Y a b‖ ≤ ε) :
    ‖X.det - Y.det‖ ≤ ε := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun σ _ => ?_
  rw [← smul_sub]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul]
    exact prod_close _ _ _ hε (fun a => hX _ _) (fun a => hY _ _) fun a => h _ _
  · rw [Units.neg_smul, one_smul, norm_neg]
    exact prod_close _ _ _ hε (fun a => hX _ _) (fun a => hY _ _) fun a => h _ _

theorem norm_coe_integers_le_one₇ {F : PadicCoeffField p} (x : OE F) : ‖(x : Qp p)‖ ≤ 1 := x.2.2

theorem inv_close {F E : PadicCoeffField p} (u : (OE F)ˣ) (u₀ : (OE E)ˣ) {ε : ℝ}
    (hu : ‖((u : OE F) : Qp p) - ((u₀ : OE E) : Qp p)‖ ≤ ε) :
    ‖(((u⁻¹ : (OE F)ˣ) : OE F) : Qp p) - (((u₀⁻¹ : (OE E)ˣ) : OE E) : Qp p)‖ ≤ ε := by
  have h1 : (((u⁻¹ : (OE F)ˣ) : OE F) : Qp p) * ((u : OE F) : Qp p) = 1 := by
    rw [← Subalgebra.coe_mul, Units.inv_mul, Subalgebra.coe_one]
  have h2 : (((u₀⁻¹ : (OE E)ˣ) : OE E) : Qp p) * ((u₀ : OE E) : Qp p) = 1 := by
    rw [← Subalgebra.coe_mul, Units.inv_mul, Subalgebra.coe_one]
  have e : (((u⁻¹ : (OE F)ˣ) : OE F) : Qp p) - (((u₀⁻¹ : (OE E)ˣ) : OE E) : Qp p) =
      (((u⁻¹ : (OE F)ˣ) : OE F) : Qp p) * (((u₀ : OE E) : Qp p) - ((u : OE F) : Qp p)) *
        (((u₀⁻¹ : (OE E)ˣ) : OE E) : Qp p) := by
    linear_combination (((u₀⁻¹ : (OE E)ˣ) : OE E) : Qp p) * h1 - (((u⁻¹ : (OE F)ˣ) : OE F) : Qp p) * h2
  rw [e, norm_mul, norm_mul, norm_sub_rev]
  have a1 := norm_coe_integers_le_one₇ (((u⁻¹ : (OE F)ˣ) : OE F))
  have a2 := norm_coe_integers_le_one₇ (((u₀⁻¹ : (OE E)ˣ) : OE E))
  have a3 := norm_nonneg ((((u : OE F) : Qp p) - ((u₀ : OE E) : Qp p)))
  calc _ ≤ 1 * ‖((u : OE F) : Qp p) - ((u₀ : OE E) : Qp p)‖ * 1 := by gcongr
    _ ≤ ε := by simpa using hu

theorem cmp_coe {F : PadicCoeffField p} {m i : ℕ} (V : Matrix (Fin m) (Fin m) (OE F)) (s t : Sub m i) :
    ((cmp i V s t : OE F) : Qp p) = cmp i (V.map (OE F).val) s t := by
  have := compound_laws.map (OE F) (Qp p) (OE F).val.toRingHom m i V
  exact (congrFun (congrFun this s) t).symm

theorem norm_twisted_compound_sub_le {F E : PadicCoeffField p} {m i : ℕ} (V : Matrix (Fin m) (Fin m) (OE F)) (V₀ : Matrix (Fin m) (Fin m) (OE E))
    (u : (OE F)ˣ) (u₀ : (OE E)ˣ) {ε : ℝ} (hε : 0 ≤ ε) (hV : ∀ a b, ‖(V a b : Qp p) - (V₀ a b : Qp p)‖ ≤ ε)
    (hu : ‖((u : OE F) : Qp p) - ((u₀ : OE E) : Qp p)‖ ≤ ε) (s t : Sub m i) :
    ‖(((u⁻¹ : (OE F)ˣ) : OE F) * cmp i V s t : OE F) - ((((u₀⁻¹ : (OE E)ˣ) : OE E) * cmp i V₀ s t : OE E) : Qp p)‖
      ≤ ε := by
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul]
  refine mul_close (norm_coe_integers_le_one₇ _) (norm_coe_integers_le_one₇ _) (inv_close u u₀ hu) ?_
  rw [cmp_coe, cmp_coe]
  unfold cmp
  exact det_close _ _ hε (fun a b => norm_coe_integers_le_one₇ _) (fun a b => norm_coe_integers_le_one₇ _) fun a b => hV _ _

end
end WedgeCloseness
end PeriodModule
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
namespace PointMatrixEntries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem exists_integral_eq_mL_entry {E' : PadicCoeffField p} (V : Γ p → Matrix (Fin m) (Fin m) (OE E')) (g : Γ p) (a b : Fin m) :
    ∃ c : OE E', (mL V g).val a b = (c : Qp p) := by
  unfold mL
  split_ifs with h
  · exact ⟨V g a b, rfl⟩
  · refine ⟨(1 : Matrix (Fin m) (Fin m) (OE E')) a b, ?_⟩
    simp only [Units.val_one, Matrix.one_apply]
    split_ifs <;> simp

theorem mL_entry_mem {E' : PadicCoeffField p} (V : Γ p → Matrix (Fin m) (Fin m) (OE E')) (g : Γ p) (a b : Fin m) :
    (mL V g).val a b ∈ E' := by
  obtain ⟨c, hc⟩ := exists_integral_eq_mL_entry V g a b
  rw [hc]; exact c.2.1

theorem norm_matrixToQpBarRep_le_one {E' : PadicCoeffField p} (V : Γ p → Matrix (Fin m) (Fin m) (OE E')) (g : Γ p) (a b : Fin m) :
    ‖(mL V g).val a b‖ ≤ 1 := by
  obtain ⟨c, hc⟩ := exists_integral_eq_mL_entry V g a b
  rw [hc]; exact c.2.2

theorem matrixToQpBarRep_val {E' : PadicCoeffField p} (V : Γ p → Matrix (Fin m) (Fin m) (OE E')) {g : Γ p} (hu : IsUnit (V g).det) :
    (mL V g).val = (V g).map (OE E').val := by
  unfold mL
  rw [dif_pos hu]
  rfl

variable {E : PadicCoeffField p} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {k : Fld} {P : Ideal Zb} {j : Qb →+* Qp p}
  {ρ : G → Matrix (Fin m) (Fin m) A.R} {E' : PadicCoeffField p} (x : A.R →+* OE E')

theorem unit_at (hm : ∀ a ∈ loc k P, ∀ b ∈ loc k P, ρ (a * b) = ρ a * ρ b) (h1 : ρ 1 = 1)
    {g : Γ p} (hg : g ∈ localGaloisComap j k P) : IsUnit ((ρ (res j g)).map x).det := by
  have hg' : g⁻¹ ∈ localGaloisComap j k P := inv_mem hg
  have e : (ρ (res j g)).map x * (ρ (res j g⁻¹)).map x = 1 := by
    rw [← Matrix.map_mul, ← hm _ hg _ hg', ← map_mul, mul_inv_cancel, map_one, h1]
    exact Matrix.map_one _ (map_zero x) (map_one x)
  exact IsUnit.of_mul_eq_one ((ρ (res j g⁻¹)).map x).det (by rw [← Matrix.det_mul, e, Matrix.det_one])

end
end PointMatrixEntries
end PeriodModule
end
section

open scoped Matrix Kronecker
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace WedgePeriodBaseChange
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isContinuousRep_exteriorPowerTwist_val {E : PadicCoeffField p} {H : Subgroup (Γ p)} {m : ℕ} (i : ℕ) (ρ : Γ p → GL (Fin m) (OE E))
    (η : Γ p → (OE E)ˣ) (hρ : Rp H (fun h => (ρ h).val))
    (hη : Rp H fun h => Matrix.diagonal fun _ : Fin 1 => ((η h : (OE E)ˣ) : OE E)) :
    Rp H (twistedExteriorPower₂ i (fun h => (ρ h).val) η) where
  op := hρ.op
  one := WedgeDualCongruence.wedgeTwist_one i _ η hρ.one (Units.ext (by simpa using congrFun (congrFun hη.one 0) 0))
  mul := WedgeDualCongruence.wdg_map_mul_on_subgroup H i _ η hρ.mul (fun a ha b hb =>
    Units.ext (by simpa using congrFun (congrFun (hη.mul a ha b hb) 0) 0))
  cts k := by
    obtain ⟨U1, hU1, h1⟩ := hρ.cts k
    obtain ⟨U2, hU2, h2⟩ := hη.cts k
    refine ⟨U1 ⊓ U2, hU1.inter hU2, fun g hg gH a b => ?_⟩
    have hg' := Subgroup.mem_inf.1 hg
    have h2' : (p : OE E) ^ k ∣ ((η g : (OE E)ˣ) : OE E) - 1 := by
      simpa using h2 g hg'.2 gH 0 0
    exact Ideal.mem_span_singleton.1 (WedgeDualCongruence.wdg_sub_one_mem_ideal (Ideal.span {(p : OE E) ^ k}) i _ η g
      (fun a b => Ideal.mem_span_singleton.2 (h1 g hg'.1 gH a b)) (Ideal.mem_span_singleton.2 h2') a b)

section inc
variable {E E' : PadicCoeffField p} (hE : E ≤ E') {H : Subgroup (Γ p)} {m : ℕ}

theorem wdg_map_inc_eq (i : ℕ) (ρ : Γ p → GL (Fin m) (OE E)) (ρ' : Γ p → GL (Fin m) (OE E'))
    (η : Γ p → (OE E)ˣ) (η' : Γ p → (OE E')ˣ) (hρ : ∀ g ∈ H, (ρ' g).val = (ρ g).val.map (inc hE))
    (hη : ∀ g ∈ H, ((η' g : (OE E')ˣ) : OE E') = inc hE ((η g : (OE E)ˣ) : OE E)) :
    ∀ g ∈ H, (twistedExteriorPower₂ i (fun h => (ρ h).val) η g).map (inc hE) = twistedExteriorPower₂ i (fun h => (ρ' h).val) η' g := by
  intro g hg
  have e1 := WedgeDualCongruence.wedgeTwist_map_ringHom (inc hE : OE E →+* OE E') i (fun h => (ρ h).val) η g
  have e : Units.map (inc hE : OE E →+* OE E').toMonoidHom (η g) = η' g := Units.ext (by simp [hη g hg])
  refine e1.trans ?_
  simp only [twistedExteriorPower₂, e, hρ g hg]
  rfl

theorem cyclotomicTwist_adjoint_map_inclusion (ρ : Γ p → GL (Fin m) (OE E)) (ρ' : Γ p → GL (Fin m) (OE E'))
    (hρ : ∀ g ∈ H, (ρ' g).val = (ρ g).val.map (inc hE)) :
    ∀ g ∈ H, (cyclotomicTwist₂ 1 (adR ρ) g).map (inc hE) = cyclotomicTwist₂ 1 (adR ρ') g := by
  intro g hg
  have e : ρ' g = Matrix.GeneralLinearGroup.map (inc hE : OE E →+* OE E') (ρ g) :=
    Units.ext (by rw [hρ g hg]; rfl)
  have ei : ((ρ' g)⁻¹ : GL (Fin m) (OE E')).val = ((ρ g)⁻¹ : GL (Fin m) (OE E)).val.map (inc hE) := by
    rw [e, ← map_inv]; rfl
  ext a b
  simp [cyclotomicTwist₂, adR, Matrix.kroneckerMap_apply, ei, hρ g hg]
  rw [Algebra.smul_def]

end inc

section map
variable {A C : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing C] [Algebra ℤ_[p] C] {ι : Type} [Fintype ι]
  [DecidableEq ι] {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι A} {V' : Γ p → Matrix ι ι C} {g : ℕ}

omit [DecidableEq ι] in
theorem per_map {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (hA : Coef p A) (hC : Coef p C) (y : A →ₐ[ℤ_[p]] C)
    (hV : ∀ h ∈ H, (V h).map y = V' h) {o : OE E →ₐ[ℤ_[p]] A} {k : Sg E → ℕ} {x : ι → BmaxPlusWithCoefficients p A}
    (hx : Per H V o g k x) : Per H V' (y.comp o) g k (baseChangePeriodVector y x) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨DualWedgeMap.frobenius_baseChangePeriodVector y g x h1, DualWedgeMap.galois_baseChangePeriodVector y H g V V' hV x h2, fun σ i => ?_⟩
  have e : iota p C (baseChangePeriodVector y x i) = xD y (iota p A (x i)) := (PadicHodge.nat (p := p)).iota_x A C y hA hC (x i)
  have := map_dvd (xD y) (h3 σ i)
  rwa [map_pow, xD_xiD, map_mul, xD_xD_eq_comp, ← e] at this

omit [DecidableEq ι] in
theorem isPeriod_zero_change_structureMap {E E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E₁] {o : OE E →ₐ[ℤ_[p]] A}
    (o₁ : OE E₁ →ₐ[ℤ_[p]] A) {x : ι → BmaxPlusWithCoefficients p A} (hx : Per H V o g 0 x) : Per H V o₁ g 0 x :=
  ⟨hx.1, hx.2.1, fun σ i => by simp⟩

theorem jord_of_map_injective (y : A →ₐ[ℤ_[p]] C) (hy : Function.Injective (mx y).B) (hV : ∀ h ∈ H, (V h).map y = V' h)
    (h : IsFrobeniusJordanBlock H V g) : IsFrobeniusJordanBlock H V' g := by
  obtain ⟨x, z, hx0, hx, hz, hgx, hgz⟩ := h
  refine ⟨baseChangePeriodVector y x, baseChangePeriodVector y z, fun h0 => hx0 (funext fun i => hy ((congrFun h0 i).trans (map_zero _).symm)),
    DualWedgeMap.frobenius_baseChangePeriodVector y g x hx, fun i => ?_, DualWedgeMap.galois_baseChangePeriodVector y H g V V' hV x hgx, DualWedgeMap.galois_baseChangePeriodVector y H g V V' hV z hgz⟩
  simp only [baseChangePeriodVector, BreuilKisin.fB]
  rw [← coeffMap_frobenius_comm, hz i, map_mul, map_pow, map_natCast, map_add]

end map

end
end WedgePeriodBaseChange
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace ExactOrderDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section gen
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι : Type} [Fintype ι] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
  {H : Subgroup (Γ p)} {V W : Γ p → Matrix ι ι A} {o : OE E →ₐ[ℤ_[p]] A} {g : ℕ} {k k' : Sg E → ℕ}
  {x : ι → BmaxPlusWithCoefficients p A}

theorem per_V (hVW : ∀ γ ∈ H, V γ = W γ) (hx : Per H V o g k x) : Per H W o g k x :=
  ⟨hx.1, fun γ hγ => hVW γ hγ ▸ hx.2.1 γ hγ, hx.2.2⟩

theorem per_le (hx : Per H V o g k x) (hk : ∀ σ, k' σ ≤ k σ) : Per H V o g k' x :=
  ⟨hx.1, hx.2.1, fun σ i => (pow_dvd_pow _ (hk σ)).trans (hx.2.2 σ i)⟩

end gen

theorem minor {R : Type} [CommRing R] [IsDomain R] {α β u u' w w' : R} (h : α ≠ 0 ∨ β ≠ 0)
    (h1 : α * u = β * u') (h2 : α * w = β * w') : u * w' = w * u' := by
  have ea : α * (u * w' - w * u') = 0 := by linear_combination w' * h1 - u' * h2
  have eb : β * (u * w' - w * u') = 0 := by linear_combination w * h1 - u * h2
  rcases h with h | h
  · exact sub_eq_zero.1 ((mul_eq_zero.1 ea).resolve_left h)
  · exact sub_eq_zero.1 ((mul_eq_zero.1 eb).resolve_left h)

theorem pow_ne {E : PadicCoeffField p} (c : ℕ) : ((p : OE E) ^ c) ≠ 0 := by
  intro h
  have := congrArg (fun z : OE E => (z : Qp p)) h
  simp only [SubmonoidClass.coe_pow, ZeroMemClass.coe_zero] at this
  have hp : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact pow_ne_zero c hp (by simpa using this)

section desc
variable {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (hE : E ≤ E')
  {H : Subgroup (Γ p)} {ι : Type} [Fintype ι] [DecidableEq ι] {V : Γ p → Matrix ι ι (OE E)}
  {V' : Γ p → Matrix ι ι (OE E')} {g : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem baseChangePeriodVector_ne_zero {x : ι → BmaxPlusWithCoefficients p (OE E)} (hx0 : x ≠ 0) : baseChangePeriodVector (inc hE) x ≠ 0 := fun h0 =>
  hx0 (funext fun i => SemistableCompatibility.PeriodRingInclusion.periodRing_inclusion_injective hE ((congrFun h0 i).trans (map_zero _).symm))

omit [DecidableEq ι] in
theorem per_inc (hV : ∀ h ∈ H, (V h).map (inc hE) = V' h) {k : Sg E → ℕ} {x : ι → BmaxPlusWithCoefficients p (OE E)}
    (hx : Per H V (AlgHom.id ℤ_[p] (OE E)) g k x) : Per H V' (inc hE) g k (baseChangePeriodVector (inc hE) x) := by
  have := WedgePeriodBaseChange.per_map (integers_isCoefficientRing E) (integers_isCoefficientRing E') (inc hE) hV hx
  rwa [AlgHom.comp_id] at this

theorem has_desc (h1 : ClPer p) (hB : Big H E) (hR : Rp H V) (hV : ∀ h ∈ H, (V h).map (inc hE) = V' h)
    {k : Sg E → ℕ} (h : HasPer H V' (AlgHom.id ℤ_[p] (OE E')) g (fun σ => k (BaseCoefficientField.rs hE σ))) :
    HasPer H V (AlgHom.id ℤ_[p] (OE E)) g k := by
  obtain ⟨S, hS, -⟩ := perCl p h1 (OE E) E (AlgHom.id _ _) ι H V g k (integers_isCoefficientRing E) hB hR
  obtain ⟨x, hx, hx0⟩ := h
  have hx' : Per H (bcR (inc hE) V) (inc hE) g k x :=
    per_V (fun γ hγ => (hV γ hγ).symm) (BaseCoefficientField.per_coarse hE k _ (fun σ => rfl) hx)
  have hs : ∀ s ∈ S, s = 0 := fun s hs' => CoefficientInclusion.inc_inj hE (by
    rw [map_zero]
    exact (hS E' hE (inc hE) inferInstance (AlgHom.comp_id _)).1 ⟨x, hx', hx0⟩ s hs')
  have e1 : inc (le_refl E) = AlgHom.id ℤ_[p] (OE E) := by ext a; rfl
  have := (hS E le_rfl (AlgHom.id _ _) inferInstance (by rw [e1]; rfl)).2 hs
  rw [e1] at this
  obtain ⟨z, hz, hz0⟩ := this
  exact ⟨z, per_V (fun γ _ => by ext a b; rfl) hz, hz0⟩

omit [DecidableEq ι] in
theorem exact_desc (hV : ∀ h ∈ H, (V h).map (inc hE) = V' h) {k : Sg E → ℕ} {σ : Sg E} (σ' : Sg E')
    (hσ : BaseCoefficientField.rs hE σ' = σ)
    (h : ¬ HasPer H V' (AlgHom.id ℤ_[p] (OE E')) g
      (Function.update (fun τ => k (BaseCoefficientField.rs hE τ)) σ' (k (BaseCoefficientField.rs hE σ') + 1))) :
    ¬ HasPer H V (AlgHom.id ℤ_[p] (OE E)) g (Function.update k σ (k σ + 1)) := by
  rintro ⟨x, hx, hx0⟩
  refine h ⟨baseChangePeriodVector (inc hE) x, per_le (BaseCoefficientField.per_fine hE _ _ (fun τ => rfl) (per_inc hE hV hx)) fun τ => ?_,
    baseChangePeriodVector_ne_zero hE hx0⟩
  by_cases hτ : τ = σ'
  · subst hτ; simp [hσ]
  · rw [Function.update_of_ne hτ]
    by_cases h2 : BaseCoefficientField.rs hE τ = σ
    · rw [h2]; simp
    · rw [Function.update_of_ne h2]

omit [DecidableEq ι] in
theorem none_desc (hV : ∀ h ∈ H, (V h).map (inc hE) = V' h)
    (h : ¬ HasPer H V' (AlgHom.id ℤ_[p] (OE E')) g 0) : ¬ HasPer H V (AlgHom.id ℤ_[p] (OE E)) g 0 := by
  rintro ⟨x, hx, hx0⟩
  exact h ⟨baseChangePeriodVector (inc hE) x, WedgePeriodBaseChange.isPeriod_zero_change_structureMap _ (per_inc hE hV hx), baseChangePeriodVector_ne_zero hE hx0⟩

end desc

end
end ExactOrderDescent
end PeriodModule
end
