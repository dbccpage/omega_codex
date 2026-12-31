import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.DeligneModuleComparison
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.ReducedBasis
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.Tensors
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CoactionForGluing
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Vectors.Transfer
import Gln.Motives.AbelianVarieties.Shtukas.Noise.IntegralMaps
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.GaloisLevels
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAllPlaces
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.ResidueFrobeniusFixedNumbers

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Abelian.Order.Lifts
open Matrix Filter Gluing Theta
open ShtukaTheory.Abelian.Vectors (fib)

variable {ℓ : ℕ} [Fact ℓ.Prime] [ElementFunctorNoiseTheory] [StateTheory] [HeightAverageLaws] {W : HeightedPlaceSystem} {I : Index}

theorem intSize_one : I.IntSize (fun _ => 1) 0 := by simpa [Index.IntSize] using Index.HasSize.one

section
variable {P Q : Type} [AddCommGroup P] [Module ℤ_[ℓ] P] [Module.Free ℤ_[ℓ] P] [Module.Finite ℤ_[ℓ] P]
  [AddCommGroup Q] [Module ℤ_[ℓ] Q] [Module.Free ℤ_[ℓ] Q] [Module.Finite ℤ_[ℓ] Q] {φ : W.Fibre I}
  {Y : I → W.Boxes ℤ_[ℓ] P} {Y' : I → W.Boxes ℤ_[ℓ] Q}

theorem bdd_congr {A : Type} [AddCommGroup A] [Module ℤ_[ℓ] A] {x y : I → A} {a : ℝ} (null : I.Null ℤ_[ℓ] fun i => x i - y i)
    (Φ : I → A →ₗ[ℤ_[ℓ]] P →ₗ[ℤ_[ℓ]] Q) : φ.Bdd Y Y' (fun i => Φ i (x i)) a ↔ φ.Bdd Y Y' (fun i => Φ i (y i)) a :=
  ⟨fun b => b.congr_null ((null.map Φ).of_eq (by simp)), fun b => b.congr_null ((null.neg.map Φ).of_eq (by simp))⟩

theorem exists_common {K : Type} (s : Finset K) {f : K → I → P →ₗ[ℤ_[ℓ]] Q} {a : ℝ} (l : φ.IsLattice Y) (l' : φ.IsLattice Y')
    (H : ∀ k, ∃ d, I.IntSize d 0 ∧ φ.Bdd Y Y' (fun i => d i • f k i) a) :
    ∃ d, I.IntSize d 0 ∧ φ.Bdd Y Y' (fun i => d i • ∑ k ∈ s, f k i) a := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨_, intSize_one, by simpa using .zero⟩
  | cons k s _ ih =>
    obtain ⟨⟨d, hd, b⟩, d', hd', b'⟩ := And.intro (H k) ih
    refine ⟨fun i => d i * d' i, (hd.mul₀ hd').cast (by simp) rfl, ((((Abelian.Vectors.Map.mk l l' b).zsmul
      (hd'.sizeLE.of_le (.of_forall fun _ => le_rfl))).add ((Abelian.Vectors.Map.mk l l' b').zsmul
      (hd.sizeLE.of_le (.of_forall fun _ => le_rfl)))).cast fun i => ?_).bdd⟩
    rw [Finset.sum_cons, smul_add, smul_smul, smul_smul, mul_comm]

end

variable [Theta.Theorem W] [Theta.Corollary W] [W.HasShtukas] [Chebotarev] {M : Moduli ℓ} [M.Germs] {V : WeightOne ℓ}
  {e : Qbar →+* ℂ} {D : Reference.Data M V e} {a : I → D.primes} {g : ℕ}

def twistL (G : GL (HomologyBasisIndex g) ℤ_[ℓ]) (r : Module.End ℤ_[ℓ] V.O) : Module.End ℤ_[ℓ] (TensorLinearMaps ℓ (HomologyBasisIndex g) (HomologyBasisIndex g) V.O) where
  toFun := twist G r
  map_add' _ _ := by simp only [twist, sandwich, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' _ _ := by simp only [twist, sandwich, LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

theorem sandwich_co {g'} (T : GL (HomologyBasisIndex g) ℤ_[ℓ]) (T' : GL (HomologyBasisIndex g') ℤ_[ℓ]) (c : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g') V.O) (f f') :
    sandwich (tate T' T f') (co T' c) (tate T T' f) = co T (intMat V.O f' * c * intMat V.O f) := ext_entry fun μ => by
  rw [entry_sandwich, entry_co, entry_co, map_sandwich]
  simp only [tate, Matrix.mul_assoc, inv_cancel]

theorem large (hp : I.HasSize (fun i => (D.v (a i)).p) 1) (N : ℕ) : ∀ᶠ i in I.𝒰, N ≤ (D.v (a i)).p :=
  (tendsto_natCast_atTop_iff.1 (hp.tendsto_atTop one_pos)).eventually_ge_atTop N

theorem lowLattice_Z (hp : I.HasSize (fun i => (D.v (a i)).p) 1) : W.LowLattice (Shtuka.Z W (fun _ : I => V.base) 1) fun _ => 1 :=
  (HeightedPlaceSystem.HasShtukas.zFacts (D.along a hp.moderate).base.small).low fun _ => one_pos

theorem latticeZ (hp : I.HasSize (fun i => (D.v (a i)).p) 1) {σ ω}
    (A : Shtuka.Anchored W (fun i => (D.A (a i)).rep) (fun i => D.v (a i)) σ ω) :
    (fib W ω).IsLattice (Shtuka.Z W (fun _ : I => V.base) 1) := by
  have k : ∀ᶠ i in I.𝒰, W.char (ω i) = (D.v (a i)).p ∧ W.frob (ω i) ∈ (D.A (a i)).G := by
    filter_upwards [A.prime, A.notMem, A.mem, A.frob, A.pri] with i p b c d e
    exact ((D.A (a i)).rep.anchored_frob p b c d e).imp_right And.left
  exact (HeightedPlaceSystem.HasShtukas.zFacts (D.along a hp.moderate).base.small).lattice _ (fun _ => one_pos)
    ⟨⟨k.mono fun i k => by rw [k.1]; exact D.isPrime _,
      (k.and (large hp (V.p₀ + 4))).mono fun _ k m => (k.2.trans k.1.1.ge).not_gt (Finset.mem_range.1 m),
      hp.moderate.congr (k.mono fun _ k => by rw [k.1])⟩, k.mono fun _ k => V.base_G.ge k.2.1⟩

theorem coaction_entries_integral (hp : I.HasSize (fun i => (D.v (a i)).p) 1) (fx : D.Fixed W a) (coacts : D.Coacts W a)
    (c : Coaction V.traced D.frames (fun i => D.w (a i)) (D.Λ W a) g) (hg : 0 < g) : D.EventuallyAtAnchoredPlacesOfFamily W a fun σ ω =>
    ∀ (f : I → Matrix (HomologyBasisIndex g) (HomologyBasisIndex (8 * D.h)) ℤ) (f' : I → Matrix (HomologyBasisIndex (8 * D.h)) (HomologyBasisIndex g) ℤ) t,
      (∀ᶠ i in I.𝒰, c.F i * f i = f i * (D.frames.D (D.w (a i))).F) → (∀ᶠ i in I.𝒰, (D.frames.D (D.w (a i))).F * f' i = f' i * c.F i) →
      I.SizeLE (fun i => nsq (D.frames.D (D.w (a i))).ψ (c.ψ i) (f i)) t →
      I.SizeLE (fun i => nsq (c.ψ i) (D.frames.D (D.w (a i))).ψ (f' i)) t → ∃ d, I.IntSize d 0 ∧
      (fib W ω).Bdd ((M.theta D.dim_pos).tateBoxes W (fun i => D.conjLift (a i) (σ i)) fun _ => W.β ℤ_[ℓ])
        ((M.theta D.dim_pos).tateBoxes W (fun i => D.conjLift (a i) (σ i)) (Shtuka.Z W (fun _ => V.base) 1))
        (fun i => d i • co (D.toLift (a i) (σ i)) ((intMat V.O (f' i) * c.c i * intMat V.O (f i)).map (V.base.conj (σ i)))) t := by
  obtain ⟨-, mod, mod'⟩ := eventually_relates M D.frames D.dim_pos hg fx.vectors.moderate c.mod_F c.mod_ψ c.deligne
  obtain ⟨n, b, s, lin, size, sp⟩ := exists_basis (.of_forall fun i => ⟨D.frames.D (D.w (a i)), rfl, rfl⟩) c.deligne
  obtain ⟨n', b', s', lin', size', sp'⟩ := exists_basis c.deligne (.of_forall fun i => ⟨D.frames.D (D.w (a i)), rfl, rfl⟩)
  choose x mem m u m' den null eq le using fun k : Fin n × Fin n' => c.entries (mod _ (lin k.1) (size k.1).moderate)
    (mod' _ (lin' k.2) (size' k.2).moderate) (lin k.1) (lin' k.2) (size k.1) (size' k.2)
  filter_upwards [eventually_all.2 fun k => coacts _ _ (fx.size (mem k) (eq k) (le k))] with ω fit σ A f f' t hf hf' sf sf'
  obtain ⟨y, sy, ey⟩ := sp f t hf sf
  obtain ⟨y', sy', ey'⟩ := sp' f' t hf' sf'
  have good : ∀ᶠ i in I.𝒰, (M.theta D.dim_pos).Good (D.conjLift (a i) (σ i)) (W.pri (ω i)) := by
    filter_upwards [A.pri, large hp (M.p₁ D.dim_pos)] with i e le
    rw [e]; exact good_conj (x := ⟨_, (D.lift (a i)).on⟩) (σ i) (D.isPrime _) le (D.lift _).integral
  have l := Abelian.Vectors.lattice_tate (Abelian.Vectors.small_conj D hp σ) (Shtuka.lowLattice_β W ℤ_[ℓ] _) good (Fibre.isLattice_β _)
  have l' := Abelian.Vectors.lattice_tate (Abelian.Vectors.small_conj D hp σ) (lowLattice_Z hp) good (latticeZ hp A)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : I → D.Tensor →ₗ[ℤ_[ℓ]] TensorLinearMaps ℓ (HomologyBasisIndex (8 * D.h)) (HomologyBasisIndex (8 * D.h)) V.O,
      ∀ i x, co (D.toLift (a i) (σ i)) (x.map (V.base.conj (σ i))) = Φ i x :=
    ⟨fun i => co (D.toLift (a i) (σ i)) ∘ₗ (V.base.conj (σ i)).mapMatrix, fun _ _ => rfl⟩
  refine (exists_common .univ (f := fun (k : Fin n × Fin n') i =>
    (y k.1 i * y' k.2 i) • Φ i (intMat V.O (b' k.2 i) * c.c i * intMat V.O (b k.1 i))) (a := t) l l' fun k => ⟨m k, ?_, ?_⟩).imp
    fun d H => ⟨H.1, H.2.of_eq ?_⟩
  · exact Index.Negligible.hasSize (den k).1.abs ((den k).2.mono fun i pos => by exact_mod_cast Int.one_le_abs pos.ne')
  · have := (bdd_congr (null k) Φ).1 (fit k σ A (fun i => Φ i (x k i)) (.of_forall fun i j => by rw [← hΦ]; exact co_col ..))
    refine (((Abelian.Vectors.Map.mk l l' this).zsmul (m := fun i => y k.1 i * y' k.2 i)
      (((sy k.1).mul (sy' k.2)).cast (by simp) le_rfl)).cast fun i => ?_).bdd
    rw [map_zsmul, smul_comm]
  · filter_upwards [ey, ey'] with i e e'
    rw [hΦ, ← e, ← e']
    simp only [int_sum, int_smul, Matrix.mul_sum, Matrix.mul_smul]
    simp only [Matrix.sum_mul, Matrix.smul_mul, map_sum, map_zsmul, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

variable (D W) in
theorem seeds [Entries W] (hg : 0 < g) : ∃ C, ∀ (I : Index) (a : I → D.primes), I.HasSize (fun i => (D.v (a i)).p) 1 →
    D.Fixed W a → D.Coacts W a → Coaction V.traced D.frames (fun i => D.w (a i)) (D.Λ W a) g → D.Seeds W a hg C := by
  refine ⟨D.C * (2 * D.h).factorial + 2, fun I a hp fx coacts c => ?_⟩
  obtain ⟨v, vp, pri⟩ : ∃ v : I → Spot, (∀ i, (v i).p = (D.v (a i)).p) ∧ ∀ i, (v i).pri = D.v (a i) :=
    ⟨fun i => ⟨_, (D.v (a i)).exists_smul_base.choose⟩, fun _ => rfl, fun i => (D.v (a i)).exists_smul_base.choose_spec⟩
  obtain ⟨G, op, index, leG, plain⟩ : ∃ G : I → Subgroup GalQ, (∀ i, IsOpen (G i : Set GalQ)) ∧
      (∀ i, (G i).index ≤ D.C * (2 * D.h).factorial) ∧ (∀ i, G i ≤ (D.A (a i)).G) ∧ ∀ i, ∀ σ ∈ G i, Plain (D.w (a i)).P σ := by
    choose G o n p using fun i => exists_plain (D.w (a i))
    exact ⟨fun i => (D.A (a i)).G ⊓ G i, fun i => (D.A _).isOpen.inter (o i),
      fun i => Subgroup.index_inf_le.trans (Nat.mul_le_mul (D.degree _) (n i)), fun _ => inf_le_left, fun i σ m => p i σ m.2⟩
  let x (i) : (M.theta D.dim_pos).Pt := ⟨_, (D.lift (a i)).on⟩
  have toLift (i σ) : (M.rational D.dim_pos).gal σ (x i) * D.toLift (a i) 1 = D.toLift (a i) σ := Units.ext (by
    rw [Units.val_mul, D.toLift_val, D.toLift_val, (M.basic D.dim_pos).gal_one (D.lift _).on, one_mul]; rfl)
  obtain ⟨⟨n, C, K, mK, rel⟩, -⟩ := eventually_relates M D.frames D.dim_pos hg fx.vectors.moderate c.mod_F c.mod_ψ c.deligne
  have ex : ∀ᶠ i in I.𝒰, ∃ (y : (M.theta hg).Pt) (T : GL (HomologyBasisIndex g) ℤ_[ℓ]), height y.1 ≤ M.bound g (D.v (a i)).p ∧
      ((∀ k, (D.v (a i)).abs (y.1 k) ≤ 1) ∧ ∀ σ, (D.v (a i)).IsFrob σ → σ ∘ y.1 = y.1) ∧
      (∀ k, (M.family g).IsHomAt (M.family g) y.1 y.1 e (|(nsq (c.ψ i) (c.ψ i) (c.ε i k) : ℝ)| + 1) (tate T T (c.ε i k))) ∧
      Related (Fin n) (M.rational D.dim_pos) (M.rational hg) (v i).pri (G i) (x i) y
        (Lin (D.frames.D (D.w (a i))).F (D.frames.D (D.w (a i))).ψ (c.F i) (c.ψ i) (D.toLift (a i) 1) T)
        (Lin (c.F i) (c.ψ i) (D.frames.D (D.w (a i))).F (D.frames.D (D.w (a i))).ψ T (D.toLift (a i) 1)) C (K i) := by
    filter_upwards [rel, large hp (M.p₁ D.dim_pos), large hp (M.p₁ hg), c.commute] with i ⟨E, ⟨eF, eψ⟩, rel⟩ l1 l2 comm
    obtain ⟨y, f, L, ht⟩ := D.deligne (a i) g hg ((M.p₀_le hg).trans l2) E
    obtain ⟨T, hT⟩ := ((M.basic hg).isUnit_betti L.on e).mul (int_unit L.unit)
    rw [← eF] at comm
    rw [← eF, ← eψ, pri]
    have b : Based _ _ _ _ T := ⟨_, models_lift L, hT⟩
    refine ⟨⟨y, L.on⟩, T, ht, ⟨L.integral, fun σ F => L.fixed ((D.w_p _).symm ▸ F.toAbs)⟩, fun k => (b.isHomAt b (hom (comm k))).mono ?_,
      rel (D.lift _) L (by rw [D.toLift_val, (M.basic D.dim_pos).gal_one (D.lift _).on, one_mul]) hT (D.isPrime _) l1 l2 (plain i)⟩
    rw [abs_nsq_eq_norm_sq (comm k)]
    nlinarith [norm_nonneg ((pol E).intMatrixToEuclidean (pol E) (c.ε i k))]
  have : Nonempty (M.theta hg).Pt := ex.exists.choose_spec.nonempty
  obtain ⟨y, ex⟩ := I.skolem ex
  obtain ⟨T, H⟩ := I.skolem ex
  have small : (M.theta hg).Small y := .of_forall_gt fun ε hε => ((hp.rpow ε).sizeLE.mono (mul_one _).le).of_le (by
    filter_upwards [(tendsto_natCast_atTop_iff.1 (hp.tendsto_atTop one_pos)).eventually (M.tsimerman g hε), H] with i le H
    exact (abs_of_nonneg (zero_le_one.trans (Theta.Family.one_le_h _ _))).trans_le (H.1.trans le))
  have small' (σ : I → GalQ) : (M.theta hg).Small fun i => (M.rational hg).conj (σ i) (y i) :=
    small.congr (.of_forall fun _ => ((M.rational hg).h_conj ..).symm)
  have anch : ∀ᶠ ω in I.nearly fun i => W.anchored (G i) (v i),
      Shtuka.Anchored W (fun i => (D.A (a i)).rep) (fun i => D.v (a i)) (fun i => W.mover (v i) (ω i)) ω :=
    (W.nearly_anchored (.of_forall op) v).mono fun ω k => ⟨⟨.of_forall fun _ => D.isPrime _, .of_forall fun _ => D.good _, hp.moderate⟩,
      .of_forall fun _ => D.frob _, k.mono fun i k => leG i k.2, k.mono fun i k => (Preworld.prime_eq_mover_smul k.1).trans (by rw [pri])⟩
  obtain ⟨d, c', hd, null, fit⟩ := Entries.test (W := W) (ρ := V.base.conj) (c := fun i => co (T i) (c.c i)) (x := x) (lowLattice_Z hp)
    (Abelian.Vectors.small_conj D hp 1) small mK intSize_one (fun i => (vp i).symm ▸ D.isPrime _)
    ⟨_, .of_forall fun i => ⟨op i, index i⟩⟩ (H.mono fun _ H => H.2.2.2) (by
      have le := W.nearly_anchored_le_above (.of_forall index) v
      simp only [vp] at le
      filter_upwards [anch, le (coaction_entries_integral hp fx coacts c hg)] with ω A fit f f' r t _ size lin
      obtain ⟨u, hu⟩ := I.skolem (lin.mono fun _ => And.left)
      obtain ⟨u', hu'⟩ := I.skolem (lin.mono fun _ => And.right)
      have size : I.SizeLE _ (2 * t) := size.pow 2
      obtain ⟨d, hd, b⟩ := fit _ A u u' _ (hu.mono fun _ => And.left) (hu'.mono fun _ => And.left)
        (size.of_le (hu.mono fun _ k => k.2.1)) (size.of_le (hu'.mono fun _ k => k.2.1))
      refine ⟨d, fun i => d i • sandwich (f' i) (co (T i) (c.c i)) (f i), hd,
        Index.Null.zero.of_eq fun i => (sub_eq_zero.2 (one_smul _ _).symm).symm, b.of_eq ?_⟩
      filter_upwards [hu, hu'] with i k k'
      rw [k.2.2, k'.2.2, sandwich_co, ← toLift, ← twist_co]
      exact (map_zsmul (twistL _ _) _ _).symm)
  obtain ⟨B, nB, acts⟩ := c.acts
  have nd : I.Negligible fun i => d i := hd.sizeLE.of_le (.of_forall fun _ => le_rfl)
  refine ⟨fun i => ⟨v i, G i, y i, fun k => k.elim (co (T i) ((d i * d i) • c.c i)) fun k => unitCo (tate (T i) (T i) (c.ε i k))⟩,
    fun i => (d i * d i : ℤ) * B i, by simpa using (nd.mul nd).mul nB, small, fun k => ?_, fun n hn => ?_⟩
  · filter_upwards [anch, fit] with ω A fit
    have good : ∀ᶠ i in I.𝒰, (M.theta hg).Good ((M.rational hg).conj (W.mover (v i) (ω i)) (y i)) (W.pri (ω i)) := by
      filter_upwards [A.pri, large hp (M.p₁ hg), H] with i e le H
      rw [e]; exact good_conj _ (D.isPrime _) le H.2.1.1
    have β := Shtuka.lowLattice_β W ℤ_[ℓ] fun _ : I => 1
    have l := Abelian.Vectors.lattice_tate (small' _) β good (Fibre.isLattice_β _)
    have l' := Abelian.Vectors.lattice_tate (small' _) (lowLattice_Z hp) good (latticeZ hp A)
    cases k with
    | none =>
      let Φ (i) := twistL ((M.rational hg).gal (W.mover (v i) (ω i)) (y i)) (V.base.conj (W.mover (v i) (ω i)))
      have := (bdd_congr (null.of_eq fun i => congrArg (d i • co (T i) (c.c i) - ·) (one_smul ℤ (c' i))) Φ).2 fit
      refine (((Abelian.Vectors.Map.mk l l' this).zsmul nd).cast fun i => ?_).bdd
      change _ = Φ i (co _ _)
      simp only [map_zsmul, mul_smul]
    | some k =>
      have h1 := (Abelian.Vectors.map_hom (small' fun i => W.mover (v i) (ω i)) (small' fun i => W.mover (v i) (ω i)) β
        (H.mono fun i H => Moduli.theta_isHom (isHom_conj (W.mover (v i) (ω i)) (H.2.2.1 k))) ((c.short k).abs.add (.const 1))).fibre l l
      have h2 := ((Abelian.Vectors.Map.generic β (lowLattice_Z hp) (Shtuka.Z_one (s := 1) W (D.along a hp.moderate).base.small fun _ => one_pos)).fibre
        (Fibre.isLattice_β _) (latticeZ hp A)).tate (small' _) β (lowLattice_Z hp) good
      exact ((h2.comp h1).bdd.mono (by simp)).of_eq (A.mem.mono fun i m => (twist_unitCo _ (V.base.conj_map_one (V.base_G.ge m.1)) _).symm)
  filter_upwards [acts n hn, hd.pos, H, large hp (M.p₁ hg)] with i acts pos ⟨_, ⟨int, fixed⟩, _⟩ le
  obtain ⟨c₁, acts, ent⟩ := acts_co (acts_smul (d := d i * d i) (mul_self_pos.2 (by simpa using pos)) acts) (T i)
  refine ⟨(vp i).trans (D.v_p _), ⟨op i, (leG i).trans inf_le_left, (index i).trans (by omega), le.trans (vp i).ge, ?_⟩,
    c₁, _, acts, fun μ => ⟨ent μ, fun k => entry_unitCo ..⟩⟩
  have prime := D.isPrime (a i)
  choose z near using fun k => Reference.exists_int_near (AlgebraicPrime.isFrob_frob prime) (congrFun (fixed _ (AlgebraicPrime.isFrob_frob prime)) k) (int k)
  refine ⟨z, (pri i).symm ▸ fun k => ⟨int k, AlgebraicPrime.abs_intCast_le prime _, (Reference.abs_le_inv_of_fixed prime (fun σ F => ?_) (near k)).trans
    (le_trans ?_ (Real.add_one_le_exp _))⟩⟩
  · rw [map_sub, map_intCast]; exact congrArg (· - _) (congrFun (fixed σ F) k)
  have half {n : ℕ} (le : 2 ≤ n) : (n : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by exact_mod_cast le)
  linarith [half prime.two_le, half (Nat.le_add_left 2 (D.C * (2 * D.h).factorial))]

end ShtukaTheory.Abelian.Order.Lifts
