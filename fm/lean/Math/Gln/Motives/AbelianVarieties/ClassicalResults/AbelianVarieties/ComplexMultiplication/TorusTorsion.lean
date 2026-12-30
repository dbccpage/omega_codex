import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication.HConjTor
open Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex intMat)

variable {g : ℕ}

def clsHom (g : ℕ) : (HomologyBasisIndex g → ℚ) →+ Tor g := AddMonoidHom.mk' cls fun _ _ => rfl

theorem cls_surjective : Function.Surjective (cls (g := g)) := fun t => by
  choose a ha using fun i => QuotientAddGroup.mk_surjective (t i)
  exact ⟨a, funext ha⟩

theorem cls_eq_iff (a b : HomologyBasisIndex g → ℚ) : cls a = cls b ↔ ∀ i, ∃ k : ℤ, a i - b i = k := by
  refine funext_iff.trans (forall_congr' fun i => sub_eq_zero.symm.trans ((AddCircle.coe_eq_zero_iff (1 : ℚ) (x := a i - b i)).trans ?_))
  simp only [zsmul_eq_mul, mul_one]
  exact exists_congr fun _ => eq_comm

theorem cls_eq_iff_real (a b : HomologyBasisIndex g → ℚ) : cls a = cls b ↔ ∀ i, ∃ k : ℤ, (a i : ℝ) - (b i : ℝ) = k :=
  (cls_eq_iff a b).trans (forall_congr' fun _ => exists_congr fun _ => by norm_cast)

theorem act_cls (c : Mx g ℤ) (a : HomologyBasisIndex g → ℚ) : act c (cls a) = cls (intMat ℚ c *ᵥ a) := by
  funext i
  have := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) (fun k => c i k • a k) Finset.univ
  refine this.symm.trans (congrArg (QuotientAddGroup.mk' _) ?_)
  simp [mulVec, dotProduct]

theorem cast_mulVec (c : Mx g ℤ) (a : HomologyBasisIndex g → ℚ) : (fun i => ((intMat ℚ c *ᵥ a) i : ℝ)) = intMat ℝ c *ᵥ fun i => (a i : ℝ) := by
  funext i
  simp [mulVec, dotProduct]

theorem mulVec_div (K : Type) [Field K] (c : Mx g ℤ) (a : HomologyBasisIndex g → ℤ) (n : K) :
    (intMat K c *ᵥ fun i => (a i : K) / n) = fun i => ((c *ᵥ a) i : K) / n := by
  funext i
  simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc]

theorem exists_nsmul (t : Tor g) : ∃ n : ℕ, 0 < n ∧ n • t = 0 := by
  obtain ⟨a, rfl⟩ := cls_surjective t
  refine ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos, ((clsHom g).map_nsmul _ a).symm.trans ((cls_eq_iff _ 0).2 fun i => ?_)⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)
  refine ⟨k * (a i).num, ?_⟩
  rw [hk, Pi.smul_apply, Pi.zero_apply, sub_zero, nsmul_eq_mul]
  push_cast
  rw [← Rat.den_mul_eq_num]
  ring

theorem surjective_of_injective (κ : Tor g →+ Tor g) (h : Function.Injective κ) : Function.Surjective κ := fun t => by
  obtain ⟨n, hn, ht⟩ := exists_nsmul t
  have fin : {s : Tor g | n • s = 0}.Finite :=
    (Set.Finite.pi' fun _ : HomologyBasisIndex g => AddCircle.finite_torsion (1 : ℚ) hn).subset fun s hs i => congrFun hs i
  have maps : Set.MapsTo κ {s : Tor g | n • s = 0} {s : Tor g | n • s = 0} := fun s hs =>
    (map_nsmul κ n s).symm.trans ((congrArg κ hs).trans κ.map_zero)
  obtain ⟨s, -, hs⟩ := ((fin.injOn_iff_bijOn_of_mapsTo maps).1 h.injOn).surjOn ht
  exact ⟨s, hs⟩

def fr (g M : ℕ) : (HomologyBasisIndex g → ℤ) →+ Tor g := AddMonoidHom.mk' (fun a => cls fun i => a i / M) fun a b => by
  refine Eq.trans (congrArg cls (funext fun i => ?_)) ((clsHom g).map_add _ _)
  simp [add_div]

variable {M : ℕ}

theorem act_fr (c : Mx g ℤ) (a : HomologyBasisIndex g → ℤ) : act c (fr g M a) = fr g M (c *ᵥ a) :=
  (act_cls c _).trans (congrArg cls (mulVec_div ℚ c a M))

theorem nsmul_fr (hM : 0 < M) (a : HomologyBasisIndex g → ℤ) : M • fr g M a = 0 := by
  refine ((clsHom g).map_nsmul M _).symm.trans ((cls_eq_iff _ 0).2 fun i => ⟨a i, ?_⟩)
  have : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [Pi.smul_apply, Pi.zero_apply, sub_zero, nsmul_eq_mul, mul_div_cancel₀ _ this]

theorem exists_fr (hM : 0 < M) {t : Tor g} (h : M • t = 0) : ∃ a, fr g M a = t := by
  obtain ⟨a, rfl⟩ := cls_surjective t
  choose k hk using (cls_eq_iff _ 0).1 (((clsHom g).map_nsmul M a).trans h)
  refine ⟨k, congrArg cls (funext fun i => ?_)⟩
  have : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [← hk, Pi.smul_apply, Pi.zero_apply, sub_zero, nsmul_eq_mul, mul_div_cancel_left₀ _ this]

theorem exists_matrix (hM : 0 < M) (κ : Tor g →+ Tor g) : ∃ G : Mx g ℤ, ∀ a, κ (fr g M a) = fr g M (G *ᵥ a) := by
  choose b hb using fun k : HomologyBasisIndex g => exists_fr hM (t := κ (fr g M (Pi.single k 1))) (by rw [← map_nsmul, nsmul_fr hM, map_zero])
  have : (κ.comp (fr g M)).toIntLinearMap = (fr g M).toIntLinearMap ∘ₗ (Matrix.of fun i k => b k i).mulVecLin :=
    (Pi.basisFun ℤ (HomologyBasisIndex g)).ext fun k => by
      rw [Pi.basisFun_apply]
      exact (hb k).symm.trans (congrArg (fr g M) (mulVec_single_one (Matrix.of fun i k => b k i) k).symm)
  exact ⟨_, fun a => LinearMap.congr_fun this a⟩

theorem congr_of_fr (hM : 0 < M) {A B : Mx g ℤ} (h : ∀ a, fr g M (A *ᵥ a) = fr g M (B *ᵥ a)) : ∃ w, A - B = M • w := by
  choose w hw using fun k => (cls_eq_iff _ _).1 (h (Pi.single k 1))
  refine ⟨Matrix.of fun i k => w k i, Matrix.ext fun i k => ?_⟩
  have h0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have := hw k i
  rw [mulVec_single_one, mulVec_single_one, ← sub_div, div_eq_iff h0] at this
  have h₁ : A i k - B i k = w k i * M := by exact_mod_cast this
  rw [Matrix.sub_apply, h₁, Matrix.smul_apply, nsmul_eq_mul, mul_comm]
  rfl

theorem comm_of_fr (hM : 0 < M) {κ : Tor g ≃+ Tor g} {G c c' : Mx g ℤ} (hG : ∀ a, κ (fr g M a) = fr g M (G *ᵥ a))
    (h : ∀ t, κ (act c t) = act c' (κ t)) : ∃ w, G * c - c' * G = M • w :=
  congr_of_fr hM fun a => by rw [← mulVec_mulVec, ← mulVec_mulVec, ← hG, ← act_fr, h, hG, act_fr]

theorem coprime_of_fr (hM : 0 < M) {κ : Tor g ≃+ Tor g} {G : Mx g ℤ} (hG : ∀ a, κ (fr g M a) = fr g M (G *ᵥ a)) : IsCoprime G.det M := by
  obtain ⟨H, hH⟩ := exists_matrix hM κ.symm.toAddMonoidHom
  obtain ⟨w, hw⟩ := congr_of_fr hM (A := H * G) (B := 1) fun a => by
    rw [← mulVec_mulVec, ← hH, ← hG, one_mulVec]
    exact κ.symm_apply_apply _
  have h₁ := congrArg (Int.castRingHom (ZMod M)).mapMatrix hw
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod M), ZMod.natCast_self, zero_smul, map_sub, map_one, sub_eq_zero] at h₁
  have h₂ := ((Int.castRingHom (ZMod M)).map_det (H * G)).trans ((congrArg det h₁).trans det_one)
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((H * G).det - 1) M).1 (by rw [Int.cast_sub, Int.cast_one]; exact sub_eq_zero.2 h₂)
  rw [det_mul] at hk
  exact ⟨H.det, -k, by linear_combination hk⟩

theorem exists_equiv {A A' : Type} [Group A] [Group A'] (q : Multiplicative (HomologyBasisIndex g → ℚ) →* A) (q' : Multiplicative (HomologyBasisIndex g → ℚ) →* A')
    (hq : ∀ a b, q (.ofAdd a) = q (.ofAdd b) ↔ cls a = cls b) (hq' : ∀ a b, q' (.ofAdd a) = q' (.ofAdd b) ↔ cls a = cls b)
    (onto : ∀ (y : A') (n : ℕ), 0 < n → y ^ n = 1 → ∃ b, q' (.ofAdd b) = y) (m : A →* A') (hm : Function.Injective m) :
    ∃ κ : Tor g ≃+ Tor g, ∀ a b, κ (cls a) = cls b ↔ m (q (.ofAdd a)) = q' (.ofAdd b) := by
  have key (t : Tor g) : ∃ s : Tor g, ∀ a b, cls a = t → (s = cls b ↔ m (q (.ofAdd a)) = q' (.ofAdd b)) := by
    obtain ⟨a₀, rfl⟩ := cls_surjective t
    obtain ⟨n, hn, h⟩ := exists_nsmul (cls a₀)
    have h₁ := (hq (n • a₀) 0).2 (((clsHom g).map_nsmul n a₀).trans h)
    rw [ofAdd_nsmul, map_pow, ofAdd_zero, map_one] at h₁
    obtain ⟨b₀, hb⟩ := onto (m (q (.ofAdd a₀))) n hn (by rw [← map_pow, h₁, map_one])
    exact ⟨cls b₀, fun a b ha => by rw [(hq _ _).2 ha, ← hb, hq']⟩
  choose k hk using key
  let κ : Tor g →+ Tor g := AddMonoidHom.mk' k fun s t => by
    obtain ⟨a, rfl⟩ := cls_surjective s
    obtain ⟨a', rfl⟩ := cls_surjective t
    obtain ⟨b, hb⟩ := cls_surjective (k (cls a))
    obtain ⟨b', hb'⟩ := cls_surjective (k (cls a'))
    rw [← hb, ← hb']
    refine (hk _ (a + a') (b + b') rfl).2 ?_
    rw [ofAdd_add, ofAdd_add, map_mul, map_mul, map_mul, (hk _ a b rfl).1 hb.symm, (hk _ a' b' rfl).1 hb'.symm]
  have inj : Function.Injective κ := (injective_iff_map_eq_zero κ).2 fun t ht => by
    obtain ⟨a, rfl⟩ := cls_surjective t
    refine (hq a 0).1 (hm (((hk _ a 0 rfl).1 ht).trans ?_))
    rw [ofAdd_zero, map_one, map_one, map_one]
  exact ⟨AddEquiv.ofBijective κ ⟨inj, surjective_of_injective κ inj⟩, fun a b => hk _ a b rfl⟩

end AbelianMotives.ClassicalResults₂.ComplexMultiplication.HConjTor
