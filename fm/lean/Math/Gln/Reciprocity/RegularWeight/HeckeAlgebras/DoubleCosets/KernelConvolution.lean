import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
section

noncomputable section
namespace EichlerShimuraIwahori
namespace DoubleCosetConvolution₂
open IwahoriHeckeStatements

variable {G : Type} [Group G] {A : Type} [CommRing A] (H : Subgroup G)

theorem out_mul (w : G) : ∃ h ∈ H, w = ((w : G ⧸ H).out) * h := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H w
  refine ⟨h⁻¹, H.inv_mem h.2, ?_⟩
  rw [hh, mul_assoc, mul_inv_cancel, mul_one]

theorem term_eq {f g : G → A} (hf : ∀ a ∈ H, ∀ b ∈ H, ∀ x, f (a * x * b) = f x)
    (hg : ∀ a ∈ H, ∀ b ∈ H, ∀ x, g (a * x * b) = g x) (z x : G) :
    f ((z : G ⧸ H).out) * g ((z : G ⧸ H).out⁻¹ * x) = f z * g (z⁻¹ * x) := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H z
  rw [hh]
  have e1 : f (z * h) = f z := by simpa using hf 1 H.one_mem h h.2 z
  have e2 : g ((z * h)⁻¹ * x) = g (z⁻¹ * x) := by
    have := hg (h : G)⁻¹ (H.inv_mem h.2) 1 H.one_mem (z⁻¹ * x)
    simpa [mul_assoc] using this
  rw [e1, e2]

theorem cosetKernelConvolution_biinvariant {f g : G → A} (hf : ∀ a ∈ H, ∀ b ∈ H, ∀ x, f (a * x * b) = f x)
    (hg : ∀ a ∈ H, ∀ b ∈ H, ∀ x, g (a * x * b) = g x) :
    ∀ a ∈ H, ∀ b ∈ H, ∀ x, cosetKernelConvolution₂ H f g (a * x * b) = cosetKernelConvolution₂ H f g x := by
  intro a ha b hb x
  unfold cosetKernelConvolution₂
  have e1 : ∀ y : G ⧸ H, g (y.out⁻¹ * (a * x * b)) = g (y.out⁻¹ * (a * x)) := fun y => by
    have := hg 1 H.one_mem b hb (y.out⁻¹ * (a * x))
    simpa [mul_assoc] using this
  simp only [e1]
  refine (finsum_comp_equiv (MulAction.toPerm a : Equiv.Perm (G ⧸ H))).symm.trans (finsum_congr fun y => ?_)
  have ey : (MulAction.toPerm a : Equiv.Perm (G ⧸ H)) y = ((a * y.out : G) : G ⧸ H) := by
    conv_lhs => rw [← QuotientGroup.out_eq' y]
    rfl
  rw [ey, term_eq H hf hg, ← term_eq H hf hg y.out x, QuotientGroup.out_eq']
  have e2 : f (a * y.out) = f y.out := by simpa using hf a ha 1 H.one_mem y.out
  rw [e2, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem exists_ne_zero_of_convolution_ne_zero {f g : G → A} (x : G) (hx : cosetKernelConvolution₂ H f g x ≠ 0) :
    ∃ z : G, f z ≠ 0 ∧ g (z⁻¹ * x) ≠ 0 := by
  unfold cosetKernelConvolution₂ at hx
  by_contra hc
  push Not at hc
  apply hx
  have e : ∀ y : G ⧸ H, f y.out * g (y.out⁻¹ * x) = 0 := fun y => by
    by_cases h0 : f y.out = 0
    · rw [h0, zero_mul]
    · rw [hc _ h0, mul_zero]
  simp only [e, finsum_zero]

theorem coset_mem (s : G) (hfin : Set.Finite {y : G ⧸ H | ∃ a ∈ H, y = ((a * s : G) : G ⧸ H)})
    (a : G) (ha : a ∈ H) (b : G) (hb : b ∈ H) : ((a * s * b : G) : G ⧸ H) ∈ hfin.toFinset := by
  rw [Set.Finite.mem_toFinset]
  refine ⟨a, ha, QuotientGroup.eq.mpr ?_⟩
  simpa [mul_assoc] using hb

open Classical in
theorem goodK_convolution (hfin : ∀ s : G, Set.Finite {y : G ⧸ H | ∃ a ∈ H, y = ((a * s : G) : G ⧸ H)})
    (f g : G → A) (hf : GoodK H f) (hg : GoodK H g) : GoodK H (cosetKernelConvolution₂ H f g) := by
  obtain ⟨hf1, Sf, hSf⟩ := hf
  obtain ⟨hg1, Sg, hSg⟩ := hg
  refine ⟨cosetKernelConvolution_biinvariant H hf1 hg1, Sf.biUnion fun s => Sg.biUnion fun t =>
    ((hfin s).toFinset ×ˢ (hfin t).toFinset).image fun p => p.1.out * p.2.out, fun x hx => ?_⟩
  obtain ⟨z, hz1, hz2⟩ := exists_ne_zero_of_convolution_ne_zero H x hx
  obtain ⟨s, hs, a, ha, b, hb, rfl⟩ := hSf z hz1
  obtain ⟨t, ht, c, hc, d, hd, hx'⟩ := hSg _ hz2
  obtain ⟨h₁, hh₁, e1⟩ := out_mul H (a * s * b)
  obtain ⟨h₂, hh₂, e2⟩ := out_mul H (h₁ * c * t * d)
  refine ⟨((a * s * b : G) : G ⧸ H).out * ((h₁ * c * t * d : G) : G ⧸ H).out, ?_, 1, H.one_mem, h₂, hh₂, ?_⟩
  · rw [Finset.mem_biUnion]
    refine ⟨s, hs, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨t, ht, ?_⟩
    rw [Finset.mem_image]
    refine ⟨(_, _), Finset.mem_product.mpr ⟨coset_mem H s (hfin s) a ha b hb,
      ?_⟩, rfl⟩
    exact coset_mem H t (hfin t) (h₁ * c) (H.mul_mem hh₁ hc) d hd
  · have ex : x = a * s * b * (c * t * d) := by rw [← hx']; group
    rw [one_mul, mul_assoc, ← e2, ex]
    conv_lhs => rw [e1]
    group

end DoubleCosetConvolution₂
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace UniformizerDigits
open IwahoriHeckeStatements ResidueClassRepresentatives

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K)

def digitShift (x : K) : K := (x - rOf (L := L) x) * ((L.ϖ⁻¹ : Kˣ) : K)

theorem digitShift_mem_integers {x : K} (hx : x ∈ L.O) : digitShift L x ∈ L.O := (rOf_mem (L := L) x hx).2

theorem iter_mem {x : K} (hx : x ∈ L.O) (n : ℕ) : (digitShift L)^[n] x ∈ L.O := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact digitShift_mem_integers L ih

def firstDigits (N : ℕ) (x : K) : Fin N → K := fun n => rOf (L := L) ((digitShift L)^[n] x)

theorem firstDigits_mem_rep {x : K} (hx : x ∈ L.O) (N : ℕ) (n : Fin N) : firstDigits L N x n ∈ L.rep :=
  (rOf_mem (L := L) _ (iter_mem L hx n)).1

theorem sub_mul_mem_of_firstDigits_eq (N : ℕ) : ∀ x y : K, x ∈ L.O → y ∈ L.O → firstDigits L N x = firstDigits L N y →
    (x - y) * ((L.ϖ⁻¹ : Kˣ) : K) ^ N ∈ L.O := by
  induction N with
  | zero => intro x y hx hy _; rw [pow_zero, mul_one]; exact Subring.sub_mem _ hx hy
  | succ N ih =>
    intro x y hx hy h
    have h0 : rOf (L := L) x = rOf (L := L) y := by
      have := congrFun h ⟨0, Nat.succ_pos N⟩
      simpa [firstDigits] using this
    have h1 : firstDigits L N (digitShift L x) = firstDigits L N (digitShift L y) := by
      funext n
      have := congrFun h ⟨n + 1, by omega⟩
      simpa [firstDigits, Function.iterate_succ_apply] using this
    have := ih _ _ (digitShift_mem_integers L hx) (digitShift_mem_integers L hy) h1
    have e : (digitShift L x - digitShift L y) * ((L.ϖ⁻¹ : Kˣ) : K) ^ N = (x - y) * ((L.ϖ⁻¹ : Kˣ) : K) ^ (N + 1) := by
      unfold digitShift; rw [h0]; ring
    rwa [e] at this

theorem exists_mul_uniformizer_pow_mem (x : K) : ∃ k : ℕ, x * (L.ϖ : K) ^ k ∈ L.O := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, zero_mul]; exact Subring.zero_mem _⟩
  obtain ⟨n, u, hu, -, rfl⟩ := L.val x hx
  rcases n with j | j
  · refine ⟨0, ?_⟩
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, pow_zero, mul_one]
    exact Subring.mul_mem _ (Subring.pow_mem _ L.ϖ_mem _) hu
  · refine ⟨j + 1, ?_⟩
    rw [zpow_negSucc, mul_right_comm, ← Units.val_pow_eq_pow_val, Units.inv_mul, one_mul]
    exact hu

theorem mul_uniformizer_pow_add_mem_integers {x : K} {k : ℕ} (h : x * (L.ϖ : K) ^ k ∈ L.O) (j : ℕ) : x * (L.ϖ : K) ^ (k + j) ∈ L.O := by
  rw [pow_add, ← mul_assoc]; exact Subring.mul_mem _ h (Subring.pow_mem _ L.ϖ_mem _)

theorem exists_mul_pow_mem_integers {m : ℕ} (M : Matrix (Fin m) (Fin m) K) : ∃ k : ℕ, ∀ a b, M a b * (L.ϖ : K) ^ k ∈ L.O := by
  choose kf hk using fun a b => exists_mul_uniformizer_pow_mem L (M a b)
  refine ⟨∑ p : Fin m × Fin m, kf p.1 p.2, fun a b => ?_⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := fun p : Fin m × Fin m => kf p.1 p.2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (a, b)))
  rw [hj]; exact mul_uniformizer_pow_add_mem_integers L (hk a b) j

end UniformizerDigits
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace PrincipalCongruenceMatrices
open IwahoriHeckeStatements ResidueClassRepresentatives

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ}

theorem uniformizerDvd_mul_mul_of_bounded {P X Q : K} {k : ℕ} (hP : P * (L.ϖ : K) ^ k ∈ L.O) (hQ : Q * (L.ϖ : K) ^ k ∈ L.O)
    (hX : X * ((L.ϖ⁻¹ : Kˣ) : K) ^ (2 * k + 1) ∈ L.O) : PiD L (P * X * Q) := by
  unfold PiD
  have h : (L.ϖ : K) ^ k * (L.ϖ : K) ^ k * ((L.ϖ⁻¹ : Kˣ) : K) ^ (2 * k + 1) = ((L.ϖ⁻¹ : Kˣ) : K) := by
    have e : (L.ϖ : K) ^ k * (L.ϖ : K) ^ k * ((L.ϖ⁻¹ : Kˣ) : K) ^ (2 * k + 1) =
        ((L.ϖ : K) * ((L.ϖ⁻¹ : Kˣ) : K)) ^ (2 * k) * ((L.ϖ⁻¹ : Kˣ) : K) := by ring
    rw [e, Units.mul_inv, one_pow, one_mul]
  have e2 : P * X * Q * ((L.ϖ⁻¹ : Kˣ) : K) =
      (P * (L.ϖ : K) ^ k) * (X * ((L.ϖ⁻¹ : Kˣ) : K) ^ (2 * k + 1)) * (Q * (L.ϖ : K) ^ k) := by
    linear_combination (-(P * X * Q)) * h
  rw [e2]
  exact Subring.mul_mem _ (Subring.mul_mem _ hP hX) hQ

theorem uniformizerDvd_matrix_mul_entry (k : ℕ) (P B D Q : Matrix (Fin m) (Fin m) K) (hP : ∀ i j, P i j * (L.ϖ : K) ^ k ∈ L.O)
    (hQ : ∀ i j, Q i j * (L.ϖ : K) ^ k ∈ L.O) (hB : hasIntegralEntries₂ L m B)
    (hD : ∀ i j, D i j * ((L.ϖ⁻¹ : Kˣ) : K) ^ (2 * k + 1) ∈ L.O) (i j : Fin m) :
    PiD L ((P * (B * D) * Q) i j) := by
  have hBD : ∀ c d, (B * D) c d * ((L.ϖ⁻¹ : Kˣ) : K) ^ (2 * k + 1) ∈ L.O := fun c d => by
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Subring.sum_mem _ fun e _ => by rw [mul_assoc]; exact Subring.mul_mem _ (hB c e) (hD e d)
  rw [Matrix.mul_apply]
  refine uniformizer_dvd_sum (L := L) _ _ fun d _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact uniformizer_dvd_sum (L := L) _ _ fun c _ => uniformizerDvd_mul_mul_of_bounded L (hP i c) (hQ d j) (hBD c d)

theorem one_add_int {E : Matrix (Fin m) (Fin m) K} (hE : ∀ i j, PiD L (E i j)) : hasIntegralEntries₂ L m (1 + E) :=
  fun a b => by
    rw [Matrix.add_apply]
    exact Subring.add_mem _ (ElementaryUnipotentIwahori.one_int a b) (mem_integers_of_uniformizer_dvd (hE a b))

theorem one_add_low {E : Matrix (Fin m) (Fin m) K} (hE : ∀ i j, PiD L (E i j)) : hasLowerEntriesInMaximalIdeal L m (1 + E) :=
  fun a b hab => by
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hab).symm, zero_add]
    exact hE a b

end PrincipalCongruenceMatrices
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriDigitFiniteOrbit
open IwahoriHeckeStatements ResidueClassRepresentatives UniformizerDigits PrincipalCongruenceMatrices

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ}

theorem conj_eq (s a a' : GL (Fin m) K) :
    (((a * s)⁻¹ * (a' * s) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      1 + ((s⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
        ((a' : Matrix (Fin m) (Fin m) K) - (a : Matrix (Fin m) (Fin m) K))) * (s : Matrix (Fin m) (Fin m) K) := by
  have hBa : ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (a : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hPQ : ((s⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (s : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [mul_sub, hBa, mul_sub, sub_mul, mul_one, hPQ]
  simp only [mul_inv_rev, Units.val_mul, mul_assoc]
  abel

theorem conj_good (s a a' : GL (Fin m) K) (k : ℕ)
    (hP : ∀ i j, ((s⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j * (L.ϖ : K) ^ k ∈ L.O)
    (hQ : ∀ i j, (s : Matrix (Fin m) (Fin m) K) i j * (L.ϖ : K) ^ k ∈ L.O)
    (ha : a ∈ iwahoriSubgroup L m)
    (hD : ∀ i j, ((a' : Matrix (Fin m) (Fin m) K) i j - (a : Matrix (Fin m) (Fin m) K) i j) *
      ((L.ϖ⁻¹ : Kˣ) : K) ^ (2 * k + 1) ∈ L.O) :
    hasIntegralEntries₂ L m (((a * s)⁻¹ * (a' * s) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) ∧
      hasLowerEntriesInMaximalIdeal L m (((a * s)⁻¹ * (a' * s) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
  have hE := uniformizerDvd_matrix_mul_entry L k _ _ ((a' : Matrix (Fin m) (Fin m) K) - (a : Matrix (Fin m) (Fin m) K)) _ hP hQ (ElementaryUnipotentIwahori.mem_int' ha) (fun i j => by rw [Matrix.sub_apply]; exact hD i j)
  rw [conj_eq]
  exact ⟨one_add_int L hE, one_add_low L hE⟩

def firstDigitsMatrix (N : ℕ) (a : GL (Fin m) K) : Fin m → Fin m → Fin N → K :=
  fun i j => firstDigits L N ((a : Matrix (Fin m) (Fin m) K) i j)

theorem coset_eq (s a a' : GL (Fin m) K) (k : ℕ)
    (hP : ∀ i j, ((s⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j * (L.ϖ : K) ^ k ∈ L.O)
    (hQ : ∀ i j, (s : Matrix (Fin m) (Fin m) K) i j * (L.ϖ : K) ^ k ∈ L.O)
    (ha : a ∈ iwahoriSubgroup L m) (ha' : a' ∈ iwahoriSubgroup L m) (he : firstDigitsMatrix L (2 * k + 1) a = firstDigitsMatrix L (2 * k + 1) a') :
    ((a * s : GL (Fin m) K) : GL (Fin m) K ⧸ iwahoriSubgroup L m) = ((a' * s : GL (Fin m) K) : GL (Fin m) K ⧸ iwahoriSubgroup L m) := by
  have hD : ∀ i j, ((a' : Matrix (Fin m) (Fin m) K) i j - (a : Matrix (Fin m) (Fin m) K) i j) *
      ((L.ϖ⁻¹ : Kˣ) : K) ^ (2 * k + 1) ∈ L.O := fun i j =>
    sub_mul_mem_of_firstDigits_eq L _ _ _ (ElementaryUnipotentIwahori.mem_int ha' i j) (ElementaryUnipotentIwahori.mem_int ha i j) (congrFun (congrFun he i) j).symm
  have hD' : ∀ i j, ((a : Matrix (Fin m) (Fin m) K) i j - (a' : Matrix (Fin m) (Fin m) K) i j) *
      ((L.ϖ⁻¹ : Kˣ) : K) ^ (2 * k + 1) ∈ L.O := fun i j =>
    sub_mul_mem_of_firstDigits_eq L _ _ _ (ElementaryUnipotentIwahori.mem_int ha i j) (ElementaryUnipotentIwahori.mem_int ha' i j) (congrFun (congrFun he i) j)
  obtain ⟨h1, h2⟩ := conj_good L s a a' k hP hQ ha hD
  obtain ⟨h3, -⟩ := conj_good L s a' a k hP hQ ha' hD'
  refine QuotientGroup.eq.mpr (ElementaryUnipotentIwahori.mem_iwahoriSubgroup_of_inv_integral _ h1 ?_ h2)
  have e : ((a * s)⁻¹ * (a' * s))⁻¹ = (a' * s)⁻¹ * (a * s) := by group
  rw [e]; exact h3

open Classical in
def cosetOfDigitData (N : ℕ) (s : GL (Fin m) K) (t : Fin m → Fin m → Fin N → K) : GL (Fin m) K ⧸ iwahoriSubgroup L m :=
  if h : ∃ a ∈ iwahoriSubgroup L m, firstDigitsMatrix L N a = t then ((h.choose * s : GL (Fin m) K) : GL (Fin m) K ⧸ iwahoriSubgroup L m)
  else ((s : GL (Fin m) K) : GL (Fin m) K ⧸ iwahoriSubgroup L m)

theorem fin_orb (s : GL (Fin m) K) :
    Set.Finite {y : GL (Fin m) K ⧸ iwahoriSubgroup L m | ∃ a ∈ iwahoriSubgroup L m, y = ((a * s : GL (Fin m) K) : GL (Fin m) K ⧸ iwahoriSubgroup L m)} := by
  obtain ⟨k1, h1⟩ := exists_mul_pow_mem_integers L ((s⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
  obtain ⟨k2, h2⟩ := exists_mul_pow_mem_integers L (s : Matrix (Fin m) (Fin m) K)
  have hP : ∀ i j, ((s⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j * (L.ϖ : K) ^ (k1 + k2) ∈ L.O :=
    fun i j => mul_uniformizer_pow_add_mem_integers L (h1 i j) k2
  have hQ : ∀ i j, (s : Matrix (Fin m) (Fin m) K) i j * (L.ϖ : K) ^ (k1 + k2) ∈ L.O :=
    fun i j => by rw [add_comm]; exact mul_uniformizer_pow_add_mem_integers L (h2 i j) k1
  set N := 2 * (k1 + k2) + 1
  have hT : (firstDigitsMatrix L N '' (iwahoriSubgroup L m : Set (GL (Fin m) K))).Finite := by
    refine Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin m => Set.pi Set.univ fun _ : Fin m =>
      Set.pi Set.univ fun _ : Fin N => (L.rep : Set K)) fun _ => Set.Finite.pi fun _ =>
      Set.Finite.pi fun _ => L.rep.finite_toSet) ?_
    rintro t ⟨a, ha, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    intro i j n
    exact firstDigits_mem_rep L (ElementaryUnipotentIwahori.mem_int ha i j) N n
  refine Set.Finite.subset (hT.image (cosetOfDigitData L N s)) ?_
  rintro y ⟨a, ha, rfl⟩
  refine ⟨firstDigitsMatrix L N a, ⟨a, ha, rfl⟩, ?_⟩
  have h : ∃ a' ∈ iwahoriSubgroup L m, firstDigitsMatrix L N a' = firstDigitsMatrix L N a := ⟨a, ha, rfl⟩
  unfold cosetOfDigitData
  rw [dif_pos h]
  exact coset_eq L s _ a _ hP hQ h.choose_spec.1 ha h.choose_spec.2

end IwahoriDigitFiniteOrbit
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori

theorem good_convolution_iwahori {K : Type} [Field K] (L : EichlerShimuraIwahori.IwahoriHeckeStatements.DiscretelyValuedFieldData K) (m : ℕ) {A : Type} [CommRing A]
    (f g : GL (Fin m) K → A) (hf : EichlerShimuraIwahori.IwahoriHeckeStatements.GoodK (EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m) f)
    (hg : EichlerShimuraIwahori.IwahoriHeckeStatements.GoodK (EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m) g) :
    EichlerShimuraIwahori.IwahoriHeckeStatements.GoodK (EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m) (EichlerShimuraIwahori.IwahoriHeckeStatements.cosetKernelConvolution₂ (EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m) f g) :=
  DoubleCosetConvolution₂.goodK_convolution _ (IwahoriDigitFiniteOrbit.fin_orb L) f g hf hg

end EichlerShimuraIwahori

end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace ConvolutionLinear
open IwahoriHeckeStatements KernelConvolutionRepresentatives

variable {G : Type} [Group G] {A : Type} [CommRing A] {H : Subgroup G}

theorem cosetKernelConvolution_apply (f g : G → A) (x : G) : cosetKernelConvolution₂ H f g x = ∑ᶠ y : G ⧸ H, f y.out * g (y.out⁻¹ * x) := rfl

structure IsBiinvariantFiniteSupport (H : Subgroup G) (χ : G → A) : Prop where
  rinv : ∀ x, ∀ h ∈ H, χ (x * h) = χ x
  linv : ∀ h ∈ H, ∀ x, χ (h * x) = χ x
  fin : ∃ T : Finset G, ∀ x, χ x ≠ 0 → ∃ t ∈ T, t⁻¹ * x ∈ H

theorem out_smul (g : G) (z : G ⧸ H) : ∃ h ∈ H, ((g • z : G ⧸ H).out) = g * z.out * h := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H (g * z.out)
  refine ⟨h, h.2, ?_⟩
  have e : (g • z : G ⧸ H) = ((g * z.out : G) : G ⧸ H) := by
    conv_lhs => rw [← QuotientGroup.out_eq' z]
    rfl
  rw [e, hh]

theorem reidx (F : G → A) (hF : ∀ x, ∀ h ∈ H, F (x * h) = F x) (g : G) :
    ∑ᶠ y : G ⧸ H, F y.out = ∑ᶠ z : G ⧸ H, F (g * z.out) := by
  refine (finsum_comp_equiv (MulAction.toPerm g : Equiv.Perm (G ⧸ H)) (f := fun y => F y.out)).symm.trans ?_
  refine finsum_congr fun z => ?_
  obtain ⟨h, hh, e⟩ := out_smul (H := H) g z
  show F ((g • z : G ⧸ H).out) = _
  rw [e, hF _ h hh]

theorem cosetKernelConvolution_leftInvariant {f ψ : G → A} (hfr : ∀ x, ∀ h ∈ H, f (x * h) = f x) (hfl : ∀ h ∈ H, ∀ x, f (h * x) = f x)
    (hψ : IsLeftInvariantKernel H ψ) : IsLeftInvariantKernel H (cosetKernelConvolution₂ H f ψ) := by
  intro k hk x
  rw [cosetKernelConvolution_apply, cosetKernelConvolution_apply, reidx (fun w => f w * ψ (w⁻¹ * (k * x))) ?_ k]
  · refine finsum_congr fun z => ?_
    show f (k * z.out) * ψ ((k * z.out)⁻¹ * (k * x)) = _
    rw [hfl k hk]
    congr 2
    group
  · intro w h hh
    show f (w * h) * ψ ((w * h)⁻¹ * (k * x)) = f w * ψ (w⁻¹ * (k * x))
    rw [hfr w h hh, mul_inv_rev, mul_assoc, hψ _ (H.inv_mem hh)]

theorem convolution_right_invariant (f : G → A) {ψ : G → A} (hψ : ∀ x, ∀ h ∈ H, ψ (x * h) = ψ x) :
    ∀ x, ∀ h ∈ H, cosetKernelConvolution₂ H f ψ (x * h) = cosetKernelConvolution₂ H f ψ x := by
  intro x h hh
  rw [cosetKernelConvolution_apply, cosetKernelConvolution_apply]
  refine finsum_congr fun y => ?_
  rw [← mul_assoc, hψ _ h hh]

theorem supp_fin {χ : G → A} (hχ : ∃ T : Finset G, ∀ x, χ x ≠ 0 → ∃ t ∈ T, t⁻¹ * x ∈ H) (g : G)
    (Φ : G ⧸ H → A) : (Function.support fun y : G ⧸ H => χ (g * y.out) * Φ y).Finite := by
  classical
  obtain ⟨T, hT⟩ := hχ
  refine (T.image fun t => ((g⁻¹ * t : G) : G ⧸ H)).finite_toSet.subset ?_
  intro y hy
  rw [Function.mem_support] at hy
  have h1 : χ (g * y.out) ≠ 0 := fun h0 => hy (by rw [h0, zero_mul])
  obtain ⟨t, ht, hm⟩ := hT _ h1
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  refine ⟨t, ht, ?_⟩
  rw [← QuotientGroup.out_eq' y, QuotientGroup.eq]
  have : (g⁻¹ * t)⁻¹ * y.out = t⁻¹ * (g * y.out) := by group
  rw [this]; exact hm

theorem isBiinvariantFiniteSupport_indicator {g : G} {ι : Type} [Fintype ι] {r : ι → G} (hR : IsDoubleCosetRepresentatives₂ H g r) : IsBiinvariantFiniteSupport H (doubleCosetIndicator₃ (A := A) H g) where
  rinv x h hh := by
    have := (IwahoriKernelFiniteness.goodInd (A := A) H g).1 1 H.one_mem h hh x
    rwa [one_mul] at this
  linv h hh x := by
    have := (IwahoriKernelFiniteness.goodInd (A := A) H g).1 h hh 1 H.one_mem x
    rwa [mul_one] at this
  fin := by
    classical
    refine ⟨Finset.univ.image r, fun x hx => ?_⟩
    unfold doubleCosetIndicator₃ at hx
    split_ifs at hx with hm
    · obtain ⟨a, ha, b, hb, e⟩ := hm
      obtain ⟨c, hc⟩ := hR.cov a ha
      refine ⟨r c, Finset.mem_image_of_mem _ (Finset.mem_univ c), ?_⟩
      rw [e, ← mul_assoc]; exact H.mul_mem hc hb
    · exact absurd rfl hx

theorem step_eq {g : G} {ι : Type} [Fintype ι] {r : ι → G} (hR : IsDoubleCosetRepresentatives₂ H g r) {χ : G → A} (hχ : IsBiinvariantFiniteSupport H χ) (x : G) :
    cosetKernelConvolution₂ H (doubleCosetIndicator₃ H g) χ x = ∑ c, χ ((r c)⁻¹ * x) := convolution_indK_eq_sum_representatives hR χ hχ.linv x

theorem isBiinvariantFiniteSupport_indicator_convolution {g : G} {ι : Type} [Fintype ι] {r : ι → G} (hR : IsDoubleCosetRepresentatives₂ H g r) {χ : G → A} (hχ : IsBiinvariantFiniteSupport H χ) :
    IsBiinvariantFiniteSupport H (cosetKernelConvolution₂ H (doubleCosetIndicator₃ H g) χ) where
  rinv := convolution_right_invariant _ hχ.rinv
  linv := cosetKernelConvolution_leftInvariant (isBiinvariantFiniteSupport_indicator (A := A) hR).rinv (isBiinvariantFiniteSupport_indicator (A := A) hR).linv hχ.linv
  fin := by
    classical
    obtain ⟨T, hT⟩ := hχ.fin
    refine ⟨(Finset.univ ×ˢ T).image fun p => r p.1 * p.2, fun x hx => ?_⟩
    rw [step_eq hR hχ] at hx
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨t, ht, hm⟩ := hT _ hc
    refine ⟨r c * t, Finset.mem_image.2 ⟨(c, t), Finset.mem_product.2 ⟨Finset.mem_univ _, ht⟩, rfl⟩, ?_⟩
    rw [mul_inv_rev, mul_assoc]; exact hm

theorem isBiinvariantFiniteSupport_linearCombination {χ₁ χ₂ : G → A} (h₁ : IsBiinvariantFiniteSupport H χ₁) (h₂ : IsBiinvariantFiniteSupport H χ₂) (c₁ c₂ : A) : IsBiinvariantFiniteSupport H (c₁ • χ₁ + c₂ • χ₂) where
  rinv x h hh := by simp only [Pi.add_apply, Pi.smul_apply, h₁.rinv x h hh, h₂.rinv x h hh]
  linv h hh x := by simp only [Pi.add_apply, Pi.smul_apply, h₁.linv h hh x, h₂.linv h hh x]
  fin := by
    classical
    obtain ⟨T₁, hT₁⟩ := h₁.fin
    obtain ⟨T₂, hT₂⟩ := h₂.fin
    refine ⟨T₁ ∪ T₂, fun x hx => ?_⟩
    by_cases e : χ₁ x = 0
    · have : χ₂ x ≠ 0 := fun e2 => hx (by simp [e, e2])
      obtain ⟨t, ht, hm⟩ := hT₂ x this
      exact ⟨t, Finset.mem_union_right _ ht, hm⟩
    · obtain ⟨t, ht, hm⟩ := hT₁ x e
      exact ⟨t, Finset.mem_union_left _ ht, hm⟩

end ConvolutionLinear
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace ConvolutionMass
open IwahoriHeckeStatements KernelConvolutionRepresentatives ConvolutionLinear

variable {G : Type} [Group G] {A : Type} [CommRing A] {H : Subgroup G}

theorem cosetKernelConvolution_assoc {g : G} {ι : Type} [Fintype ι] {r : ι → G} (hR : IsDoubleCosetRepresentatives₂ H g r) {χ φ : G → A} (hχ : IsBiinvariantFiniteSupport H χ)
    (hφ : IsLeftInvariantKernel H φ) : cosetKernelConvolution₂ H (cosetKernelConvolution₂ H (doubleCosetIndicator₃ H g) χ) φ = cosetKernelConvolution₂ H (doubleCosetIndicator₃ H g) (cosetKernelConvolution₂ H χ φ) := by
  funext x
  rw [convolution_indK_eq_sum_representatives hR _ (cosetKernelConvolution_leftInvariant hχ.rinv hχ.linv hφ) x, cosetKernelConvolution_apply]
  simp only [step_eq hR hχ, Finset.sum_mul]
  rw [finsum_sum_comm _ _ (fun c _ => supp_fin hχ.fin (r c)⁻¹ (fun y : G ⧸ H => φ (y.out⁻¹ * x)))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [reidx (fun w => χ ((r c)⁻¹ * w) * φ (w⁻¹ * x)) ?_ (r c), cosetKernelConvolution_apply]
  · refine finsum_congr fun z => ?_
    show χ ((r c)⁻¹ * (r c * z.out)) * φ ((r c * z.out)⁻¹ * x) = _
    rw [← mul_assoc, inv_mul_cancel, one_mul, mul_inv_rev, mul_assoc]
  · intro w h hh
    show χ ((r c)⁻¹ * (w * h)) * φ ((w * h)⁻¹ * x) = χ ((r c)⁻¹ * w) * φ (w⁻¹ * x)
    rw [← mul_assoc, hχ.rinv _ h hh, mul_inv_rev, mul_assoc, hφ _ (H.inv_mem hh)]

theorem representativeSystem_one : IsDoubleCosetRepresentatives₂ H (1 : G) (fun _ : Unit => (1 : G)) where
  mem _ := ⟨1, H.one_mem, 1, H.one_mem, by group⟩
  inj c c' _ := Subsingleton.elim c c'
  cov a ha := ⟨(), by rw [inv_one, one_mul, mul_one]; exact ha⟩

theorem representativeSystem_of_normalizes {Q : G} (hQ : ∀ a ∈ H, Q⁻¹ * a * Q ∈ H) : IsDoubleCosetRepresentatives₂ H Q (fun _ : Unit => Q) where
  mem _ := ⟨1, H.one_mem, 1, H.one_mem, by group⟩
  inj c c' _ := Subsingleton.elim c c'
  cov a ha := ⟨(), by rw [← mul_assoc]; exact hQ a ha⟩

theorem indicator_one_convolution {φ : G → A} (hφ : IsLeftInvariantKernel H φ) : cosetKernelConvolution₂ H (doubleCosetIndicator₃ H 1) φ = φ := by
  funext x
  rw [convolution_indK_eq_sum_representatives representativeSystem_one φ hφ x]
  simp

theorem cosetKernelConvolution_linear_left {χ₁ χ₂ φ : G → A} (h₁ : IsBiinvariantFiniteSupport H χ₁) (h₂ : IsBiinvariantFiniteSupport H χ₂) (c₁ c₂ : A) :
    cosetKernelConvolution₂ H (c₁ • χ₁ + c₂ • χ₂) φ = c₁ • cosetKernelConvolution₂ H χ₁ φ + c₂ • cosetKernelConvolution₂ H χ₂ φ := by
  funext x
  have f₁ := supp_fin h₁.fin 1 (fun y : G ⧸ H => φ (y.out⁻¹ * x))
  have f₂ := supp_fin h₂.fin 1 (fun y : G ⧸ H => φ (y.out⁻¹ * x))
  simp only [one_mul] at f₁ f₂
  simp only [cosetKernelConvolution_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]
  rw [finsum_add_distrib, mul_finsum' _ _ f₁, mul_finsum' _ _ f₂]
  · exact (f₁.subset (Function.support_mul_subset_right _ _))
  · exact (f₂.subset (Function.support_mul_subset_right _ _))

def totalMass₂ (H : Subgroup G) (χ : G → A) : A := ∑ᶠ y : G ⧸ H, χ y.out

theorem mass_indicator_convolution {g : G} {ι : Type} [Fintype ι] {r : ι → G} (hR : IsDoubleCosetRepresentatives₂ H g r) {χ : G → A} (hχ : IsBiinvariantFiniteSupport H χ) :
    totalMass₂ H (cosetKernelConvolution₂ H (doubleCosetIndicator₃ H g) χ) = (Fintype.card ι : A) * totalMass₂ H χ := by
  unfold totalMass₂
  simp only [step_eq hR hχ]
  rw [finsum_sum_comm _ _ (fun c _ => by
    have := supp_fin hχ.fin (r c)⁻¹ (fun _ : G ⧸ H => (1 : A))
    simp only [mul_one] at this
    exact this)]
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [reidx (fun w => χ ((r c)⁻¹ * w)) (fun w h hh => by rw [← mul_assoc, hχ.rinv _ h hh]) (r c)]
  simp only [← mul_assoc, inv_mul_cancel, one_mul]

theorem mass_indicator_one : totalMass₂ H (doubleCosetIndicator₃ (A := A) H 1) = 1 := by
  classical
  unfold totalMass₂
  rw [finsum_eq_single _ ((1 : G) : G ⧸ H)]
  · rw [HeckeQuadraticRelation.ind_one, if_pos]
    have := QuotientGroup.mk_out_eq_mul H (1 : G)
    obtain ⟨h, hh⟩ := this
    rw [hh, one_mul]; exact h.2
  · intro y hy
    rw [HeckeQuadraticRelation.ind_one, if_neg]
    intro hm
    apply hy
    rw [← QuotientGroup.out_eq' y, QuotientGroup.eq, mul_one]
    exact H.inv_mem hm

end ConvolutionMass
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace SimpleHeckeOperator
open IwahoriHeckeStatements KernelConvolutionRepresentatives ConvolutionLinear ConvolutionMass

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} {A : Type} [CommRing A]

def tS (i : ℕ) (ψ : GL (Fin m) K → A) : GL (Fin m) K → A := cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (simpleReflectionGL m i)) ψ

def tS' (i : ℕ) (ψ : GL (Fin m) K → A) : GL (Fin m) K → A := (1 : A) • tS L i ψ + (-((L.q : A) - 1)) • ψ

def tw : List ℕ → (GL (Fin m) K → A) → GL (Fin m) K → A
  | [], ψ => ψ
  | i :: l, ψ => tS L i (tw l ψ)

def tw' : List ℕ → (GL (Fin m) K → A) → GL (Fin m) K → A
  | [], ψ => ψ
  | i :: l, ψ => tw' l (tS' L i ψ)

theorem biinvariantFiniteSupport_smul {ψ : GL (Fin m) K → A} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) (c : A) : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) (c • ψ) := by
  have e : c • ψ = c • ψ + (0 : A) • ψ := by simp
  rw [e]; exact isBiinvariantFiniteSupport_linearCombination hψ hψ c 0

section
variable {L} {i : ℕ} (hi : i + 1 < m)
include hi

theorem nc_tS_of_nc {ψ : GL (Fin m) K → A} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) (tS L i ψ) :=
  isBiinvariantFiniteSupport_indicator_convolution (SimpleReflectionDoubleCoset.rsS hi) hψ

theorem biinvariantFiniteSupport_simpleHeckeScaledInv {ψ : GL (Fin m) K → A} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) (tS' L i ψ) :=
  isBiinvariantFiniteSupport_linearCombination (nc_tS_of_nc hi hψ) hψ _ _

theorem tS_smul_add_smul {ψ₁ ψ₂ : GL (Fin m) K → A} (h₁ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ₁) (h₂ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ₂) (c₁ c₂ : A) :
    tS L i (c₁ • ψ₁ + c₂ • ψ₂) = c₁ • tS L i ψ₁ + c₂ • tS L i ψ₂ := by
  funext x
  unfold tS
  rw [step_eq (SimpleReflectionDoubleCoset.rsS hi) (isBiinvariantFiniteSupport_linearCombination h₁ h₂ c₁ c₂), Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    step_eq (SimpleReflectionDoubleCoset.rsS hi) h₁, step_eq (SimpleReflectionDoubleCoset.rsS hi) h₂]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

theorem simpleHecke_smul {ψ : GL (Fin m) K → A} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) (c : A) : tS L i (c • ψ) = c • tS L i ψ := by
  have e : c • ψ = c • ψ + (0 : A) • ψ := by simp
  rw [e, tS_smul_add_smul hi hψ hψ]; simp

theorem simpleHecke_quadratic_relation {ψ : GL (Fin m) K → A} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) :
    tS L i (tS L i ψ) = ((L.q : A) - 1) • tS L i ψ + (L.q : A) • ψ := by
  unfold tS
  rw [← cosetKernelConvolution_assoc (SimpleReflectionDoubleCoset.rsS hi) (isBiinvariantFiniteSupport_indicator (SimpleReflectionDoubleCoset.rsS hi)) hψ.linv, HeckeQuadraticRelation.iwahoriHecke_quadratic_relation hi,
    cosetKernelConvolution_linear_left (isBiinvariantFiniteSupport_indicator (SimpleReflectionDoubleCoset.rsS hi)) (isBiinvariantFiniteSupport_indicator representativeSystem_one), indicator_one_convolution hψ.linv]

theorem simpleHecke_simpleHeckeScaledInv {ψ : GL (Fin m) K → A} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) : tS L i (tS' L i ψ) = (L.q : A) • ψ := by
  rw [tS', tS_smul_add_smul hi (nc_tS_of_nc hi hψ) hψ, simpleHecke_quadratic_relation hi hψ]
  funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem simpleHeckeScaledInv_simpleHecke {ψ : GL (Fin m) K → A} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) : tS' L i (tS L i ψ) = (L.q : A) • ψ := by
  rw [tS', simpleHecke_quadratic_relation hi hψ]
  funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem tS'_smul {ψ : GL (Fin m) K → A} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) (c : A) : tS' L i (c • ψ) = c • tS' L i ψ := by
  rw [tS', tS', simpleHecke_smul hi hψ]
  funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem convolution_tS_left {χ φ : GL (Fin m) K → A} (hχ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) χ) (hφ : IsLeftInvariantKernel (iwahoriSubgroup L m) φ) :
    cosetKernelConvolution₂ (iwahoriSubgroup L m) (tS L i χ) φ = tS L i (cosetKernelConvolution₂ (iwahoriSubgroup L m) χ φ) :=
  cosetKernelConvolution_assoc (SimpleReflectionDoubleCoset.rsS hi) hχ hφ

theorem convolution_tS_variant_left {χ φ : GL (Fin m) K → A} (hχ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) χ) (hφ : IsLeftInvariantKernel (iwahoriSubgroup L m) φ) :
    cosetKernelConvolution₂ (iwahoriSubgroup L m) (tS' L i χ) φ = tS' L i (cosetKernelConvolution₂ (iwahoriSubgroup L m) χ φ) := by
  rw [tS', cosetKernelConvolution_linear_left (nc_tS_of_nc hi hχ) hχ, convolution_tS_left hi hχ hφ]; rfl

end

end SimpleHeckeOperator
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace WordHeckeOperator
open IwahoriHeckeStatements KernelConvolutionRepresentatives ConvolutionLinear ConvolutionMass SimpleHeckeOperator

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {A : Type} [CommRing A]

theorem biinvariantFiniteSupport_wordHecke (l : List ℕ) (hl : ∀ i ∈ l, i + 1 < m) {ψ : GL (Fin m) K → A} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) :
    IsBiinvariantFiniteSupport (iwahoriSubgroup L m) (tw L l ψ) := by
  induction l with
  | nil => exact hψ
  | cons i l ih =>
    exact nc_tS_of_nc (hl i List.mem_cons_self) (ih fun k hk => hl k (List.mem_cons_of_mem _ hk))

theorem biinvariantFiniteSupport_wordHeckeScaledInv (l : List ℕ) (hl : ∀ i ∈ l, i + 1 < m) {ψ : GL (Fin m) K → A} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) :
    IsBiinvariantFiniteSupport (iwahoriSubgroup L m) (tw' L l ψ) := by
  induction l generalizing ψ with
  | nil => exact hψ
  | cons i l ih =>
    exact ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) (biinvariantFiniteSupport_simpleHeckeScaledInv (hl i List.mem_cons_self) hψ)

theorem tw_smul (l : List ℕ) (hl : ∀ i ∈ l, i + 1 < m) {ψ : GL (Fin m) K → A} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) (c : A) :
    tw L l (c • ψ) = c • tw L l ψ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hl' : ∀ k ∈ l, k + 1 < m := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    show tS L i (tw L l (c • ψ)) = c • tS L i (tw L l ψ)
    rw [ih hl', simpleHecke_smul (hl i List.mem_cons_self) (biinvariantFiniteSupport_wordHecke l hl' hψ)]

theorem tw'_smul (l : List ℕ) (hl : ∀ i ∈ l, i + 1 < m) {ψ : GL (Fin m) K → A} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) (c : A) :
    tw' L l (c • ψ) = c • tw' L l ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons i l ih =>
    have hl' : ∀ k ∈ l, k + 1 < m := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    have hi := hl i List.mem_cons_self
    show tw' L l (tS' L i (c • ψ)) = c • tw' L l (tS' L i ψ)
    rw [tS'_smul hi hψ, ih hl' (biinvariantFiniteSupport_simpleHeckeScaledInv hi hψ)]

theorem tw_tw' (l : List ℕ) (hl : ∀ i ∈ l, i + 1 < m) {ψ : GL (Fin m) K → A} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) :
    tw L l (tw' L l ψ) = ((L.q : A) ^ l.length) • ψ := by
  induction l generalizing ψ with
  | nil => simp [tw, tw']
  | cons i l ih =>
    have hl' : ∀ k ∈ l, k + 1 < m := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    have hi := hl i List.mem_cons_self
    show tS L i (tw L l (tw' L l (tS' L i ψ))) = _
    rw [ih hl' (biinvariantFiniteSupport_simpleHeckeScaledInv hi hψ), simpleHecke_smul hi (biinvariantFiniteSupport_simpleHeckeScaledInv hi hψ), simpleHecke_simpleHeckeScaledInv hi hψ, smul_smul, List.length_cons, pow_succ]

theorem tw'_tw (l : List ℕ) (hl : ∀ i ∈ l, i + 1 < m) {ψ : GL (Fin m) K → A} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) :
    tw' L l (tw L l ψ) = ((L.q : A) ^ l.length) • ψ := by
  induction l generalizing ψ with
  | nil => simp [tw, tw']
  | cons i l ih =>
    have hl' : ∀ k ∈ l, k + 1 < m := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    have hi := hl i List.mem_cons_self
    show tw' L l (tS' L i (tS L i (tw L l ψ))) = _
    rw [simpleHeckeScaledInv_simpleHecke hi (biinvariantFiniteSupport_wordHecke l hl' hψ), tw'_smul l hl' (biinvariantFiniteSupport_wordHecke l hl' hψ), ih hl' hψ, smul_smul, List.length_cons,
      pow_succ, mul_comm]

theorem convolution_tw_left (l : List ℕ) (hl : ∀ i ∈ l, i + 1 < m) {χ φ : GL (Fin m) K → A} (hχ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) χ)
    (hφ : IsLeftInvariantKernel (iwahoriSubgroup L m) φ) : cosetKernelConvolution₂ (iwahoriSubgroup L m) (tw L l χ) φ = tw L l (cosetKernelConvolution₂ (iwahoriSubgroup L m) χ φ) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hl' : ∀ k ∈ l, k + 1 < m := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    show cosetKernelConvolution₂ (iwahoriSubgroup L m) (tS L i (tw L l χ)) φ = tS L i (tw L l (cosetKernelConvolution₂ (iwahoriSubgroup L m) χ φ))
    rw [convolution_tS_left (hl i List.mem_cons_self) (biinvariantFiniteSupport_wordHecke l hl' hχ) hφ, ih hl']

theorem convolution_tw_variant_left (l : List ℕ) (hl : ∀ i ∈ l, i + 1 < m) {χ φ : GL (Fin m) K → A} (hχ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) χ)
    (hφ : IsLeftInvariantKernel (iwahoriSubgroup L m) φ) : cosetKernelConvolution₂ (iwahoriSubgroup L m) (tw' L l χ) φ = tw' L l (cosetKernelConvolution₂ (iwahoriSubgroup L m) χ φ) := by
  induction l generalizing χ with
  | nil => rfl
  | cons i l ih =>
    have hl' : ∀ k ∈ l, k + 1 < m := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    have hi := hl i List.mem_cons_self
    show cosetKernelConvolution₂ (iwahoriSubgroup L m) (tw' L l (tS' L i χ)) φ = tw' L l (tS' L i (cosetKernelConvolution₂ (iwahoriSubgroup L m) χ φ))
    rw [ih hl' (biinvariantFiniteSupport_simpleHeckeScaledInv hi hχ), convolution_tS_variant_left hi hχ hφ]

end WordHeckeOperator
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace TranspositionWords
open IwahoriHeckeStatements

variable {m : ℕ}

def adjacentTransposition₃ (m i : ℕ) : Equiv.Perm (Fin m) := if h : i + 1 < m then Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩ else 1

theorem adjacentSwap_val (i : ℕ) (h : i + 1 < m) (k : Fin m) :
    ((adjacentTransposition₃ m i k : Fin m) : ℕ) = if (k : ℕ) = i then i + 1 else if (k : ℕ) = i + 1 then i else k := by
  unfold adjacentTransposition₃
  rw [dif_pos h, Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 <;> simp_all [Fin.ext_iff]

def wp (m : ℕ) (l : List ℕ) : Equiv.Perm (Fin m) := (l.map (adjacentTransposition₃ m)).prod

theorem wp_append (l l' : List ℕ) : wp m (l ++ l') = wp m l * wp m l' := by
  unfold wp; rw [List.map_append, List.prod_append]

def cyc (c d : ℕ) : List ℕ := (List.range d).map (c + ·)

theorem cyc_succ (c d : ℕ) : cyc c (d + 1) = cyc c d ++ [c + d] := by
  unfold cyc; rw [List.range_succ, List.map_append]; rfl

theorem cyc_len (c d : ℕ) : (cyc c d).length = d := by unfold cyc; simp

theorem cyc_val (c d : ℕ) (h : c + d < m) (k : Fin m) :
    ((wp m (cyc c d) k : Fin m) : ℕ) =
      (if c ≤ (k : ℕ) ∧ (k : ℕ) < c + d then (k : ℕ) + 1 else if (k : ℕ) = c + d then c else (k : ℕ)) := by
  induction d generalizing k with
  | zero =>
    unfold cyc wp; simp only [List.range_zero, List.map_nil, List.prod_nil, Equiv.Perm.coe_one, id]
    split_ifs <;> omega
  | succ d ih =>
    rw [cyc_succ, wp_append, Equiv.Perm.mul_apply]
    have e1 : wp m [c + d] = adjacentTransposition₃ m (c + d) := by unfold wp; simp
    rw [e1, ih (by omega)]
    rw [adjacentSwap_val _ (by omega)]
    split_ifs <;> simp_all <;> omega

def wd : ℕ → ℕ → List ℕ
  | _, 0 => []
  | n, j + 1 => cyc j (n - 1 - j) ++ wd (n - 1) j

theorem wd_len (n j : ℕ) (h : j ≤ n) : (wd n j).length = j * (n - j) := by
  induction j generalizing n with
  | zero => simp [wd]
  | succ j ih =>
    simp only [wd, List.length_append, cyc_len]
    rw [ih (n - 1) (by omega)]
    have : n - 1 - j = n - (j + 1) := by omega
    rw [this, Nat.succ_mul]; ring

theorem wd_lt (n j : ℕ) (h : n ≤ m) : ∀ i ∈ wd n j, i + 1 < m := by
  induction j generalizing n with
  | zero => simp [wd]
  | succ j ih =>
    intro i hi
    simp only [wd, List.mem_append] at hi
    rcases hi with hi | hi
    · unfold cyc at hi
      simp only [List.mem_map, List.mem_range] at hi
      obtain ⟨a, ha, rfl⟩ := hi
      omega
    · exact ih (n - 1) (by omega) i hi

theorem wd_val (n j : ℕ) (hj : j ≤ n) (hn : n ≤ m) (k : Fin m) :
    ((wp m (wd n j) k : Fin m) : ℕ) =
      (if (k : ℕ) < n - j then (k : ℕ) + j else if (k : ℕ) < n then (k : ℕ) + j - n else (k : ℕ)) := by
  induction j generalizing n k with
  | zero => simp only [wd, wp, List.map_nil, List.prod_nil, Equiv.Perm.coe_one, id]; split_ifs <;> omega
  | succ j ih =>
    simp only [wd]
    rw [wp_append, Equiv.Perm.mul_apply]
    rcases Nat.eq_zero_or_pos (n - 1 - j) with h0 | h0
    ·
      have e : cyc j (n - 1 - j) = [] := by rw [h0]; rfl
      have e2 : wp m [] = 1 := rfl
      rw [e, e2, Equiv.Perm.one_apply, ih (n - 1) (by omega) (by omega)]
      split_ifs <;> omega
    · rw [cyc_val j (n - 1 - j) (by omega), ih (n - 1) (by omega) (by omega)]
      split_ifs <;> omega

end TranspositionWords
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace ShiftPermutationMatrices
open IwahoriHeckeStatements TranspositionWords

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ}

theorem permMatrixGL_mul (σ τ : Equiv.Perm (Fin m)) : permutationElementGL (K := K) m (σ * τ) = permutationElementGL m σ * permutationElementGL m τ := by
  ext : 1
  show (σ * τ)⁻¹.permMatrix K = σ⁻¹.permMatrix K * τ⁻¹.permMatrix K
  rw [mul_inv_rev, Matrix.permMatrix_mul]

theorem permMatrixGL_one : permutationElementGL (K := K) m 1 = 1 := by
  ext : 1
  show (1 : Equiv.Perm (Fin m))⁻¹.permMatrix K = 1
  simp

theorem simpleReflectionGL_eq_swap (i : ℕ) : simpleReflectionGL (K := K) m i = permutationElementGL m (adjacentTransposition₃ m i) := by
  unfold simpleReflectionGL adjacentTransposition₃
  split_ifs
  · rfl
  · rw [permMatrixGL_one]

theorem prod_map_simpleReflectionGL (l : List ℕ) : (l.map (simpleReflectionGL (K := K) m)).prod = permutationElementGL m (wp m l) := by
  induction l with
  | nil => simp [wp, permMatrixGL_one]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, simpleReflectionGL_eq_swap]
    unfold wp; rw [List.map_cons, List.prod_cons, permMatrixGL_mul]

def shiftPermutation (m j : ℕ) : Equiv.Perm (Fin m) := wp m (wd m j)

theorem cyclicShift_val (j : ℕ) (hj : j ≤ m) (k : Fin m) :
    ((shiftPermutation m j k : Fin m) : ℕ) = if (k : ℕ) < m - j then (k : ℕ) + j else (k : ℕ) + j - m := by
  unfold shiftPermutation
  rw [wd_val m j hj le_rfl]
  have := k.2
  split_ifs <;> omega

def auxGeneralLinearElement (j : ℕ) : GL (Fin m) K := (permutationElementGL m (shiftPermutation m j))⁻¹ * uniformizerCocharacter L m j

theorem lam_eq (j : ℕ) : uniformizerCocharacter L m j = ((wd m j).map (simpleReflectionGL (K := K) m)).prod * auxGeneralLinearElement L j := by
  rw [prod_map_simpleReflectionGL]
  show uniformizerCocharacter L m j = permutationElementGL m (shiftPermutation m j) * ((permutationElementGL m (shiftPermutation m j))⁻¹ * uniformizerCocharacter L m j)
  group

def dd (j : ℕ) (x : Fin m) : K := if (x : ℕ) < j then (L.ϖ : K) else 1

def dU (j : ℕ) : Fin m → Kˣ := fun i => if (i : ℕ) < j then L.ϖ else 1

theorem diagonalUnit_val₂ (j : ℕ) (x : Fin m) : ((dU L j x : Kˣ) : K) = dd L j x := by
  unfold dU dd; split_ifs <;> rfl

theorem coe_dU_inv (j : ℕ) (x : Fin m) : (((dU L j x)⁻¹ : Kˣ) : K) = (dd L j x)⁻¹ := by
  rw [Units.val_inv_eq_inv_val, diagonalUnit_val₂]

theorem lambda_eq_diagonal_diagonalUnit (j : ℕ) : uniformizerCocharacter L m j = diagonalUnitGL m (dU L j) := rfl

theorem inv_conj_monomial_entry (j : ℕ) (a : GL (Fin m) K) (x y : Fin m) :
    ((auxGeneralLinearElement L j)⁻¹ * a * auxGeneralLinearElement L j : GL (Fin m) K) x y =
      (dd L j x)⁻¹ * (a : Matrix (Fin m) (Fin m) K) ((shiftPermutation m j)⁻¹ x) ((shiftPermutation m j)⁻¹ y) * dd L j y := by
  have e : (auxGeneralLinearElement L j)⁻¹ * a * auxGeneralLinearElement L j =
      diagonalUnitGL m (dU L j)⁻¹ * (permutationElementGL m (shiftPermutation m j) * a * permutationElementGL m (shiftPermutation m j)⁻¹) * diagonalUnitGL m (dU L j) := by
    have h1 : (permutationElementGL (K := K) m (shiftPermutation m j))⁻¹ = permutationElementGL m (shiftPermutation m j)⁻¹ := DiagonalConjugationEntries.permMatrixGL_inv _
    have h2 : (diagonalUnitGL (K := K) m (dU L j))⁻¹ = diagonalUnitGL m (dU L j)⁻¹ := DiagonalConjugationEntries.diagonalUnitGL_inv _
    rw [auxGeneralLinearElement, lambda_eq_diagonal_diagonalUnit, ← h1, ← h2]; group
  rw [e, Units.val_mul, Units.val_mul, DiagonalConjugationEntries.diag_conj_val, Units.val_mul, DiagonalConjugationEntries.mul_permMatrix_apply,
    Units.val_mul, DiagonalConjugationEntries.permMatrixGL_mul_apply, coe_dU_inv, diagonalUnit_val₂]

theorem conj_monomial_entry (j : ℕ) (a : GL (Fin m) K) (x y : Fin m) :
    (auxGeneralLinearElement L j * a * (auxGeneralLinearElement L j)⁻¹ : GL (Fin m) K) x y =
      dd L j (shiftPermutation m j x) * (a : Matrix (Fin m) (Fin m) K) (shiftPermutation m j x) (shiftPermutation m j y) * (dd L j (shiftPermutation m j y))⁻¹ := by
  have e : auxGeneralLinearElement L j * a * (auxGeneralLinearElement L j)⁻¹ =
      permutationElementGL m (shiftPermutation m j)⁻¹ * (diagonalUnitGL m (dU L j)⁻¹⁻¹ * a * diagonalUnitGL m (dU L j)⁻¹) * permutationElementGL m (shiftPermutation m j) := by
    have h1 : (permutationElementGL (K := K) m (shiftPermutation m j))⁻¹ = permutationElementGL m (shiftPermutation m j)⁻¹ := DiagonalConjugationEntries.permMatrixGL_inv _
    have h2 : (diagonalUnitGL (K := K) m (dU L j))⁻¹ = diagonalUnitGL m (dU L j)⁻¹ := DiagonalConjugationEntries.diagonalUnitGL_inv _
    rw [inv_inv, auxGeneralLinearElement, lambda_eq_diagonal_diagonalUnit, ← h1, ← h2]; group
  rw [e, Units.val_mul, Units.val_mul, DiagonalConjugationEntries.mul_permMatrix_apply, DiagonalConjugationEntries.permMatrixGL_mul_apply, Units.val_mul,
    Units.val_mul, DiagonalConjugationEntries.diag_conj_val]
  simp only [Pi.inv_apply, inv_inv, diagonalUnit_val₂, coe_dU_inv]

end ShiftPermutationMatrices
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriConjugation
open IwahoriHeckeStatements TranspositionWords ShiftPermutationMatrices

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ}

theorem uniformizer_inv_val : ((L.ϖ⁻¹ : Kˣ) : K) = (L.ϖ : K)⁻¹ := Units.val_inv_eq_inv_val _

theorem w_ne : (L.ϖ : K) ≠ 0 := Units.ne_zero _

theorem k1 (e : K) : (L.ϖ : K)⁻¹ * e * (L.ϖ : K) = e := by
  field_simp [w_ne L]

theorem k2 (e : K) : (L.ϖ : K) * e * (L.ϖ : K)⁻¹ = e := by
  field_simp [w_ne L]

theorem k3 {e : K} (h : e * ((L.ϖ⁻¹ : Kˣ) : K) ∈ L.O) : (L.ϖ : K)⁻¹ * e * 1 ∈ L.O := by
  rw [uniformizer_inv_val] at h; rwa [mul_one, mul_comm]

theorem k4 {e : K} (h : e * ((L.ϖ⁻¹ : Kˣ) : K) ∈ L.O) : (1 : K)⁻¹ * e * 1 * ((L.ϖ⁻¹ : Kˣ) : K) ∈ L.O := by
  rwa [inv_one, one_mul, mul_one]

theorem k5 {e : K} (h : e ∈ L.O) : (1 : K)⁻¹ * e * (L.ϖ : K) * ((L.ϖ⁻¹ : Kˣ) : K) ∈ L.O := by
  rwa [inv_one, one_mul, uniformizer_inv_val, mul_assoc, mul_inv_cancel₀ (w_ne L), mul_one]

theorem k6 {e : K} (h : e ∈ L.O) : (L.ϖ : K) * e * 1⁻¹ * ((L.ϖ⁻¹ : Kˣ) : K) ∈ L.O := by
  rwa [inv_one, mul_one, uniformizer_inv_val, mul_comm, ← mul_assoc, inv_mul_cancel₀ (w_ne L), one_mul]

theorem k7 {e : K} (h : e * ((L.ϖ⁻¹ : Kˣ) : K) ∈ L.O) : 1 * e * (L.ϖ : K)⁻¹ ∈ L.O := by
  rw [uniformizer_inv_val] at h; rwa [one_mul]

theorem iwahori_conditions_inv_conj_monomial (j : ℕ) (hj : j ≤ m) (a : GL (Fin m) K) (hi : hasIntegralEntries₂ L m (a : Matrix (Fin m) (Fin m) K))
    (hl : hasLowerEntriesInMaximalIdeal L m (a : Matrix (Fin m) (Fin m) K)) :
    hasIntegralEntries₂ L m (((auxGeneralLinearElement L j)⁻¹ * a * auxGeneralLinearElement L j : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) ∧
    hasLowerEntriesInMaximalIdeal L m (((auxGeneralLinearElement L j)⁻¹ * a * auxGeneralLinearElement L j : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
  have hv : ∀ x : Fin m, (x : ℕ) = if (((shiftPermutation m j)⁻¹ x : Fin m) : ℕ) < m - j then ((shiftPermutation m j)⁻¹ x : ℕ) + j
      else ((shiftPermutation m j)⁻¹ x : ℕ) + j - m := fun x => by
    rw [← cyclicShift_val j hj]; simp
  constructor
  · intro x y
    rw [inv_conj_monomial_entry]
    have hx := hv x; have hy := hv y
    have := ((shiftPermutation m j)⁻¹ x).2; have := ((shiftPermutation m j)⁻¹ y).2
    unfold dd
    split_ifs at hx hy ⊢ with h1 h2 h3 h4 h5 h6 h7 h8 <;> first
      | rw [k1]; exact hi _ _
      | exact k3 L (hl _ _ (Fin.lt_def.mpr (by omega)))
      | (rw [inv_one, one_mul]; exact Subring.mul_mem _ (hi _ _) L.ϖ_mem)
      | (rw [inv_one, one_mul, mul_one]; exact hi _ _)
      | omega
  · intro x y hxy
    rw [inv_conj_monomial_entry]
    have hxy' := Fin.lt_def.mp hxy
    have hx := hv x; have hy := hv y
    have := ((shiftPermutation m j)⁻¹ x).2; have := ((shiftPermutation m j)⁻¹ y).2
    unfold dd
    split_ifs at hx hy ⊢ with h1 h2 h3 h4 h5 h6 h7 h8 <;> first
      | (rw [k1]; exact hl _ _ (Fin.lt_def.mpr (by omega)))
      | exact k4 L (hl _ _ (Fin.lt_def.mpr (by omega)))
      | exact k5 L (hi _ _)
      | omega

theorem iwahori_conditions_conj_monomial (j : ℕ) (hj : j ≤ m) (a : GL (Fin m) K) (hi : hasIntegralEntries₂ L m (a : Matrix (Fin m) (Fin m) K))
    (hl : hasLowerEntriesInMaximalIdeal L m (a : Matrix (Fin m) (Fin m) K)) :
    hasIntegralEntries₂ L m ((auxGeneralLinearElement L j * a * (auxGeneralLinearElement L j)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) ∧
    hasLowerEntriesInMaximalIdeal L m ((auxGeneralLinearElement L j * a * (auxGeneralLinearElement L j)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
  constructor
  · intro x y
    rw [conj_monomial_entry]
    have hx := cyclicShift_val j hj x; have hy := cyclicShift_val j hj y
    have := x.2; have := y.2
    unfold dd
    split_ifs at hx hy ⊢ with h1 h2 h3 h4 h5 h6 h7 h8 <;> first
      | rw [k2]; exact hi _ _
      | exact k7 L (hl _ _ (Fin.lt_def.mpr (by omega)))
      | (rw [inv_one, mul_one]; exact Subring.mul_mem _ L.ϖ_mem (hi _ _))
      | (rw [inv_one, one_mul, mul_one]; exact hi _ _)
      | omega
  · intro x y hxy
    rw [conj_monomial_entry]
    have hxy' := Fin.lt_def.mp hxy
    have hx := cyclicShift_val j hj x; have hy := cyclicShift_val j hj y
    have := x.2; have := y.2
    unfold dd
    split_ifs at hx hy ⊢ with h1 h2 h3 h4 h5 h6 h7 h8 <;> first
      | (rw [k2]; exact hl _ _ (Fin.lt_def.mpr (by omega)))
      | exact k4 L (hl _ _ (Fin.lt_def.mpr (by omega)))
      | exact k6 L (hi _ _)
      | (rw [inv_one, one_mul, mul_one]; exact hl _ _ (Fin.lt_def.mpr (by omega)))
      | omega

end IwahoriConjugation
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace HeckeNonneg
open IwahoriHeckeStatements KernelConvolutionRepresentatives ConvolutionLinear ConvolutionMass TranspositionWords ShiftPermutationMatrices IwahoriConjugation SimpleHeckeOperator WordHeckeOperator

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} {A : Type} [CommRing A]

theorem qn (j : ℕ) (hj : j ≤ m) (a : GL (Fin m) K) (ha : a ∈ iwahoriSubgroup L m) : (auxGeneralLinearElement L j)⁻¹ * a * auxGeneralLinearElement L j ∈ iwahoriSubgroup L m := by
  refine ElementaryUnipotentIwahori.mem_iwahoriSubgroup_of_inv_integral _ (iwahori_conditions_inv_conj_monomial L j hj a (ElementaryUnipotentIwahori.mem_int ha) (ElementaryUnipotentIwahori.mem_low ha)).1 ?_
    (iwahori_conditions_inv_conj_monomial L j hj a (ElementaryUnipotentIwahori.mem_int ha) (ElementaryUnipotentIwahori.mem_low ha)).2
  have e : ((auxGeneralLinearElement L j)⁻¹ * a * auxGeneralLinearElement L j)⁻¹ = (auxGeneralLinearElement L j)⁻¹ * a⁻¹ * auxGeneralLinearElement L j := by group
  rw [e]; exact (iwahori_conditions_inv_conj_monomial L j hj a⁻¹ (ElementaryUnipotentIwahori.mem_int' ha) (ElementaryUnipotentIwahori.mem_low' ha)).1

theorem qn' (j : ℕ) (hj : j ≤ m) (a : GL (Fin m) K) (ha : a ∈ iwahoriSubgroup L m) : auxGeneralLinearElement L j * a * (auxGeneralLinearElement L j)⁻¹ ∈ iwahoriSubgroup L m := by
  refine ElementaryUnipotentIwahori.mem_iwahoriSubgroup_of_inv_integral _ (iwahori_conditions_conj_monomial L j hj a (ElementaryUnipotentIwahori.mem_int ha) (ElementaryUnipotentIwahori.mem_low ha)).1 ?_
    (iwahori_conditions_conj_monomial L j hj a (ElementaryUnipotentIwahori.mem_int ha) (ElementaryUnipotentIwahori.mem_low ha)).2
  have e : (auxGeneralLinearElement L j * a * (auxGeneralLinearElement L j)⁻¹)⁻¹ = auxGeneralLinearElement L j * a⁻¹ * (auxGeneralLinearElement L j)⁻¹ := by group
  rw [e]; exact (iwahori_conditions_conj_monomial L j hj a⁻¹ (ElementaryUnipotentIwahori.mem_int' ha) (ElementaryUnipotentIwahori.mem_low' ha)).1

theorem rsQ (j : ℕ) (hj : j ≤ m) : IsDoubleCosetRepresentatives₂ (iwahoriSubgroup L m) (auxGeneralLinearElement L j) (fun _ : Unit => auxGeneralLinearElement L j) := representativeSystem_of_normalizes (qn L j hj)

theorem repSystem_inv_singleton (j : ℕ) (hj : j ≤ m) : IsDoubleCosetRepresentatives₂ (iwahoriSubgroup L m) (auxGeneralLinearElement L j)⁻¹ (fun _ : Unit => (auxGeneralLinearElement L j)⁻¹) :=
  representativeSystem_of_normalizes fun a ha => by rw [inv_inv]; exact qn' L j hj a ha

def tP (g : GL (Fin m) K) (ψ : GL (Fin m) K → A) : GL (Fin m) K → A := cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (iwahoriSubgroup L m) g) ψ

theorem heckeOperator_apply_of_single_coset {g : GL (Fin m) K} (hR : IsDoubleCosetRepresentatives₂ (iwahoriSubgroup L m) g (fun _ : Unit => g)) {ψ : GL (Fin m) K → A}
    (hψ : IsLeftInvariantKernel (iwahoriSubgroup L m) ψ) (x : GL (Fin m) K) : tP L g ψ x = ψ (g⁻¹ * x) := by
  unfold tP; rw [convolution_indK_eq_sum_representatives hR ψ hψ x]; simp

theorem tP_tP_inv_cancel {g : GL (Fin m) K} (hR : IsDoubleCosetRepresentatives₂ (iwahoriSubgroup L m) g (fun _ : Unit => g))
    (hR' : IsDoubleCosetRepresentatives₂ (iwahoriSubgroup L m) g⁻¹ (fun _ : Unit => g⁻¹)) {ψ : GL (Fin m) K → A} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) :
    tP L g (tP L g⁻¹ ψ) = ψ := by
  funext x
  rw [heckeOperator_apply_of_single_coset L hR (ψ := tP L g⁻¹ ψ) (isBiinvariantFiniteSupport_indicator_convolution hR' hψ).linv, heckeOperator_apply_of_single_coset L hR' hψ.linv, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]

theorem tP_map_smul {g : GL (Fin m) K} (hR : IsDoubleCosetRepresentatives₂ (iwahoriSubgroup L m) g (fun _ : Unit => g)) {ψ : GL (Fin m) K → A}
    (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) (c : A) : tP L g (c • ψ) = c • tP L g ψ := by
  funext x
  rw [heckeOperator_apply_of_single_coset L hR (biinvariantFiniteSupport_smul L hψ c).linv, Pi.smul_apply, Pi.smul_apply, heckeOperator_apply_of_single_coset L hR hψ.linv]

def eK (j : ℕ) (ψ : GL (Fin m) K → A) : GL (Fin m) K → A := tw L (wd m j) (tP L (auxGeneralLinearElement L j) ψ)

def dK (j : ℕ) (ψ : GL (Fin m) K → A) : GL (Fin m) K → A := tP L (auxGeneralLinearElement L j)⁻¹ (tw' L (wd m j) ψ)

theorem hW (j : ℕ) : ∀ i ∈ wd m j, i + 1 < m := wd_lt m j le_rfl

theorem nc_eK_of_nc (j : ℕ) (hj : j ≤ m) {ψ : GL (Fin m) K → A} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) (eK L j ψ) :=
  biinvariantFiniteSupport_wordHecke _ (hW j) (isBiinvariantFiniteSupport_indicator_convolution (rsQ L j hj) hψ)

theorem nc_dK_of_nc (j : ℕ) (hj : j ≤ m) {ψ : GL (Fin m) K → A} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) (dK L j ψ) :=
  isBiinvariantFiniteSupport_indicator_convolution (repSystem_inv_singleton L j hj) (biinvariantFiniteSupport_wordHeckeScaledInv _ (hW j) hψ)

theorem nonneg_tw (l : List ℕ) (hl : ∀ i ∈ l, i + 1 < m) {ψ : GL (Fin m) K → ℤ} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ)
    (h0 : ∀ x, 0 ≤ ψ x) (x : GL (Fin m) K) : 0 ≤ tw L l ψ x := by
  induction l generalizing x with
  | nil => exact h0 x
  | cons i l ih =>
    have hl' : ∀ k ∈ l, k + 1 < m := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    show 0 ≤ tS L i (tw L l ψ) x
    unfold tS
    rw [step_eq (SimpleReflectionDoubleCoset.rsS (hl i List.mem_cons_self)) (biinvariantFiniteSupport_wordHecke l hl' hψ)]
    exact Finset.sum_nonneg fun c _ => ih hl' _

theorem tw_ge (l : List ℕ) (hl : ∀ i ∈ l, i + 1 < m) {ψ : GL (Fin m) K → ℤ} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ)
    (h0 : ∀ x, 0 ≤ ψ x) (x : GL (Fin m) K) : ψ x ≤ tw L l ψ ((l.map (simpleReflectionGL m)).prod * x) := by
  induction l with
  | nil => simp [tw]
  | cons i l ih =>
    have hl' : ∀ k ∈ l, k + 1 < m := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    have hi := hl i List.mem_cons_self
    show ψ x ≤ tS L i (tw L l ψ) (((i :: l).map (simpleReflectionGL m)).prod * x)
    unfold tS
    rw [step_eq (SimpleReflectionDoubleCoset.rsS hi) (biinvariantFiniteSupport_wordHecke l hl' hψ), List.map_cons, List.prod_cons]
    obtain ⟨c, hc⟩ := (SimpleReflectionDoubleCoset.rsS (L := L) hi).cov 1 (iwahoriSubgroup L m).one_mem
    rw [one_mul] at hc
    refine le_trans (ih hl') (le_trans (le_of_eq ?_) (Finset.single_le_sum (fun c' _ =>
      nonneg_tw L l hl' hψ h0 _) (Finset.mem_univ c)))
    rw [show ∀ y : GL (Fin m) K, y⁻¹ * (simpleReflectionGL m i * (l.map (simpleReflectionGL m)).prod * x) =
      (y⁻¹ * simpleReflectionGL m i) * ((l.map (simpleReflectionGL m)).prod * x) from fun y => by group, (biinvariantFiniteSupport_wordHecke l hl' hψ).linv _ hc]

end HeckeNonneg
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace CosetCount
open IwahoriHeckeStatements KernelConvolutionRepresentatives ConvolutionLinear ConvolutionMass TranspositionWords ShiftPermutationMatrices SimpleHeckeOperator WordHeckeOperator HeckeNonneg

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ}

theorem card_cut (j : ℕ) (hj : j ≤ m) : Fintype.card (DominantCosetRepresentatives.Cut m j) = j * (m - j) := by
  have e : j * (m - j) = Fintype.card (Fin j × Fin (m - j)) := by simp
  rw [e]
  refine Fintype.card_congr
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2 - j, by have := p.1.2.2; have := p.2.2; omega⟩)
      invFun := fun q => ⟨(⟨q.1, by omega⟩, ⟨q.2 + j, by omega⟩), by simp⟩
      left_inv := fun p => by
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp; have := p.2.2; omega
      right_inv := fun q => by apply Prod.ext <;> apply Fin.ext <;> simp }

theorem card_rep : Fintype.card (↥L.rep) = L.q := by rw [Fintype.card_coe, L.rep_card]

theorem totalMass_indicator_lambda (j : ℕ) (hj : j ≤ m) :
    totalMass₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := ℤ) (iwahoriSubgroup L m) (uniformizerCocharacter L m j)) = (L.q : ℤ) ^ (j * (m - j)) := by
  classical
  have e : cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := ℤ) (iwahoriSubgroup L m) (uniformizerCocharacter L m j)) (doubleCosetIndicator₃ (iwahoriSubgroup L m) 1) =
      doubleCosetIndicator₃ (iwahoriSubgroup L m) (uniformizerCocharacter L m j) := funext (HeckeQuadraticRelation.ind_runit (DominantDoubleCosetCover.rsL j))
  rw [← e, mass_indicator_convolution (DominantDoubleCosetCover.rsL j) (isBiinvariantFiniteSupport_indicator representativeSystem_one), mass_indicator_one, mul_one, Fintype.card_fun, card_rep,
    card_cut j hj]
  push_cast; rfl

theorem totalMass_wordHecke (l : List ℕ) (hl : ∀ i ∈ l, i + 1 < m) {ψ : GL (Fin m) K → ℤ} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) :
    totalMass₂ (iwahoriSubgroup L m) (tw L l ψ) = (L.q : ℤ) ^ l.length * totalMass₂ (iwahoriSubgroup L m) ψ := by
  induction l with
  | nil => simp [tw]
  | cons i l ih =>
    have hl' : ∀ k ∈ l, k + 1 < m := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    show totalMass₂ (iwahoriSubgroup L m) (tS L i (tw L l ψ)) = _
    unfold tS
    rw [mass_indicator_convolution (SimpleReflectionDoubleCoset.rsS (hl i List.mem_cons_self)) (biinvariantFiniteSupport_wordHecke l hl' hψ), card_rep, ih hl', List.length_cons,
      pow_succ]
    ring

theorem biinvariantFiniteSupport_indicator_one : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := ℤ) (iwahoriSubgroup L m) 1) := isBiinvariantFiniteSupport_indicator representativeSystem_one

theorem mss_eK_indK (j : ℕ) (hj : j ≤ m) :
    totalMass₂ (iwahoriSubgroup L m) (eK L j (doubleCosetIndicator₃ (A := ℤ) (iwahoriSubgroup L m) 1)) = (L.q : ℤ) ^ (j * (m - j)) := by
  unfold eK tP
  rw [totalMass_wordHecke L _ (hW j) (isBiinvariantFiniteSupport_indicator_convolution (rsQ L j hj) (biinvariantFiniteSupport_indicator_one L)), mass_indicator_convolution (rsQ L j hj) (biinvariantFiniteSupport_indicator_one L), mass_indicator_one,
    wd_len m j hj]
  simp

theorem one_nonneg (x : GL (Fin m) K) : 0 ≤ doubleCosetIndicator₃ (A := ℤ) (iwahoriSubgroup L m) 1 x := by
  rw [HeckeQuadraticRelation.ind_one]; split_ifs <;> norm_num

theorem tP_qQ_indK_nonneg (j : ℕ) (hj : j ≤ m) (x : GL (Fin m) K) : 0 ≤ tP L (auxGeneralLinearElement L j) (doubleCosetIndicator₃ (A := ℤ) (iwahoriSubgroup L m) 1) x := by
  rw [heckeOperator_apply_of_single_coset L (rsQ L j hj) (biinvariantFiniteSupport_indicator_one L).linv]; exact one_nonneg L _

theorem one_le_eK_indK (j : ℕ) (hj : j ≤ m) : 1 ≤ eK L j (doubleCosetIndicator₃ (A := ℤ) (iwahoriSubgroup L m) 1) (uniformizerCocharacter L m j) := by
  have h := tw_ge L (wd m j) (hW j) (ψ := tP L (auxGeneralLinearElement L j) (doubleCosetIndicator₃ (A := ℤ) (iwahoriSubgroup L m) 1))
    (isBiinvariantFiniteSupport_indicator_convolution (rsQ L j hj) (biinvariantFiniteSupport_indicator_one L)) (tP_qQ_indK_nonneg L j hj) (auxGeneralLinearElement L j)
  rw [← lam_eq, heckeOperator_apply_of_single_coset L (rsQ L j hj) (biinvariantFiniteSupport_indicator_one L).linv, inv_mul_cancel, HeckeQuadraticRelation.ind_one,
    if_pos (iwahoriSubgroup L m).one_mem] at h
  exact h

theorem elementaryKernel_ge (j : ℕ) (hj : j ≤ m) (x : GL (Fin m) K) :
    doubleCosetIndicator₃ (A := ℤ) (iwahoriSubgroup L m) (uniformizerCocharacter L m j) x ≤ eK L j (doubleCosetIndicator₃ (A := ℤ) (iwahoriSubgroup L m) 1) x := by
  classical
  have hN := nc_eK_of_nc L j hj (biinvariantFiniteSupport_indicator_one L)
  by_cases hm : ∃ a ∈ iwahoriSubgroup L m, ∃ b ∈ iwahoriSubgroup L m, x = a * uniformizerCocharacter L m j * b
  · rw [KernelConvolutionRepresentatives.ind_mem hm]
    obtain ⟨a, ha, b, hb, rfl⟩ := hm
    rw [hN.rinv _ b hb, hN.linv a ha]; exact one_le_eK_indK L j hj
  · have e : doubleCosetIndicator₃ (A := ℤ) (iwahoriSubgroup L m) (uniformizerCocharacter L m j) x = 0 := by unfold doubleCosetIndicator₃; rw [if_neg hm]
    rw [e]
    exact nonneg_tw L _ (hW j) (isBiinvariantFiniteSupport_indicator_convolution (rsQ L j hj) (biinvariantFiniteSupport_indicator_one L)) (tP_qQ_indK_nonneg L j hj) x

theorem zero_of {α : Type} (f : α → ℤ) (hf : (Function.support f).Finite) (h0 : ∀ a, 0 ≤ f a)
    (hs : ∑ᶠ a, f a = 0) (a : α) : f a = 0 := by
  classical
  rw [finsum_eq_sum f hf] at hs
  by_cases ha : a ∈ hf.toFinset
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => h0 b)).1 hs a ha
  · simpa using ha

theorem kernelOperator_indicator_eq (j : ℕ) (hj : j ≤ m) :
    eK L j (doubleCosetIndicator₃ (A := ℤ) (iwahoriSubgroup L m) 1) = doubleCosetIndicator₃ (iwahoriSubgroup L m) (uniformizerCocharacter L m j) := by
  have hN := nc_eK_of_nc L j hj (biinvariantFiniteSupport_indicator_one L)
  have hI : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := ℤ) (iwahoriSubgroup L m) (uniformizerCocharacter L m j)) := isBiinvariantFiniteSupport_indicator (DominantDoubleCosetCover.rsL j)
  have f₁ := supp_fin hN.fin 1 (fun _ => (1 : ℤ))
  have f₂ := supp_fin hI.fin 1 (fun _ => (1 : ℤ))
  simp only [one_mul, mul_one] at f₁ f₂
  have hs : ∑ᶠ y : GL (Fin m) K ⧸ iwahoriSubgroup L m, (eK L j (doubleCosetIndicator₃ (A := ℤ) (iwahoriSubgroup L m) 1) y.out -
      doubleCosetIndicator₃ (A := ℤ) (iwahoriSubgroup L m) (uniformizerCocharacter L m j) y.out) = 0 := by
    rw [finsum_sub_distrib f₁ f₂]
    have e1 := mss_eK_indK L j hj
    have e2 := totalMass_indicator_lambda L j hj
    unfold totalMass₂ at e1 e2
    rw [e1, e2, sub_self]
  have hz := zero_of _ ((f₁.union f₂).subset (Function.support_sub _ _)) (fun y => sub_nonneg.2 (elementaryKernel_ge L j hj _)) hs
  funext x
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (iwahoriSubgroup L m) x
  have := hz (x : GL (Fin m) K ⧸ iwahoriSubgroup L m)
  rw [hh, hN.rinv _ _ h.2, hI.rinv _ _ h.2, sub_eq_zero] at this
  exact this

end CosetCount
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace HeckeCast
open IwahoriHeckeStatements KernelConvolutionRepresentatives ConvolutionLinear ConvolutionMass TranspositionWords ShiftPermutationMatrices SimpleHeckeOperator WordHeckeOperator HeckeNonneg

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} {A : Type} [CommRing A]

def intCastKernel (ψ : GL (Fin m) K → ℤ) : GL (Fin m) K → A := fun g => (ψ g : A)

theorem cast_ind (g : GL (Fin m) K) : doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) g = intCastKernel (doubleCosetIndicator₃ (A := ℤ) (iwahoriSubgroup L m) g) := by
  funext x; unfold intCastKernel doubleCosetIndicator₃; split_ifs <;> simp

theorem leftInvariant_intCastKernel {ψ : GL (Fin m) K → ℤ} (hψ : IsLeftInvariantKernel (iwahoriSubgroup L m) ψ) : IsLeftInvariantKernel (iwahoriSubgroup L m) (intCastKernel (A := A) ψ) :=
  fun k hk x => by unfold intCastKernel; rw [hψ k hk x]

theorem cast_step {g : GL (Fin m) K} {ι : Type} [Fintype ι] {r : ι → GL (Fin m) K} (hR : IsDoubleCosetRepresentatives₂ (iwahoriSubgroup L m) g r)
    {ψ : GL (Fin m) K → ℤ} (hψ : IsLeftInvariantKernel (iwahoriSubgroup L m) ψ) :
    cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) g) (intCastKernel ψ) = intCastKernel (cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (iwahoriSubgroup L m) g) ψ) := by
  funext x
  rw [convolution_indK_eq_sum_representatives hR _ (leftInvariant_intCastKernel L hψ) x]
  unfold intCastKernel
  rw [convolution_indK_eq_sum_representatives hR _ hψ x]
  push_cast; rfl

theorem simpleHecke_intCastKernel {i : ℕ} (hi : i + 1 < m) {ψ : GL (Fin m) K → ℤ} (hψ : IsLeftInvariantKernel (iwahoriSubgroup L m) ψ) :
    tS L i (intCastKernel (A := A) ψ) = intCastKernel (tS L i ψ) := cast_step L (SimpleReflectionDoubleCoset.rsS hi) hψ

theorem cast_tS' {i : ℕ} (hi : i + 1 < m) {ψ : GL (Fin m) K → ℤ} (hψ : IsLeftInvariantKernel (iwahoriSubgroup L m) ψ) :
    tS' L i (intCastKernel (A := A) ψ) = intCastKernel (tS' L i ψ) := by
  unfold tS'
  rw [simpleHecke_intCastKernel L hi hψ]
  funext x; unfold intCastKernel; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

theorem cast_tw (l : List ℕ) (hl : ∀ i ∈ l, i + 1 < m) {ψ : GL (Fin m) K → ℤ} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) :
    tw L l (intCastKernel (A := A) ψ) = intCastKernel (tw L l ψ) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hl' : ∀ k ∈ l, k + 1 < m := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    show tS L i (tw L l (intCastKernel ψ)) = intCastKernel (tS L i (tw L l ψ))
    rw [ih hl', simpleHecke_intCastKernel L (hl i List.mem_cons_self) (biinvariantFiniteSupport_wordHecke l hl' hψ).linv]

theorem cast_tw' (l : List ℕ) (hl : ∀ i ∈ l, i + 1 < m) {ψ : GL (Fin m) K → ℤ} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) :
    tw' L l (intCastKernel (A := A) ψ) = intCastKernel (tw' L l ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons i l ih =>
    have hl' : ∀ k ∈ l, k + 1 < m := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    have hi := hl i List.mem_cons_self
    show tw' L l (tS' L i (intCastKernel ψ)) = intCastKernel (tw' L l (tS' L i ψ))
    rw [cast_tS' L hi hψ.linv, ih hl' (biinvariantFiniteSupport_simpleHeckeScaledInv hi hψ)]

theorem cast_kernelOperator_indicator (j : ℕ) (hj : j ≤ m) :
    eK L j (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) 1) = intCastKernel (eK L j (doubleCosetIndicator₃ (A := ℤ) (iwahoriSubgroup L m) 1)) := by
  unfold eK tP
  rw [cast_ind L 1, cast_step L (rsQ L j hj) (isBiinvariantFiniteSupport_indicator (A := ℤ) representativeSystem_one).linv,
    cast_tw L _ (hW j) (isBiinvariantFiniteSupport_indicator_convolution (rsQ L j hj) (isBiinvariantFiniteSupport_indicator representativeSystem_one))]

theorem cast_secondKernelOperator_indicator (j : ℕ) (hj : j ≤ m) :
    dK L j (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) 1) = intCastKernel (dK L j (doubleCosetIndicator₃ (A := ℤ) (iwahoriSubgroup L m) 1)) := by
  unfold dK tP
  rw [cast_ind L 1, cast_tw' L _ (hW j) (isBiinvariantFiniteSupport_indicator representativeSystem_one),
    cast_step L (repSystem_inv_singleton L j hj) (biinvariantFiniteSupport_wordHeckeScaledInv _ (hW j) (isBiinvariantFiniteSupport_indicator (A := ℤ) representativeSystem_one)).linv]

end HeckeCast
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace HeckeInverse
open IwahoriHeckeStatements KernelConvolutionRepresentatives ConvolutionLinear ConvolutionMass TranspositionWords ShiftPermutationMatrices SimpleHeckeOperator WordHeckeOperator HeckeNonneg CosetCount HeckeCast

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} {A : Type} [CommRing A]

theorem tP_inv_tP_cancel {g : GL (Fin m) K} (hR : IsDoubleCosetRepresentatives₂ (iwahoriSubgroup L m) g (fun _ : Unit => g))
    (hR' : IsDoubleCosetRepresentatives₂ (iwahoriSubgroup L m) g⁻¹ (fun _ : Unit => g⁻¹)) {ψ : GL (Fin m) K → A} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) :
    tP L g⁻¹ (tP L g ψ) = ψ := by
  funext x
  rw [heckeOperator_apply_of_single_coset L hR' (ψ := tP L g ψ) (isBiinvariantFiniteSupport_indicator_convolution hR hψ).linv, heckeOperator_apply_of_single_coset L hR hψ.linv, inv_inv, ← mul_assoc,
    inv_mul_cancel, one_mul]

theorem good_of {ψ : GL (Fin m) K → ℤ} (hψ : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) ψ) : GoodK (iwahoriSubgroup L m) ψ := by
  refine ⟨fun a ha b hb x => by rw [hψ.rinv _ b hb, hψ.linv a ha], ?_⟩
  obtain ⟨T, hT⟩ := hψ.fin
  refine ⟨T, fun x hx => ?_⟩
  obtain ⟨t, ht, hm⟩ := hT x hx
  exact ⟨t, ht, 1, (iwahoriSubgroup L m).one_mem, t⁻¹ * x, hm, by group⟩

theorem lamU (j : ℕ) (hj : j ≤ m) :
    doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) (uniformizerCocharacter L m j) = eK L j (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) 1) := by
  rw [cast_kernelOperator_indicator L j hj, kernelOperator_indicator_eq L j hj, ← cast_ind]

theorem left (j : ℕ) (hj : j ≤ m) :
    cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) (uniformizerCocharacter L m j)) (dK L j (doubleCosetIndicator₃ (iwahoriSubgroup L m) 1)) =
      ((L.q : A) ^ (j * (m - j))) • doubleCosetIndicator₃ (iwahoriSubgroup L m) 1 := by
  have h1 : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) 1) := isBiinvariantFiniteSupport_indicator representativeSystem_one
  have hD := nc_dK_of_nc L j hj h1
  rw [lamU L j hj]
  unfold eK
  rw [convolution_tw_left _ (hW j) (χ := tP L (auxGeneralLinearElement L j) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) 1)) (isBiinvariantFiniteSupport_indicator_convolution (rsQ L j hj) h1) hD.linv]
  unfold tP
  rw [cosetKernelConvolution_assoc (rsQ L j hj) h1 hD.linv, indicator_one_convolution hD.linv]
  unfold dK
  rw [show cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (auxGeneralLinearElement L j)) (tP L (auxGeneralLinearElement L j)⁻¹ (tw' L (wd m j) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) 1)))
      = tP L (auxGeneralLinearElement L j) (tP L (auxGeneralLinearElement L j)⁻¹ (tw' L (wd m j) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) 1))) from rfl,
    tP_tP_inv_cancel L (rsQ L j hj) (repSystem_inv_singleton L j hj) (biinvariantFiniteSupport_wordHeckeScaledInv _ (hW j) h1), tw_tw' _ (hW j) h1, wd_len m j hj]

theorem right (j : ℕ) (hj : j ≤ m) :
    cosetKernelConvolution₂ (iwahoriSubgroup L m) (dK L j (doubleCosetIndicator₃ (iwahoriSubgroup L m) 1)) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) (uniformizerCocharacter L m j)) =
      ((L.q : A) ^ (j * (m - j))) • doubleCosetIndicator₃ (iwahoriSubgroup L m) 1 := by
  have h1 : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) 1) := isBiinvariantFiniteSupport_indicator representativeSystem_one
  have hU : IsLeftInvariantKernel (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) (uniformizerCocharacter L m j)) := lInv_doubleCoset_kernel _
  unfold dK
  unfold tP
  rw [cosetKernelConvolution_assoc (repSystem_inv_singleton L j hj) (biinvariantFiniteSupport_wordHeckeScaledInv _ (hW j) h1) hU, convolution_tw_variant_left _ (hW j) h1 hU, indicator_one_convolution hU, lamU L j hj]
  unfold eK
  have hP : IsBiinvariantFiniteSupport (iwahoriSubgroup L m) (tP L (auxGeneralLinearElement L j) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) 1)) := isBiinvariantFiniteSupport_indicator_convolution (rsQ L j hj) h1
  rw [tw'_tw _ (hW j) hP, wd_len m j hj]
  rw [show cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (auxGeneralLinearElement L j)⁻¹) ((L.q : A) ^ (j * (m - j)) • tP L (auxGeneralLinearElement L j) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) 1))
      = tP L (auxGeneralLinearElement L j)⁻¹ ((L.q : A) ^ (j * (m - j)) • tP L (auxGeneralLinearElement L j) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) 1)) from rfl,
    tP_map_smul L (repSystem_inv_singleton L j hj) hP, tP_inv_tP_cancel L (rsQ L j hj) (repSystem_inv_singleton L j hj) h1]

end HeckeInverse

theorem ihInv : IwahoriHeckeStatements.IwahoriHeckeIntegralQuasiInverse := by
  intro K _ L m j hj
  refine ⟨HeckeNonneg.dK L j (IwahoriHeckeStatements.doubleCosetIndicator₃ (A := ℤ) (IwahoriHeckeStatements.iwahoriSubgroup L m) 1),
    HeckeInverse.good_of L (HeckeNonneg.nc_dK_of_nc L j hj (ConvolutionLinear.isBiinvariantFiniteSupport_indicator ConvolutionMass.representativeSystem_one)), fun A _ => ?_⟩
  have e : (fun g => ((HeckeNonneg.dK L j (IwahoriHeckeStatements.doubleCosetIndicator₃ (A := ℤ) (IwahoriHeckeStatements.iwahoriSubgroup L m) 1) g : ℤ) : A)) =
      HeckeNonneg.dK L j (IwahoriHeckeStatements.doubleCosetIndicator₃ (A := A) (IwahoriHeckeStatements.iwahoriSubgroup L m) 1) := (HeckeCast.cast_secondKernelOperator_indicator L j hj).symm
  rw [e]
  exact ⟨HeckeInverse.left L j hj, HeckeInverse.right L j hj⟩

end EichlerShimuraIwahori

end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace HeckeMonomialSpan
open IwahoriHeckeStatements

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} {A : Type} [CommRing A] {M : Type} [AddCommGroup M]
  [Module A M] (R : HeckeRingModule (iwahoriSubgroup L m) A M)

def heckeMonomialSubmonoid : Submonoid (Module.End A M) :=
  Submonoid.closure {u | ∃ j ≤ m, u = iwahoriOperatorU₂ L R j ∨ u = Ring.inverse (iwahoriOperatorU₂ L R j)}

theorem heckeOperatorU_eq_of_rank_le (j : ℕ) (h : m ≤ j) : iwahoriOperatorU₂ L R j = iwahoriOperatorU₂ L R m := by
  unfold iwahoriOperatorU₂; rw [IwahoriKernelFiniteness.lam_ge (L := L) (m := m) j h]

theorem theta_eq_smul_heckeMonomial (j : ℕ) : ∃ s : A, ∃ a ∈ heckeMonomialSubmonoid L R, thM L R j = s • a := by
  refine ⟨(L.q : A) ^ j, ?_⟩
  by_cases hj : j + 1 ≤ m
  · refine ⟨iwahoriOperatorU₂ L R (j + 1) * Ring.inverse (iwahoriOperatorU₂ L R j), ?_, rfl⟩
    exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨j + 1, hj, Or.inl rfl⟩)
      (Submonoid.subset_closure ⟨j, by omega, Or.inr rfl⟩)
  · refine ⟨iwahoriOperatorU₂ L R m * Ring.inverse (iwahoriOperatorU₂ L R m), ?_, ?_⟩
    · exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨m, le_rfl, Or.inl rfl⟩)
        (Submonoid.subset_closure ⟨m, le_rfl, Or.inr rfl⟩)
    · unfold thM; rw [heckeOperatorU_eq_of_rank_le L R (j + 1) (by omega), heckeOperatorU_eq_of_rank_le L R j (by omega)]

theorem eq_smul_heckeMonomial_of_mem_closure_theta {c : Module.End A M} (hc : c ∈ Submonoid.closure (Set.range (thM L R))) :
    ∃ s : A, ∃ a ∈ heckeMonomialSubmonoid L R, c = s • a := by
  induction hc using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact theta_eq_smul_heckeMonomial L R j
  | one => exact ⟨1, 1, Submonoid.one_mem _, by rw [one_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s, a, ha, rfl⟩ := hx
    obtain ⟨t, b, hb, rfl⟩ := hy
    exact ⟨s * t, a * b, Submonoid.mul_mem _ ha hb, by rw [smul_mul_smul_comm]⟩

theorem span_le (E : Module.End A M) :
    Submodule.span A {y | ∃ c ∈ Submonoid.closure (Set.range (thM L R)), ∃ x' : M, y = c (E x')} ≤
      Submodule.span A {y | ∃ a ∈ heckeMonomialSubmonoid L R, ∃ x' : M, y = a (E x')} := by
  rw [Submodule.span_le]
  rintro y ⟨c, hc, x', rfl⟩
  obtain ⟨s, a, ha, rfl⟩ := eq_smul_heckeMonomial_of_mem_closure_theta L R hc
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, x', rfl⟩)

end HeckeMonomialSpan
end EichlerShimuraIwahori
end
end
