import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.FullSets
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Moebius
import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes

noncomputable section
namespace RankTwoForms.Points.Knives.Short
open GaussianFoundations Maass Planes Finset Polynomial
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {L : Lin} (𝒜 : Acts Q R L) [Ranked L] [PolyClosed R] [Q.Linear] {θ v : ℝ} {x : Unit → L.M}

omit [PolyClosed R] in
theorem powers_matrix {a b c d : Qbar} (ha : Powers R a) (hb : Powers R b) (hc : Powers R c) (hd : Powers R d) : ∀ i j, Powers R (!![a, b; c, d] i j) := by
  simp [Fin.forall_fin_two, *]

theorem polys_one : 𝒜.polys Unit 1 = ⊤ := 𝒜.polys_eq_top (by simp)

theorem mem_polys_one (x) : x ∈ 𝒜.polys Unit 1 := by simp [polys_one]

section
variable {q : Qbar} (p : Powers R q)
include p

theorem moebius_diagonal (o : 0 ≤ v) (m : x ∈ 𝒜.polys Unit v) : 𝒜.moebius Unit v !![q, 0; 0, 1] x = 𝒜.affine Unit q 0 x :=
  𝒜.oper_congr_on (.moebius (powers_matrix p .zero .zero .one) (Q.short_len v)) (.affine p .zero) m (Acts.ratio_len_succ o) <| .of_forall fun i f h => by
    rw [Polynomial.comp, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (Acts.natDegree_le_of_lt h))]; simp [moebiusPoly]

variable (k : 𝒜.Kills fun i => q ^ Q.len θ i) (o : 0 ≤ θ)
include k o

theorem affine_cut (x) : 𝒜.affine Unit q 0 (𝒜.cut Unit θ x) = 𝒜.affine Unit q 0 x := by
  have a := IsOper.affine p .zero
  rw [Acts.affine, 𝒜.oper_jet a .zero]
  refine DFunLike.congr_fun (𝒜.oper_eq_of_kills k (a.comp (.jet .zero _))
    ((IsOper.mul (.X_pow (Q.short_len θ))).comp (a.comp (IsMonic.X_pow (Q.ratio_len o)).quo)) (.of_forall fun i f => ?_)).symm x
  conv_rhs => rw [← modByMonic_add_div f (X ^ Q.len θ i)]
  simp [mul_pow, mul_assoc]

theorem rk_affine_le (n : q ≠ 0) (l : θ ≤ 1) : rk (𝒜.affine Unit q 0).range ≤ θ / 2 := by
  have l : θ ≤ Nat.card Unit := by simpa
  have d := powers_matrix p .zero .zero .one
  have s := powers_matrix (R := R) .zero .one .one .zero
  have a : (𝒜.affine Unit q 0).range ≤ (𝒜.affine Unit q 0).image (𝒜.polys Unit θ) := Lin.Map.image_le_iff.2 fun x _ =>
    Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨_, 𝒜.jet_mem_polys .zero θ x, affine_cut 𝒜 p k o x⟩)
  have z : 𝒜.moebius Unit θ !![0, q; q, 0] = 0 := (𝒜.oper_eq_of_kills k .zero (.moebius s (Q.short_len θ)) (.of_forall fun i f => by
    simp only [moebiusPoly, zero_add, mul_sum]
    refine sum_congr rfl fun j m => ?_
    rw [← pow_mul_pow_sub q (mem_range_succ_iff.1 m)]; simp; ring)).trans 𝒜.oper_zero
  have b : exc ((𝒜.affine Unit q 0).image (𝒜.polys Unit θ)) ⊥ ≤ exc (𝒜.polys Unit θ ⊓ (𝒜.affine Unit q 0).ker) ⊥ := by
    refine excess_le_of_map₂ (𝒜.moebius Unit θ !![0, 1; 1, 0]) fun y h => ?_
    obtain ⟨x, m, rfl⟩ := Lin.Map.mem_image.1 h
    have m' := 𝒜.affine_mem_polys p .zero o m
    have m'' := 𝒜.moebius_mem_polys s o m'
    simp only [Lin.Sub.mem_inf, Lin.Map.mem_preimage, Lin.Sub.mem_bot]
    refine ⟨⟨m'', ?_⟩, fun h => ?_⟩
    · rw [← moebius_diagonal 𝒜 p o m'', ← moebius_diagonal 𝒜 p o m, 𝒜.moebius_moebius d o l s (by simpa) (by simp) m,
        𝒜.moebius_moebius (by simpa using powers_matrix .zero p .one .zero) o l d (by simpa) (by simpa) m]
      simp [z]
    · rw [← 𝒜.moebius_inv s o l s (by simp [Matrix.one_fin_two]) m', h, map_zero]
  simp only [excess_eq_rank_sub_rank_inf₂, inf_bot_eq] at b
  linarith [rk_mono a, (𝒜.affine Unit q 0).rk_exact (𝒜.polys Unit θ), 𝒜.rk_polys o l]

end

def disc (q y : ℕ) : Matrix (Fin 2) (Fin 2) Qbar := if y = q then !![0, 1; 1, 0] else !![1, y; 0, 1]

variable {q : SplitPrime} (int : ∀ a ∈ q.ideal.asIdeal, Powers R (intEmb a / q.1))
include int

theorem exists_disc {c : ℕ} (d : q.1 ∣ c) (a b : FldInt) :
    ∃ y ∈ range (q.1 + 1), ∃ g, (∀ i j, Powers R (g i j)) ∧ disc q y * !![(q.1 : Qbar), 0; 0, 1] * g = !![(c : Qbar), intEmb a; 0, intEmb b] := by
  obtain ⟨c, rfl⟩ := d
  have n : (q.1 : Qbar) ≠ 0 := mod_cast q.2.ne_zero
  by_cases h : q.residue b = 0
  · exact ⟨q, by simp, _, powers_matrix (d := intEmb a) .zero (int b h) (.nat (q * c)) (by simpa [n] using int (a * q.1) (by simp [q.mem_ideal])),
      by simp [disc, mul_div_cancel₀ _ n]⟩
  obtain ⟨y, l, e⟩ : ∃ y < q.1, y = q.residue a / q.residue b := ⟨_, ZMod.val_lt _, ZMod.natCast_zmod_val _⟩
  refine ⟨y, mem_range_succ_iff.2 l.le, _, powers_matrix (d := intEmb b) (.nat c) (int (a - y * b) (by simp [q.mem_ideal, e, h])) .zero
    (by simpa [n] using int (b * q.1) (by simp [q.mem_ideal])), ?_⟩
  simp [disc, l.ne, mul_div_cancel₀ _ n]

theorem exists_vanishing (k : 𝒜.Kills fun i => q.1 ^ Q.len θ i) (o : 0 ≤ θ) (l : θ ≤ 1) : ∃ K : L.Sub Unit, exc ⊤ K ≤ (q.1 + 1) * (θ / 2) ∧
    ∀ x ∈ K, ∀ a b (c : ℕ), q.1 ∣ c → c ≠ 0 → intEmb b ≠ 0 → 𝒜.moebius Unit 1 !![c, intEmb a; 0, intEmb b] x = 0 := by
  refine ⟨(range (q.1 + 1)).inf fun y => (𝒜.moebius Unit 1 (disc q y)).preimage (𝒜.affine Unit q.1 0).ker, ?_, fun x m a b c d hc hb => ?_⟩
  · conv_lhs => rw [← inf_top (range (q.1 + 1))]
    grw [exc_finsetInf_le_sum₂, sum_le_card_nsmul _ _ (θ / 2) fun y _ => ?_]
    · simp
    grw [← (𝒜.moebius Unit 1 (disc q y)).preimage_top, Lin.Map.excess_preimage_le₄, excess_eq_rank_sub_rank_inf₂]
    linarith [rk_affine_le 𝒜 (.nat q.1) k o (mod_cast q.2.ne_zero) l, (𝒜.affine Unit q.1 0).rk_exact ⊤]
  obtain ⟨y, h, g, i, eq⟩ := exists_disc int d a b
  have m := inf_le (f := fun y => (𝒜.moebius Unit 1 (disc q y)).preimage (𝒜.affine Unit q.1 0).ker) h m
  have u : ∀ i j, Powers R (disc q y i j) := by
    unfold disc; split_ifs; exacts [powers_matrix .zero .one .one .zero, powers_matrix .one (.nat y) .zero .one]
  have v := powers_matrix (R := R) (.nat q.1) .zero .zero .one
  have n : (disc q y * !![(q.1 : Qbar), 0; 0, 1] * g).det ≠ 0 := by rw [eq]; simp [hc, hb]
  rw [Matrix.det_mul, mul_ne_zero_iff] at n
  have n' := mul_ne_zero_iff.1 (Matrix.det_mul (disc q y) _ ▸ n.1)
  simp only [Lin.Map.mem_preimage, Lin.Sub.mem_bot] at m
  rw [← eq, ← 𝒜.moebius_moebius (fun i j => by rw [Matrix.mul_apply, Fin.sum_univ_two]; exact ((u ..).mul (v ..)).add ((u ..).mul (v ..))) zero_le_one (by simp) i n.1 n.2
    (mem_polys_one 𝒜 x), ← 𝒜.moebius_moebius u zero_le_one (by simp) v n'.1 n'.2 (mem_polys_one 𝒜 x), moebius_diagonal 𝒜 (.nat q.1) zero_le_one (mem_polys_one 𝒜 _), m, map_zero]

end RankTwoForms.Points.Knives.Short
