import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.RationalCoefficients

noncomputable section
namespace SteinbergForms.Local
open MvPowerSeries Filter Topology Maass SteinbergRankThree.Half LocalThetaSections
open SteinbergRankThree.Datum (ℓ)
open Finsupp (weight)
open scoped Matrix

variable [SteinbergRankThree.Datum] {σ : Scale} {ι J : Type} [Fintype ι] [Fintype J] {κ ρ : σ → Type} [∀ i, Fintype (κ i)] {ω : ι → ℝ} {s t ε δ C K ν : ℝ} {m : ℕ}
  {b : ∀ i, κ i → Pt ι → ℂ_[ℓ]} {a : ∀ i, Matrix (ρ i) (κ i) Cl}

theorem LocalThetaSections.eventually_level (B : Matrix ι J ℚ_[ℓ]) : ∀ᶠ m in atTop, ∀ i j, ‖B i j‖ ≤ (ℓ : ℝ) ^ m :=
  eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_le_pow _

theorem Reads.comp_lin [DecidableEq ι] {U} (h : Reads U C K ν b a) (B : GL ι ℚ_[ℓ]) : Reads (lin B.1 ⁻¹' U ·) C K ν (fun i u x => b i u (lin B.1 x)) a where
  int := h.int
  zero := h.zero
  splits p := let ⟨_, l⟩ := (eventually_level B.1).exists; let ⟨_, h⟩ := h.splits p
    ⟨_, fun θ u s v => (h θ u s v).mono fun _ h v a b => (h v a b).comp l⟩
  le p k θ u s v t w := let ⟨m, l⟩ := (eventually_level B⁻¹.1).exists; (h.le p (k + m) θ u s v t w).mono fun _ h v a b => h v a <| by
    simpa only [Set.preimage_preimage, comb, lin_inv] using! b.comp l

namespace LocalThetaSections

theorem eventually_mul_small (l : s < t) (c : ℝ) : ∀ᶠ i : σ in σ.𝒰, c * small t i ≤ small s i :=
  (((tendsto_natCast_atTop_atTop.comp σ.tendsto_N).const_mul_atTop (sub_pos.2 l)).eventually (exists_le_rpow c)).mono fun i h => by
    convert h (s * σ.N i) using 3 <;> simp only [small, Function.comp] <;> ring_nf

def box (ω : ι → ℝ) (s : ℝ) : Set (Pt ι) := {x | ∀ j, ‖coordAt 0 x j‖ ≤ (ℓ : ℝ) ^ (-(s * ω j))}

theorem periodic_box : Periodic 0 (box ω s) := fun _ h _ e j => e ▸ h j
theorem prod_radius (d : ι →₀ ℕ) : ∏ j, ((ℓ : ℝ) ^ (-(s * ω j))) ^ d j = (ℓ : ℝ) ^ (-(s * weight ω d)) := by
  simp only [← Real.rpow_mul_natCast p_pos.le, ← Real.rpow_sum_of_pos p_pos, Finsupp.weight_eq_sum]
  simp [Finset.mul_sum, mul_comm (ω _), mul_assoc]

variable (pos : ∀ j, 0 < ω j) (E : Curve) {F : MvPowerSeries ι ℂ_[ℓ]}
include pos

theorem box_anti : Antitone (box ω) := fun s t l _ h j => (h j).trans (by simpa [pos j])
theorem radius_lt (p : 0 < s) (j) : (ℓ : ℝ) ^ (-(s * ω j)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_p (by simpa [pos j])
theorem bdd_box (p : 0 < s) : Bdd (box ω s) := (bdd_iff 0).2 (under_pi.2 fun j => .of_le (radius_lt pos p j) fun _ h => h j)
omit [SteinbergRankThree.Datum] in
theorem finite_weight (ν : ℝ) : {d : ι →₀ ℕ | weight ω d < ν}.Finite := by
  classical
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun j => ⌊ν / ω j⌋₊)).subset fun d h j => Nat.le_floor ((le_div_iff₀ (pos j)).2 (le_trans ?_ h.out.le))
  simpa [Finsupp.weight_eq_sum] using Finset.single_le_sum (f := fun j => d j * ω j) (fun j _ => by have := pos j; positivity) (Finset.mem_univ j)

theorem splits_of_coeff (i : F ∈ integral ι) (p : 0 < ε) (u : 0 < s) (v : 0 < t) (h : ∀ d, weight ω d < ν → ‖coeff d F‖ ≤ ε) :
    Splits 0 (box ω s) (box ω t) ε ((ℓ : ℝ) ^ (-(t * ν))) (E.fn F) := by
  let G : MvPowerSeries ι ℂ_[ℓ] := fun d => if weight ω d < ν then 0 else coeff d F
  have e (d) : coeff d G = if weight ω d < ν then 0 else coeff d F := rfl
  have k : G ∈ integral ι := fun d => by rw [e]; split; exacts [zero_mem _, i d]
  obtain ⟨g, m, n⟩ := characterClosureSubring.exists_poly (E.fn_mem k) _ ((bdd_box pos u).union (bdd_box pos v)) _ (lt_min p (p_rpow_pos (-(t * ν))))
  refine ⟨g, m, fun x o => near_trans ?_ ((n x (.inl o)).trans (min_le_left ..)),
    fun x o => le_of_near ((norm_sub_rev ..).trans_le ((n x (.inr o)).trans (min_le_right ..))) (ev_le fun d => ?_)⟩
  · rw [Curve.fn, Curve.fn, ← ev_sub (bdd i) (bdd k) (E.τ_lt x)]
    exact ev_le_of_coeff (E.τ_lt x).le fun d => by rw [map_sub, e]; split <;> simp [*, p.le]
  rw [e]; split_ifs with l
  · simp [(p_rpow_pos _).le]
  refine (mul_le_of_le_one_left (norm_nonneg _) (i d)).trans (le_trans ?_ ((prod_radius (s := t) (ω := ω) d).trans_le (by simpa [v] using l)))
  simp only [norm_prod, norm_pow, E.norm_τ]; gcongr; exact o _

theorem coeff_le_box (i : F ∈ bounded ι) (u : 0 < s) (h : ∀ x ∈ box ω s, ‖E.fn F x‖ ≤ ε * (ℓ : ℝ) ^ (-(s * ν))) {d} (l : weight ω d ≤ ν) : ‖coeff d F‖ ≤ ε := by
  refine le_of_mul_le_mul_right (le_trans ?_ (coeff_le i (fun _ => p_rpow_pos _) (fun j => (radius_lt pos u j).le) (fun t l => ?_) d)) (p_rpow_pos (-(s * ν)))
  · rw [prod_radius]; gcongr; exact one_lt_p.le
  obtain ⟨x, rfl⟩ := E.exists_τ ((pi_norm_lt_iff one_pos).2 fun j => (l j).trans (radius_lt pos u j))
  exact h x fun j => E.norm_τ x j ▸ (l j).le

theorem coeff_of_splits (i : F ∈ bounded ι) (u : 0 < s) (v : 0 < t)
    (h : Splits 0 (box ω s) (box ω t) (ε * (ℓ : ℝ) ^ (-(s * ν))) (ε * (ℓ : ℝ) ^ (-(t * ν))) (E.fn F)) {d} (l : weight ω d ≤ ν) : ‖coeff d F‖ ≤ ε := by
  obtain ⟨g, m, a, b⟩ := h
  obtain ⟨G, k, rfl⟩ : ∃ G ∈ bounded ι, E.fn G = g := by
    refine polys_le (S := ⟨⟨⟨E.fn '' bounded ι, ?_⟩, 0, zero_mem _, funext fun _ => ev_zero⟩, ?_⟩) (fun a o => (E.exists_fn (characterClosureSubring.chr o)).imp fun _ => .imp_left bdd) m
    · rintro _ _ ⟨F, a, rfl⟩ ⟨G, b, rfl⟩; exact ⟨_, add_mem a b, funext fun x => ev_add a b (E.τ_lt x)⟩
    · rintro c _ ⟨F, a, rfl⟩; exact ⟨_, (bounded ι).smul_mem a c, funext fun _ => ev_smul ..⟩
  exact le_of_near (coeff_le_box pos E (sub_mem i k) u (fun x o => (congrArg _ (ev_sub i k (E.τ_lt x))).trans_le (a x o)) l) (coeff_le_box pos E k v b l)

omit pos in
theorem comb_integral {F : J → MvPowerSeries ι ℂ_[ℓ]} (h : ∀ j, F j ∈ integral ι) {v : J → Cl} (l : ‖v‖ ≤ 1) : ∑ j, (v j : ℂ_[ℓ]) • F j ∈ integral ι :=
  sum_mem fun j _ => smul_within ((PadicComplex.norm_extends ℓ _).trans_le ((norm_le_pi_norm v j).trans l)) (h j)

theorem reads_coeff [DecidableEq J] {e : J → Pt ι → ℂ_[ℓ]} (an : ∀ j, e j ∈ characterClosureSubring (lev ι m)) (du : HasDual m e) {Φ : ∀ i, κ i → J → _} (int : ∀ i u j, Φ i u j ∈ integral ι)
    (eq : ∀ i u, b i u = ∑ j, e j * E.fn (Φ i u j)) (ia : IsInt a)
    (row : ∀ i r, a i r = 0 ∨ ∃ j d, weight ω d < ν * σ.N i ∧ ∀ u, a i r u = coeff d (Φ i u j))
    (all : ∀ i j d, weight ω d < ν * σ.N i → ∃ r, ∀ u, a i r u = coeff d (Φ i u j)) (c : 2 ≤ C) : Reads (box ω) C K ν b a := by
  let F (i) (v : κ i → Cl) (j) := ∑ u, (v u : ℂ_[ℓ]) • Φ i u j
  have f (i v) : comb (b i) v = ∑ j, e j * E.fn (F i v j) := by
    ext x; simp only [F, E.fn_comb (int i · _), comb, eq, Finset.sum_apply, Pi.mul_apply, Finset.mul_sum, mul_left_comm (e _ x)]; exact Finset.sum_comm
  have n {i r j d} (h : ∀ u, a i r u = coeff d (Φ i u j)) (v) : ‖(a i *ᵥ v) r‖ = ‖coeff d (F i v j)‖ := by
    rw [← PadicComplex.norm_extends, PadicComplex.coe_eq]; simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, F, coeff_smul, ← h, mul_comm]; rfl
  refine ⟨ia, fun z i => funext fun r => (row i r).resolve_right fun ⟨_, d, l, _⟩ => l.not_ge ((mul_nonpos_of_nonpos_of_nonneg z (Nat.cast_nonneg _)).trans ?_),
    fun p => ⟨m, fun θ _ s o => .of_forall fun i v l h => ?_⟩, fun p k θ _ s o t q => ?_⟩
  · rw [Finsupp.weight_eq_sum]; exact Finset.sum_nonneg fun j _ => nsmul_nonneg (pos j).le _
  · have u : 0 < C := by linarith
    have w := u.trans_le o.1
    rw [f]
    refine .sum (fun j => (((splits_of_coeff pos E (ν := ν * σ.N i) (comb_integral (int i · j) l) (p_rpow_pos _) u w fun d l =>
      let ⟨r, e⟩ := all i j d l; (n e v).ge.trans (h r)).up m.zero_le).mul (an j) (bdd_box pos u) (bdd_box pos w) (p_rpow_pos _)).mono le_rfl le_rfl ?_ ?_)
      (p_rpow_pos _).le (p_rpow_pos _).le
    all_goals exact p_rpow_le.2 (by linarith [show 0 ≤ ν * C * σ.N i by positivity])
  let c := ((ℓ : ℝ) ^ m) ^ Fintype.card ι
  let c' := ((ℓ : ℝ) ^ k) ^ Fintype.card ι
  have sm (s) : ∀ᶠ i : σ in σ.𝒰, c * (c' * small (θ + ν * (s + C)) i) ≤ small θ i * (ℓ : ℝ) ^ (-((s + 1) * (ν * σ.N i))) :=
    (eventually_mul_small (s := θ + ν * (s + 1)) (t := θ + ν * (s + C)) (by gcongr; linarith) (c * c')).mono fun i h => (mul_assoc ..).ge.trans (h.trans_eq (by
      rw [small, small, ← Real.rpow_add p_pos]; ring_nf))
  have per (s) : Periodic m (box ω s) := fun x o y e => periodic_box x o y (funext fun j => characterClosureSubring.periodic (characterClosureSubring.up (characterClosureSubring.coord 0 j) m.zero_le) e)
  filter_upwards [sm s, sm t] with i u w v l h r
  obtain z | ⟨j, d, low, e⟩ := row i r
  · simp [Matrix.mulVec, z, small, (p_rpow_pos _).le]
  obtain ⟨g, i, x⟩ := du.coeff j
  have o : 0 < s + 1 := by linarith [o.1]
  have q : 0 < t + 1 := by linarith [q.1]
  have y (j) := comb_integral (int _ · j) l
  rw [f] at h
  have := (((h.mono (box_anti pos (lt_add_one s).le) (box_anti pos (lt_add_one t).le) le_rfl le_rfl).down (per _) (per _) fun _ _ =>
    characterClosureSubring.periodic (sum_mem fun j _ => mul_mem (an j) (characterClosureSubring.up (E.fn_mem (y j)) m.zero_le))).mul i (bdd_box pos o) (bdd_box pos q)
    (mul_pos (pow_pos (pow_pos p_pos _) _) (p_rpow_pos _))).mean (k := 0) periodic_box periodic_box
  rw [x _ fun j => E.fn_mem (y j)] at this
  exact (n e v).trans_le (coeff_of_splits pos E (bdd (y j)) o q (this.mono le_rfl le_rfl u w) low.le)

omit pos in
def Curve.Rational (b : ∀ i, κ i → Pt ι → ℂ_[ℓ]) : Prop := ∃ 𝕜, ∀ i u, ∃ F ∈ integral ι ⊓ rational ι 𝕜, E.fn F = b i u

theorem exists_reads_box [DecidableEq ι] (r : E.Rational b) {B : GL ι ℚ_[ℓ]} (h : ∀ i j, ‖B.1 i j‖ ≤ 1) (ν) :
    ∃ (ρ : σ → ℕ) (a : ∀ i, Matrix (Fin (ρ i)) (κ i) Cl), ∀ C ≥ 2, ∀ K, Reads (lin B.1 ⁻¹' box ω ·) C K ν b a := by
  obtain ⟨m, l⟩ := (eventually_level B⁻¹.1).exists
  obtain ⟨J, _, _, e, an, du, dec⟩ := E.exists_decomp h l
  obtain ⟨𝕜, r⟩ := r
  choose F o f using r
  choose Φ o' eq using fun i u => dec (𝕜 ⊔ E.coef) le_sup_right _ ⟨(o i u).1, rational_mono le_sup_left (o i u).2⟩
  choose c int ce using fun i u j d => exists_int ((o' i u j).2 d) ((o' i u j).1 d)
  have _ (i : σ) : Finite {d : ι →₀ ℕ // weight ω d < ν * σ.N i} := finite_weight pos _
  let q (i : σ) := (Finite.equivFin (J × {d : ι →₀ ℕ // weight ω d < ν * σ.N i})).symm
  refine ⟨_, fun i r u => c i u (q i r).1 (q i r).2, fun C l K => ?_⟩
  simpa only [inv_lin, f] using (reads_coeff pos E (K := K) (a := fun i r u => c i u (q i r).1 (q i r).2) an du (fun i u j => (o' i u j).1) eq ⟨_, fun _ _ _ => int ..⟩
    (fun i r => .inr ⟨_, _, (q i r).2.2, fun _ => ce ..⟩) (fun i j d w => ⟨(q i).symm (j, ⟨d, w⟩), by simp [ce]⟩) l).comp_lin B

end LocalThetaSections
end SteinbergForms.Local
