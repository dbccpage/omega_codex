import Gln.GaussianModel.Varieties.Transfer.GeneratedSubspaces
import Gln.GaussianModel.Varieties.Transfer.IdealPowers
noncomputable section
namespace GaussianVarieties.Transfer
open MvPolynomial Filter Topology Pointwise
variable {𝒪 K σ ι κ : Type}

section
variable [CommRing K] {i j k : ℕ} {g : MvPolynomial σ K} {A : Submodule K (MvPolynomial σ K)}

abbrev Spare (σ : Type) := Option (Option σ)

def embed (i j : ℕ) : MvPolynomial σ K →ₗ[K] MvPolynomial (Spare σ) K :=
  .mulRight K (X none ^ j) ∘ₗ (rename some).toLinearMap ∘ₗ .mulRight K (X none ^ i) ∘ₗ (rename some).toLinearMap

theorem embed_apply : embed i j g = rename some (rename some g * X none ^ i) * X none ^ j := rfl

def spare : MvPolynomial (Spare σ) K →ₐ[K] Polynomial (Polynomial (MvPolynomial σ K)) := 
  aeval (S₁ := Polynomial (Polynomial (MvPolynomial σ K))) fun | none => .X | some none => .C .X | some (some l) => .C (.C (X l))

@[simp] theorem spare_rename : spare (rename (some ∘ some) g) = .C (.C g) := by
  induction g using MvPolynomial.induction_on <;> simp_all [spare]

def part (i j : ℕ) : MvPolynomial (Spare σ) K →ₗ[K] MvPolynomial σ K :=
  (Polynomial.lcoeff _ i).restrictScalars K ∘ₗ (Polynomial.lcoeff _ j).restrictScalars K ∘ₗ spare.toLinearMap

theorem part_embed (i' j') : part i' j' (embed i j g) = if i' = i ∧ j' = j then g else 0 := by
  have : spare (embed i j g) = .monomial j (.monomial i g) := by simp [embed_apply, ← Polynomial.C_mul_X_pow_eq_monomial]; simp [spare]
  by_cases a : i = i' <;> by_cases b : j = j' <;> simp_all [part, Polynomial.coeff_monomial, eq_comm]

def spread (k : ℕ) (A : Submodule K (MvPolynomial σ K)) : Submodule K (MvPolynomial (Spare σ) K) := ⨆ p : Fin k × Fin k, A.map (embed p.1 p.2)

theorem spread_le {Y} : spread k A ≤ Y ↔ ∀ i < k, ∀ j < k, ∀ g ∈ A, embed i j g ∈ Y := by
  simp only [spread, iSup_le_iff, Submodule.map_le_iff_le_comap, Prod.forall, Fin.forall_iff]; rfl

variable (σ K) in
def ball (n : ℕ) : Submodule K (MvPolynomial σ K) := ⨆ e : Fin n, homogeneousSubmodule σ K e

theorem spread_ball_le {n Y} (h : ∀ i < k, ∀ j < k, ∀ (e : Fin n) (g : MvPolynomial σ K), g.IsHomogeneous e → embed i j g ∈ Y) : spread k (ball K σ n) ≤ Y :=
  spread_le.2 fun i hi j hj _ m => (show ball K σ n ≤ Submodule.comap (embed i j) Y from iSup_le (h i hi j hj)) m
end

variable [CommRing 𝒪] [Field K] [Algebra 𝒪 K] [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ] {η : ℝ}

omit [DecidableEq σ] in
theorem embed_monomial (m : σ →₀ ℕ) (i j) (x : K) : embed i j (monomial m x) = monomial ((m.optionElim i).optionElim j) x := by
  simp only [embed_apply, rename_monomial, ← monomial_add_single]
  have {σ : Type} (m : σ →₀ ℕ) (i) : m.mapDomain some + .single none i = m.optionElim i := by
    ext (_ | l) <;> simp [Option.some_injective σ, Finsupp.mapDomain_of_notMem_range]
  simp only [this]

variable (𝒪 K σ) in
theorem exists_ball (η : ℝ) {c c' : ℝ} (l : c < c') : ∃ T, Made 𝒪 T ∧ ∀ᶠ u in atTop,
    spread ⌈η * u⌉₊ (ball K σ ⌈c * u⌉₊) ≤ T u ∧ T u ≤ spread ⌈η * u⌉₊ (ball K σ ⌈c' * u⌉₊) := by
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt (sub_pos.2 l) (Fintype.card σ)
  let b (a : {a : σ → Fin (⌊c / δ⌋₊ + 1) // ∑ l, a l * δ ≤ c}) (l : Spare σ) : ℝ := l.elim η (·.elim η fun l => (a.1 l + 1) * δ)
  refine ⟨fun u => ⨆ a, box K fun l => ⌈b a l * u⌉₊, .iSup fun a => Made.box (b a), ?_⟩
  filter_upwards [eventually_gt_atTop 0] with u pos
  refine ⟨spread_ball_le fun i hi j hj e g h => ?_, iSup_le fun a => box_le fun m h => ?_⟩
  · rw [g.as_sum, map_sum]
    refine sum_mem fun m k => ?_
    have s : ∑ l, ⌊m l / (δ * u)⌋₊ * δ ≤ c := by
      have : ((∑ l, m l : ℕ) : ℝ) < c * u := Nat.lt_ceil.1 (by rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply, ← h.degree_eq_sum_deg_support k]; exact e.2)
      refine le_trans ?_ ((div_lt_iff₀ pos).2 this).le
      rw [Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_le_sum fun l _ => by grw [Nat.floor_le (by positivity)]; field_simp; rfl
    refine Submodule.mem_iSup_of_mem ⟨fun l => ⟨⌊m l / (δ * u)⌋₊, Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hδ).2 (s.trans' ?_)))⟩, s⟩ ?_
    · exact Finset.single_le_sum (f := fun l => ⌊m l / (δ * u)⌋₊ * δ) (fun _ _ => by positivity) (Finset.mem_univ l)
    rw [embed_monomial]
    refine monomial_mem_box _ ?_
    rintro (_ | _ | l) <;> simp [hi, hj, b]
    rw [Nat.lt_ceil, mul_assoc, ← div_lt_iff₀ (by positivity)]; exact Nat.lt_floor_add_one _
  · have : m = (m.some.some.optionElim (m (some none))).optionElim (m none) := by ext (_ | _ | _) <;> simp
    rw [this, ← embed_monomial]
    refine spread_le.1 le_rfl _ (h (some none)) _ (h none) _ (Submodule.mem_iSup_of_mem ⟨_, Nat.lt_ceil.2 ?_⟩ (isHomogeneous_monomial _ rfl))
    rw [Finsupp.degree_eq_sum, Nat.cast_sum]
    refine (Finset.sum_le_sum fun l _ => (Nat.lt_ceil.1 (h (some (some l)))).le).trans_lt ?_
    rw [← Finset.sum_mul]
    gcongr
    simp [b, add_mul, Finset.sum_add_distrib]; linarith [a.2]

omit [Fintype σ] in
open Classical in
theorem exists_bracket {J : ι → Finset (MvPolynomial σ K)} (hJ : ∀ i, ∀ f ∈ J i, f ∈ forms σ K) {c c' : ι → ℝ} (p : ∀ i, 0 ≤ c i) (l : ∀ i, c i < c' i) :
    ∀ᶠ θ in 𝓝[>] 0, ∃ s : Finset _, (∀ f ∈ s, f ∈ forms σ K) ∧ ∀ᶠ η in 𝓝[>] 0, ∀ᶠ u : ℝ in atTop,
      (power J fun i => ⌈c' i * u⌉₊) ≤ bracket ⌈(θ + 6 * η) * u⌉₊ s ∧ bracket ⌈θ * u⌉₊ s ≤ power J fun i => ⌈c i * u⌉₊ := by
  have near {f : ι → ℝ → ℝ} (h : ∀ i, Continuous (f i)) (l : ∀ i, f i 0 < c' i) : ∀ᶠ x in 𝓝[>] 0, 0 < x ∧ ∀ i, f i x < c' i :=
    eventually_mem_nhdsWithin.and (eventually_all.2 fun i => nhdsWithin_le_nhds (((h i).tendsto 0).eventually_lt_const (l i)))
  filter_upwards [near (f := fun i θ => c i + (1 + (J i).card) * θ) (by fun_prop) (by simpa)] with θ ⟨pos, small⟩
  have (i : ι) : ∃ m : ℕ, c i < m * θ ∧ (m + (J i).card : ℕ) * θ < c' i := ⟨⌊c i / θ⌋₊ + 1, (div_lt_iff₀ pos).1 (Nat.lt_succ_floor _), by
    push_cast; linarith [small i, (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg (p i) pos.le))]⟩
  choose m lo hi using this
  have mul (s t : Finset (MvPolynomial σ K)) (a : ∀ f ∈ s, f ∈ forms σ K) (b : ∀ f ∈ t, f ∈ forms σ K) : ∀ f ∈ s * t, f ∈ forms σ K := fun f m => by
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.1 m; exact mul_mem (a x hx) (b y hy)
  refine ⟨∏ i, J i ^ m i, Finset.prod_induction _ (∀ f ∈ ·, f ∈ forms σ K) mul (by simp) fun i _ => (m i).rec (by simp) fun n h => pow_succ (J i) n ▸ mul _ _ h (hJ i), ?_⟩
  filter_upwards [near (f := fun i η => (m i + (J i).card : ℕ) * (θ + 6 * η)) (by fun_prop) (by simpa using hi)] with η ⟨_, hi⟩
  filter_upwards [eventually_all.2 fun i => (Rate.ceil (p i)).lt ((Rate.ceil pos.le).mul _) (lo i), eventually_gt_atTop 0,
    eventually_all.2 fun i => ((Rate.ceil (by positivity)).mul _).lt (.ceil ((p i).trans (l i).le)) (hi i)] with u lo _ hi
  simp only [map_prod, map_pow, power]
  exact ⟨Finset.prod_le_prod fun i _ => (Ideal.pow_le_pow_right (hi i).le).trans (le_bracket _ (by positivity) _),
    Finset.prod_le_prod fun i _ => (Ideal.pow_right_mono (bracket_le ..) _).trans ((pow_mul' ..).ge.trans (Ideal.pow_le_pow_right (lo i).le))⟩

variable (𝒪) in
theorem exists_colon [CharZero K] [IsFractionRing 𝒪 K] {J : ι → Finset (MvPolynomial σ K)} {I : Finset (MvPolynomial σ K)} (hJ : ∀ i, ∀ f ∈ J i, f ∈ forms σ K)
    (hI : ∀ f ∈ I, f ∈ forms σ K) {c c' : ι → ℝ} (p : ∀ i, 0 ≤ c i) (l : ∀ i, c i < c' i) {d d' : ℝ} (p' : 0 ≤ d) (l' : d < d') :
    ∀ᶠ η in 𝓝[>] 0, ∀ h ∈ forms σ K, ∀ b > 0, ∃ Y, Made 𝒪 Y ∧ ∀ᶠ u : ℝ in atTop,
      (∀ G ∈ Y u, ∀ i j, part i j G ∈ away h ((power J fun i => ⌈c i * u⌉₊) ⊔ .span I ^ ⌈d * u⌉₊)) ∧
      ∀ e < ⌈b * u⌉₊, ∀ g : MvPolynomial σ K, g.IsHomogeneous e → h ^ ⌈b * u⌉₊ * g ∈ (power J fun i => ⌈c' i * u⌉₊) ⊔ .span I ^ ⌈d' * u⌉₊ →
        ∀ i < ⌈η * u⌉₊, ∀ j < ⌈η * u⌉₊, embed i j g ∈ Y u := by
  classical
  obtain ⟨θ, (hθ : 0 < θ), ⟨s, hs, a⟩, t, ht, a'⟩ := (eventually_mem_nhdsWithin.and ((exists_bracket hJ p l).and
    (exists_bracket (fun _ : Unit => hI) (fun _ => p') fun _ => l'))).exists
  filter_upwards [a, a', eventually_mem_nhdsWithin] with η a a' (pos : 0 < η) h ⟨r, hh⟩ b hb
  let z : MvPolynomial (Option σ) K := rename some h * X none - 1
  have dz : (-z).totalDegree ≤ r + 1 := by grw [totalDegree_neg, totalDegree_sub, totalDegree_mul, totalDegree_rename_le, hh.totalDegree_le]; simp
  let B := (r + 1 : ℕ) * (b + (η + 6 * η)) + b + η + 1
  choose Y mY hY using fun f : ↥(s ∪ t) => exists_principal 𝒪 (rename some f.1) pos (b := B) (by positivity) hθ.le
  obtain ⟨Z, mZ, hZ⟩ := exists_principal 𝒪 z pos (b := B) (by positivity) pos.le
  refine ⟨_, (Made.box (·.elim η (·.elim η fun _ => b))).inf ((Made.iSup mY).sup mZ), ?_⟩
  filter_upwards [a, a', eventually_all.2 hY, hZ,
    show ∀ᶠ u in atTop, (r + 1) * (⌈b * u⌉₊ + ⌈(η + 6 * η) * u⌉₊) + ⌈b * u⌉₊ + ⌈η * u⌉₊ < ⌈B * u⌉₊ by rates; simp [B]] with u a a' hY hZ deg
  rw [show power (fun _ : Unit => I) = fun n => .span I ^ n () by ext1; simp [power]] at a'
  refine ⟨fun G ⟨bx, m⟩ i j => ?_, fun e he g hg m i hi j hj => ⟨?_, ?_⟩⟩
  · have fr (g : MvPolynomial σ K) := rename_mem_free (ι := some ∘ some) (l := some none) (by simp) g
    let A := bracket ⌈θ * u⌉₊ (s ∪ t)
    obtain ⟨N, m⟩ := thin (s := rename (some ∘ some) '' (A : Set _)) (Set.image_subset_iff.2 fun g _ => fr g) (fr h) (one_mem _) bx <| by
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 m
      refine Submodule.add_mem_sup (mem_of_iSup hx fun f G m => Ideal.mem_of_dvd _ ((hY f).1 G m) (Ideal.subset_span ?_)) (by simpa [z, Ideal.mem_span_singleton] using hZ.1 y hy)
      exact ⟨f.1 ^ ⌈θ * u⌉₊, Ideal.subset_span ⟨f, f.2, rfl⟩, by simp⟩
    have := (Ideal.span_le (I := ((A.map Polynomial.C).map Polynomial.C).comap spare)).2 (Set.image_subset_iff.2 fun g m => by
      simpa using Ideal.mem_map_of_mem Polynomial.C (Ideal.mem_map_of_mem Polynomial.C m)) m
    refine mem_away.2 ⟨N, (bracket_union ..).trans_le (sup_le_sup a.2 a'.2) ?_⟩
    rw [Ideal.mem_comap, ← map_pow, map_mul, spare_rename] at this
    simpa [part, -map_pow] using Ideal.mem_map_C_iff.1 (Ideal.mem_map_C_iff.1 this j) i
  · rw [g.as_sum, map_sum]
    refine sum_mem fun m k => ?_
    rw [embed_monomial]
    refine monomial_mem_box _ ?_
    rintro (_ | _ | l) <;> simp [hi, hj]
    grw [monomial_le_degreeOf l k, degreeOf_le_totalDegree, hg.totalDegree_le]; exact he
  replace m := ((sup_le_sup a.1 a'.1).trans (bracket_union ..).ge) m
  generalize ⌈b * u⌉₊ = N, ⌈(η + 6 * η) * u⌉₊ = n at *
  rw [embed_apply, ← one_mul (rename some g), ← one_pow (N + n), show 1 = rename some h * X none + -z by simp [z], add_pow]
  simp only [Finset.sum_mul, map_sum]
  refine sum_mem fun k hk => ?_
  obtain ⟨k', eq⟩ := exists_add_of_le (Finset.mem_range_succ_iff.1 hk)
  let q := (-z) ^ k' * (X none ^ (k + i) * C ((N + n).choose k : K))
  have small {f : MvPolynomial σ K} (hf : f.IsHomogeneous (r * k + e)) : (rename some f * q).totalDegree < ⌈B * u⌉₊ := by
    grw [totalDegree_mul, totalDegree_rename_le, hf.totalDegree_le, totalDegree_mul, totalDegree_mul, totalDegree_C, totalDegree_X_pow, totalDegree_pow, dz]
    rw [eq] at deg; linarith
  suffices rename some (rename some (h ^ k * g) * q) * X none ^ j ∈ (⨆ f, Y f u) ⊔ Z u by convert this using 3; simp [q, eq]; ring
  have hom := (hh.pow k).mul hg
  by_cases l : N ≤ k
  · replace m := Ideal.mem_of_dvd _ (mul_dvd_mul_right (pow_dvd_pow h l) g) m
    obtain ⟨x, m⟩ := (Fintype.mem_span_image_iff_exists_fun _).1 m
    rw [← homogeneousComponent_eq_self hom, ← m]
    simp only [Finset.sum_mul, map_sum]
    refine sum_mem fun f _ => Submodule.mem_sup_left (Submodule.mem_iSup_of_mem f ((hY f).2 _ (Dvd.dvd.mul_right ?_ _) (small (homogeneousComponent_isHomogeneous ..)) j hj))
    rw [← map_pow]
    exact map_dvd _ (Ideal.mem_span_singleton.1 (component_mem (Set.singleton_subset_iff.2 (pow_mem ((Finset.mem_union.1 f.2).elim (hs _) (ht _)) _))
      (Ideal.mem_span_singleton.2 (dvd_mul_left ..)) _))
  · exact Submodule.mem_sup_right (hZ.2 _ (((pow_dvd_pow_of_dvd_of_le (dvd_neg.2 dvd_rfl) (by omega)).mul_right _).mul_left _) (small hom) j hj)

end GaussianVarieties.Transfer
