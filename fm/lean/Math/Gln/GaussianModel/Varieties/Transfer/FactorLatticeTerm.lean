import Gln.GaussianModel.Varieties.Transfer.SubspaceMatrices
import Gln.GaussianModel.Varieties.Transfer.Product
import Gln.GaussianModel.Varieties.Germ.BoundedSections
noncomputable section
namespace GaussianVarieties.Transfer
open MvPolynomial Module Filter Topology
variable {𝒪 K σ I J : Type} [CommRing 𝒪] [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [CharZero K] {X : Factor}

variable (𝒪 K X) in
def Good : Prop := ∃ S : Setup 𝒪 K X.Var (Fin X.c), S.I = ideal K X.eqs

theorem regular_ideal {s : Set (MvPolynomial σ ℤ)} {h : MvPolynomial σ ℤ} (r : h.map (Int.castRingHom ℚ) ∈ regular (ideal ℚ s)) : h.map (Int.castRingHom K) ∈ regular (ideal K s) := by
  simpa only [map_int, map_ideal] using regular_map (K' := K) r

theorem X_mem_regular (j) : .X j ∈ regular (ideal K X.eqs) := by simpa using regular_ideal (K := K) (h := .X j) (by rw [map_X]; exact X.regular j)

variable (X) in
theorem exists_good : ∃ D : ℕ, D ≠ 0 ∧ ∀ (𝒪 K : Type) [CommRing 𝒪] [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [CharZero K], IsUnit (D : 𝒪) → Good 𝒪 K X := by
  obtain ⟨ν, h, ch, ⟨r, hom⟩, reg⟩ := exists_chart X.finite X.smooth (X.regular 0)
  choose D ne pure using fun h => exists_pure (insert h X.eqs)
  refine ⟨(D h * D (.X 0)).natAbs, by simp [ne], fun 𝒪 K _ _ _ _ _ u => ?_⟩
  replace u := isUnit_of_dvd_unit (by simpa using Int.cast_dvd_cast (α := 𝒪) _ _ (Int.dvd_natAbs_self (a := D h * D (.X 0))) : (D h * D (.X 0) : 𝒪) ∣ _) u
  have prim {h : MvPolynomial _ ℤ} (u : IsUnit (D h : 𝒪)) (r : h.map (Int.castRingHom K) ∈ regular (ideal K X.eqs)) : h.map (Int.castRingHom 𝒪) ∈ primitive 𝒪 (ideal K X.eqs) := by
    refine ⟨by rwa [map_int], fun y a m => ?_⟩
    have := pure h 𝒪 K u y
    simp only [ideal, Set.image_insert_eq, Ideal.mem_span_insert] at this
    obtain ⟨b, z, k, rfl⟩ := this ⟨a, _, m, by simp [mul_comm]⟩
    exact ⟨b, r _ (by convert sub_mem m (map_mem_ideal (algebraMap 𝒪 K) k) using 1; simp; ring)⟩
  obtain ⟨s, e⟩ := (X.finite.image (MvPolynomial.map (Int.castRingHom K))).exists_finset_coe
  have eq : Ideal.span s = ideal K X.eqs := congrArg _ e
  exact ⟨⟨s, fun _ m => (e.le m).elim fun f ⟨m, e⟩ => e ▸ (X.homogeneous m).imp fun _ h => h.map _, ν, 0, _, r, hom.map (Int.castRingHom 𝒪),
    ⟨_, by rw [eq, Ideal.map_span]; exact map_ideal _, chart_map _ ch⟩, eq ▸ prim (isUnit_of_mul_isUnit_left u) (regular_ideal reg),
    eq ▸ by simpa using prim (isUnit_of_mul_isUnit_right u) (by simpa using X_mem_regular 0)⟩, eq⟩

theorem good_field : Good K K X := (exists_good X).elim fun _ h => h.2 K K (by simp [h.1])

variable (σ) in
def degrees (g : ℤ) : Set (σ →₀ ℕ) := {m | (m.degree : ℕ) = g}

theorem finite_degrees [Finite σ] (g) : (degrees σ g).Finite := (Finsupp.finite_of_degree_le g.toNat).subset (by rintro _ rfl; simp)

theorem degrees_nat (g : ℕ) : degrees σ g = {m | m.degree = g} := by simp [degrees]

theorem Presents.hilb [Fintype σ] {Ω : Type} [Fintype Ω] {e : 𝒪 →+* K} {g : ℕ} {N} {q : J → Matrix Ω Ω 𝒪} (h : Presents e (degrees σ g) N q) (j) : ((q j).map e).rank = hilb (N j) g := by
  rw [h.rank, Transfer.hilb, homogeneousSubmodule_eq_finsupp_supported, degrees_nat]; rfl

set_option backward.isDefEq.respectTransparency false in
variable (K X) in
theorem exists_volume [Algebra K Qbar] : ∃ Λ, Tendsto (fun e => hilb (ideal K X.eqs) e / (e : ℝ) ^ X.d) atTop (𝓝 Λ) := by
  have := X.smooth.homog Qbar
  let Y := (RamanujanBound.Variety.space Qbar X.Var).cut (GaussianCohomology.Weil.ideal Qbar (MvPolynomial.map (Int.castRingHom ℚ) '' X.eqs))
  obtain ⟨P, l, e⟩ := (show Y.Coherent Y.O from .of_finite).exists_polynomial (fun x _ => (X.smooth.smooth Qbar (Fintype.card_fin _)).2.dim_le x) 0 (1 : ℤ)
  refine ⟨_, (tendsto_finsetSum (.range (X.d + 1)) fun k _ => ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (X.d - k)).const_mul (P.coeff k : ℝ)).congr' ?_⟩
  filter_upwards [((RamanujanBound.Variety.ordinary_space Qbar X.Var).polarises.cut _).eventually_good Y.O 0, eventually_gt_atTop 0] with n g pos
  have : hilb (ideal K X.eqs) n = finrank Qbar (Y.deg (n • (1 : ℤ))) := by
    obtain ⟨_, q, h⟩ := exists_presents_self K (fun _ : Unit => ideal K X.eqs) (finite_degrees n)
    rw [← h.hilb (), rank_map, ← rank_map (algebraMap K Qbar), ← rank_map (.id Qbar), (h.map (e' := .id _) (algebraMap K Qbar) (algebraMap K Qbar) rfl).hilb (), map_ideal,
      ← map_ideal (algebraMap ℚ Qbar), ideal, Ideal.map_span, hilb]
    rw [show homogeneousSubmodule X.Var Qbar n = (RamanujanBound.Variety.space Qbar X.Var).deg (n • (1 : ℤ)) from Submodule.ext fun _ => forall₂_congr fun _ _ => by
      simp [Finsupp.weight_apply, Finsupp.sum, ← Nat.cast_inj (R := ℤ)]]
    rfl
  have eq := e n
  rw [natCast_zsmul, g.euler, zero_add, Int.cast_natCast n] at eq
  rw [show (hilb (ideal K X.eqs) n : ℝ) = (P.eval (n : ℚ) : ℚ) by rw [← eq, this]; rfl, P.eval_eq_sum_range' (Nat.lt_succ_of_le l)]
  push_cast; rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun k m => by rw [inv_pow_sub₀ (by positivity) (Finset.mem_range_succ_iff.1 m)]; ring

def gen (s : Set (MvPolynomial σ Qbar)) : Ideal (MvPolynomial σ Qbar) := .span {f ∈ s | ∃ n, IsHomogeneous f n}

def exps (m : X.Mark) (n : Fin m.length → ℕ) : Ideal (MvPolynomial X.Var Qbar) := sat ((∏ t, gen (m.get t).1 ^ n t) ⊔ ideal Qbar X.eqs)

def Tends (m : X.Mark) (l : Filter I) (u : I → ℝ) (n : I → Fin m.length → ℕ) : Prop :=
  ∀ t, if 0 < (m.get t).2 then Tendsto (fun i => n i t / u i) l (𝓝 (m.get t).2) else ∀ i, n i t = 0

variable [Algebra K Qbar]

variable (K) in
def Over (m : X.Mark) : Prop := ∀ t, ∃ P : Finset (MvPolynomial X.Var K), (∀ f ∈ P, f ∈ forms _ K) ∧
  (Ideal.span (P : Set _)).map (MvPolynomial.map (algebraMap K Qbar)) = gen (m.get t).1

variable [IsDedekindDomain 𝒪] {m : J → X.Mark}

variable (𝒪 K) in
abbrev toBar : 𝒪 →+* Qbar := (algebraMap K Qbar).comp (algebraMap 𝒪 K)

theorem Presents.exps {P : ∀ j, Fin (m j).length → Finset (MvPolynomial X.Var K)} {n : ∀ j, _ → ℕ} {M c} {q : J → Matrix (Fin c) (Fin c) 𝒪}
    (h : Presents (algebraMap 𝒪 K) M (fun j => sat (power (P j) (n j) ⊔ ideal K X.eqs)) q)
    (e : ∀ j t, (Ideal.span (P j t : Set _)).map (MvPolynomial.map (algebraMap K Qbar)) = gen ((m j).get t).1) : Presents (toBar 𝒪 K) M (fun j => exps (m j) (n j)) q := by
  convert h.map (e' := toBar 𝒪 K) (.id _) (algebraMap K Qbar) rfl with j
  swap; rfl
  rw [map_sat, Ideal.map_sup, map_ideal, power, ← Ideal.mapHom_apply, map_prod]; simp [Transfer.exps, Ideal.map_pow, e]

theorem eventually_ceil {l : Filter I} {u : I → ℝ} {n : I → ℕ} {c δ : ℝ} (hu : Tendsto u l atTop) (t : Tendsto (fun i => n i / u i) l (𝓝 c)) (pos : 0 < δ) :
    ∀ᶠ i in l, n i ∈ Set.Icc ⌈(c - δ) * u i⌉₊ ⌈(c + δ) * u i⌉₊ := by
  filter_upwards [hu.eventually_gt_atTop 0, t.eventually_const_le (sub_lt_self c pos), t.eventually_lt_const (lt_add_of_pos_right c pos)] with i p a b
  exact ⟨Nat.ceil_le.2 ((le_div_iff₀ p).1 a), (Nat.lt_ceil.2 ((div_lt_iff₀ p).1 b)).le⟩

theorem Good.exists_near [Fintype J] (good : Good 𝒪 K X) (defined : ∀ j, Over K (m j)) {a : ℝ} (ha : 0 < a) : ∀ᶠ s in atTop, ∀ θ > 0, θ ≤ 1 → ∀ᶠ b : ℝ in atTop, ∃ κ > 0,
    ∃ T : Option J → Term (Spare X.Var × 𝒪 × ℝ), ∀ {I : Type} {l : Filter I} {u : I → ℝ} {w : I → ℕ} {g : I → ℤ} {n : ∀ j, I → _}, Tendsto u l atTop →
      Tendsto (fun i => w i / u i) l (𝓝 b) → Tendsto (fun i => g i / u i) l (𝓝 a) → (∀ j, Tends (m j) l u (n j)) →
      ∃ (e : Option J → ∀ i, Matrix (Spare X.Var → Fin (w i)) (Spare X.Var → Fin (w i)) 𝒪) (V c : I → ℕ) (q : ∀ i, J → Matrix (Fin (c i)) (Fin (c i)) 𝒪),
        (∀ j i, LinearMap.IsProj ((T j).eval fun s => ((Line.jet (fun _ => w i) s).map (algebraMap 𝒪 K)).vecMulLinear) ((e j i).map (algebraMap 𝒪 K)).vecMulLinear) ∧
        (∀ i, Presents (toBar 𝒪 K) (degrees _ (g i)) (fun j => exps (m j) (n j i)) (q i)) ∧
        Tendsto (fun i => V i * u i ^ X.d / Fintype.card (Spare X.Var → Fin (w i))) l (𝓝 κ) ∧
        ∀ᶠ i in l, Near (θ * (V i * u i ^ X.d)) (s * (V i * u i ^ X.d)) (fun j => e none i * (1 - e (some j) i)) (copies (Fin (V i)) (q i)) := by
  obtain ⟨S, eq⟩ := good
  obtain ⟨Λ, lim⟩ := exists_volume K X
  choose P hP map using defined
  filter_upwards [eventually_gt_atTop (Λ * a ^ X.d + 2)] with s hs θ hθ le
  obtain ⟨δ, hδ, κ, hκ, T, M, V, mT, mM, vol, fits⟩ := S.exists_shell (fun j (t : {t // 0 < ((m j).get t).2}) => hP j t) (fun _ t => t.2) ha (eq ▸ lim) (ε := θ / 4) (by positivity)
  filter_upwards [mT.exists_term, eventually_all.2 fun j => (mM j).exists_term, eventually_gt_atTop 0] with b ⟨t, hT⟩ hM hb
  choose t' hM using hM
  refine ⟨κ / b ^ (X.c + 3 + X.d), by positivity, (·.elim t t'), fun {I l u w g n} hu hw hg hn => ?_⟩
  choose e he using fun (j : Option J) i => exists_proj 𝒪 ((j.elim t t').eval fun s => ((Line.jet (fun _ => w i) s).map (algebraMap 𝒪 K)).vecMulLinear)
  choose c q hq using fun i => exists_presents_self 𝒪 (fun j => sat (power (P j) (n j i) ⊔ ideal K X.eqs)) (finite_degrees (g i))
  have big : Tendsto (fun i => w i / b) l atTop := (hu.num hb hw).atTop_div_const hb
  have pos := (hu.eventually_gt_atTop 0).and (big.eventually_gt_atTop 0)
  have one : Tendsto (fun i => u i / (w i / b)) l (𝓝 1) := by simpa [hb.ne', div_right_comm _ (u _)] using (hw.div_const b).inv₀ (by positivity)
  have change {x : I → ℝ} {c} (t : Tendsto (fun i => x i / u i) l (𝓝 c)) : Tendsto (fun i => x i / (w i / b)) l (𝓝 c) :=
    mul_one c ▸ (t.mul one).congr' (pos.mono fun i h => div_mul_div_cancel₀ h.1.ne')
  have nat : ∀ᶠ i in l, ((g i).toNat : ℤ) = g i := by
    filter_upwards [pos, hg.eventually_const_lt ha] with i p h using Int.toNat_of_nonneg (Int.cast_pos.1 ((div_pos_iff_of_pos_right p.1).1 h)).le
  replace hg : Tendsto (fun i => (g i).toNat / u i) l (𝓝 a) := hg.congr' (nat.mono fun i h => by dsimp only; rw [← Int.cast_natCast, h])
  refine ⟨e, fun i => V (w i / b), c, q, he, fun i => (hq i).exps map, ?_, ?_⟩
  · convert ((vol.comp big).mul (one.pow X.d)).div_const (b ^ (X.c + 3 + X.d)) using 2 <;> simp [div_pow]
    field_simp; ring
  have many := ((tendsto_pow_atTop (by simp)).num hκ vol).comp big
  have deg := tendsto_natCast_atTop_iff.1 (hu.num ha hg)
  filter_upwards [big.eventually fits, pos, nat, eventually_ceil big (change hg) hδ, eventually_all.2 fun j => eventually_all.2 fun t : {t // 0 < ((m j).get t).2} =>
    eventually_ceil big (change ((ite_eq_left t.2).mp (hn j t))) hδ, (one.pow X.d).eventually_const_le (u := 7 / 8) (by norm_num), many.eventually_ge_atTop (7 / θ),
    hu.eventually_ge_atTop 1, deg.eventually_gt_atTop 0, ((lim.comp deg).mul (hg.pow X.d)).eventually_le_const (lt_sub_iff_add_lt.2 hs)] with i fits ⟨p, p'⟩ nat hg hn' l₁ l₂ l₃ l₄ l₅
  have pres := hq i
  rw [← nat] at pres
  replace l₃ := one_le_pow₀ (n := X.d) l₃
  have small (j) : Small ((s - 1) * (V (w i / b) * u i ^ X.d)) (copies (Fin (V (w i / b))) (q i) j) := (Small.card.kronecker (small_rank K _)).mono (by
    rw [Function.comp, div_pow, div_mul_div_cancel₀ (by positivity), div_le_iff₀ (by positivity)] at l₅
    rw [pres.hilb, Fintype.card_fin, mul_left_comm]; gcongr
    grw [hilb_anti (le_sup_right.trans le_sat)]; linarith only [l₅, l₃])
  have err : 3 * (V (w i / b) * (θ / 4 * (w i / b) ^ X.d)) + 1 ≤ θ * (V (w i / b) * u i ^ X.d) := by
    rw [div_pow, le_div_iff₀ (by positivity)] at l₁
    rw [div_le_iff₀ hθ] at l₂
    have : 0 ≤ V (w i / b) * θ := by positivity
    linarith only [mul_le_mul_of_nonneg_left l₁ this, show 7 ≤ V (w i / b) * θ from l₂, mul_le_mul_of_nonneg_left l₃ this]
  have inj := poly_injective (B := K) (cube_injective (L := Spare X.Var) (w := w i))
  obtain ⟨x, y⟩ := (fits _ hg _ hn').near (by positivity) (μ := cube (w i)) (e := e none i) (m := fun j => e j i) (q := q i) ((hT _).ge.trans (LinearMap.map_le_range.trans (range_poly _).le))
    (by rw [← hT, Submodule.comap_map_eq_of_injective inj]; exact he none i) (fun j => by rw [← hM, Submodule.comap_map_eq_of_injective inj]; exact he j i) (by
      rw [← degrees_nat, eq]
      convert pres using 4 with j
      exact Fintype.prod_of_injective _ Subtype.val_injective _ _ (fun t h => by rw [(ite_eq_right (by simpa using h)).mp (hn j t), pow_zero]) fun _ => rfl)
  have : 0 ≤ V (w i / b) * u i ^ X.d := by positivity
  exact ⟨x.mono err, y.mono err, fun j => ((x.mono err).small (small j)).mono (by nlinarith only [this, le]), fun j => (small j).mono (by linarith only [this])⟩

end GaussianVarieties.Transfer
