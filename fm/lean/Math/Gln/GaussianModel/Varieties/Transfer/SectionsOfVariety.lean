import Gln.GaussianModel.Varieties.Transfer.Hilbert
import Gln.GaussianModel.Varieties.Transfer.AffineMarks
import Gln.GaussianModel.Varieties.Transfer.IntegralChart
noncomputable section
namespace GaussianVarieties.Transfer
open MvPolynomial Module Filter Topology Set
variable {𝒪 K σ τ ι J L : Type} [CommRing 𝒪] [Field K] [Algebra 𝒪 K] [Fintype σ] [Fintype τ] [DecidableEq τ] [Fintype ι]

local notation "up" => MvPolynomial.map (algebraMap 𝒪 K)

variable (𝒪) in
def primitive (I : Ideal (MvPolynomial σ K)) : Submonoid (MvPolynomial σ 𝒪) where
  carrier := {h | up h ∈ regular I ∧ ∀ y a, up y - up h * a ∈ I → ∃ b, up b - a ∈ I}
  one_mem' := ⟨by simp, fun y _ m => ⟨y, by simpa using m⟩⟩
  mul_mem' x y := ⟨by simpa using mul_mem x.1 y.1, fun z a m => (x.2 z _ (by rwa [map_mul, mul_assoc] at m)).elim fun b => y.2 b a⟩

variable (𝒪 K σ τ) in
structure Setup where
  eqs : Finset (MvPolynomial σ K)
  forms : ∀ f ∈ eqs, f ∈ forms σ K
  ν : τ → σ → ℤ
  j₀ : σ
  h : MvPolynomial σ 𝒪
  r : ℕ
  hom : h.IsHomogeneous r
  chart : ∃ I : Ideal _, I.map up = .span eqs ∧ h ∈ chart ν I
  prim : h ∈ primitive 𝒪 (.span (eqs : Set (MvPolynomial σ K)))
  coord : X j₀ ∈ primitive 𝒪 (.span (eqs : Set (MvPolynomial σ K)))

variable (𝒪) in
inductive Fits (T : Submodule K (MvPolynomial L K)) (M : J → Submodule K (MvPolynomial L K)) (N : J → Ideal (MvPolynomial σ K)) (g n : ℕ) (Δ : ℝ) : Prop
  | mk {V : Type} [Fintype V] [DecidableEq V] (Ψ : V → MvPolynomial L K →ₗ[K] MvPolynomial σ K) (card : Fintype.card V = n)
    (int : ∀ v G, ∃ y, IsHomogeneous y g ∧ Ψ v (up G) = up y) (le : ∀ j, M j ≤ T) (maps : ∀ j v, ∀ G ∈ M j, Ψ v G ∈ N j)
    (dim : ∀ j, (finrank K (T.map (M j).mkQ) : ℝ) ≤ n * (hilb (N j) g + Δ))
    (onto : ∀ v, ∃ Y : Ideal (MvPolynomial σ K), hilb Y g ≤ Δ ∧ ∀ y, (up y).IsHomogeneous g → up y ∈ Y →
      ∃ G, up G ∈ T ∧ ∀ v' j, Ψ v' (up G) - (if v' = v then up y else 0) ∈ N j)

variable (τ) in
theorem tendsto_jets : ∃ κ > 0, Tendsto (fun k => (jets τ k).card / (k : ℝ) ^ Fintype.card τ) atTop (𝓝 κ) := by
  have (k : ℕ) : (jets τ (k + 1)).card = (k + Fintype.card τ).choose (Fintype.card τ) := by
    rw [← Nat.sum_range_multichoose, Finset.card_eq_sum_card_fiberwise (f := Finsupp.degree) (t := .range (k + 1)) fun _ => by simp]
    refine Finset.sum_congr rfl fun i m => Eq.trans ?_ (Finset.card_finsuppAntidiag_nat_eq_multichoose _)
    congr; ext; simp_all [Finsupp.degree_eq_sum]
  refine ⟨(∏ _ ∈ .range (Fintype.card τ), (1 + 0)) / (Fintype.card τ).factorial, by positivity, (tendsto_add_atTop_iff_nat 1).1 ?_⟩
  refine ((tendsto_finsetProd _ fun (i : ℕ) _ => ((tendsto_const_div_atTop_nhds_zero_nat (i : ℝ)).comp (tendsto_add_atTop_nat 1)).const_add 1).div_const _).congr fun k => ?_
  simp only [this, Function.comp, one_add_div (Nat.cast_ne_zero (R := ℝ).2 k.succ_ne_zero), Finset.prod_div_distrib]
  simp only [← Nat.cast_add, ← Nat.cast_prod, ← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose]
  simp; field_simp

theorem Rate.comp {f : ℕ → ℝ} {d : ℕ} {κ c : ℝ} (h : Tendsto (fun k => f k / k ^ d) atTop (𝓝 κ)) (pos : 0 < c) :
    Tendsto (fun u => f ⌈c * u⌉₊ / u ^ d) atTop (𝓝 (κ * c ^ d)) :=
  ((h.comp (tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop pos))).mul (Tendsto.pow (Rate.ceil pos.le) d)).congr' <|
    (eventually_gt_atTop 0).mono fun u p => by simp [div_pow]; field_simp

theorem finrank_shell {T B M : Submodule K (MvPolynomial (Spare σ) K)} {t b e k} {x : ℝ} (hB : spread t (ball K σ b) ≤ B) (hT : T ≤ spread t (ball K σ e)) (l : e ≤ b + k)
    (h : ∀ i < t, ∀ j < t, ∀ e < k, finrank K ((homogeneousSubmodule σ K (b + e)).map (M.mkQ ∘ₗ embed i j)) ≤ x) :
    finrank K (T.map (T ⊓ (B ⊔ M)).mkQ) ≤ t * (t * k) * x := by
  let W (v : Fin t × Fin t × Fin k) := (homogeneousSubmodule σ K (b + v.2.2)).map (M.mkQ ∘ₗ embed v.1 v.2.1)
  have : Module.Finite K (spread t (ball K σ e)) := by unfold spread ball; infer_instance
  have := Submodule.finiteDimensional_of_le hT
  let s := Submodule.factor (le_sup_right (a := B)) ∘ₗ LinearMap.lsum K _ K fun v => (W v).subtype
  have le : spread t (ball K σ e) ≤ s.range.comap (B ⊔ M).mkQ := spread_ball_le fun i hi j hj ⟨n, _⟩ g m => by
    obtain lt | ge := lt_or_ge n b
    · exact (B ⊔ M).le_comap_mkQ s.range (Submodule.mem_sup_left (spread_le.1 hB i hi j hj g (Submodule.mem_iSup_of_mem ⟨n, lt⟩ m)))
    obtain ⟨n, rfl⟩ := exists_add_of_le ge
    exact ⟨Pi.single (⟨i, hi⟩, ⟨j, hj⟩, ⟨n, by omega⟩) ⟨_, g, m, rfl⟩, by rw [LinearMap.comp_apply, LinearMap.lsum_piSingle]; rfl⟩
  grw [finrank_map_le (W := s.range) (B ⊔ M).mkQ fun v m => ⟨le (hT m), by simp [m]⟩, s.finrank_range_le, finrank_pi_fintype, Nat.cast_sum,
    Finset.sum_le_sum fun v _ => h _ v.1.2 _ v.2.1.2 _ v.2.2.2]
  simp

namespace Setup
variable (S : Setup 𝒪 K σ τ) [CharZero K] {g i j e : ℕ} {κ : τ →₀ ℕ}

abbrev I : Ideal (MvPolynomial σ K) := .span S.eqs

def expand (g i j e : ℕ) (κ : τ →₀ ℕ) : MvPolynomial (Spare σ) K →ₗ[K] MvPolynomial σ K :=
  .mulLeft K (X S.j₀ ^ (g - e)) ∘ₗ jet S.ν S.j₀ κ ∘ₗ homogeneousComponent e ∘ₗ part i j

theorem component_map (f : MvPolynomial σ 𝒪) : homogeneousComponent e (up f) = up (homogeneousComponent e f) := by
  ext; simp [coeff_homogeneousComponent, coeff_map, apply_ite (algebraMap 𝒪 K)]

theorem expand_int (l : e ≤ g) (G) : ∃ y, IsHomogeneous y g ∧ S.expand g i j e κ (up G) = up y := by
  have : spare (up G) = (spare G).map (Polynomial.mapRingHom up) := by
    induction G using MvPolynomial.induction_on with
    | C => simp [spare]
    | add => simp [*]
    | mul_X _ l ih => simp only [map_mul, Polynomial.map_mul, ih]; rcases l with _ | _ | _ <;> simp [spare]
  exact ⟨X S.j₀ ^ (g - e) * jet S.ν S.j₀ κ (homogeneousComponent e (part i j G)),
    by simpa only [Nat.sub_add_cancel l] using (isHomogeneous_X_pow S.j₀ (g - e)).mul (jet_homogeneous (homogeneousComponent_isHomogeneous e (part i j G))), by simp [expand, part, this, component_map, jet_map]⟩

theorem expand_onto {k e'} (l : e ≤ g) (l' : κ.degree + S.r * (8 * k) + e' = e) : ∃ Y : Ideal (MvPolynomial σ K), hilb Y g + hilb S.I e' ≤ hilb S.I g ∧
    ∀ y, (up y).IsHomogeneous g → up y ∈ Y → ∃ G : MvPolynomial σ 𝒪, G.IsHomogeneous e ∧ ∀ i' j' e' κ', κ'.degree < k →
      S.expand g i' j' e' κ' (embed i j (up G)) - (if i' = i ∧ j' = j ∧ e' = e ∧ κ' = κ then up y else 0) ∈ S.I := by
  refine ⟨S.I ⊔ .span {up (X S.j₀ ^ (g - e + κ.degree) * S.h ^ (8 * k))}, ?_, fun y hy m => ?_⟩
  · have := hilb_shift (I := S.I) le_top le_sup_left (((isHomogeneous_X_pow S.j₀ (g - e + κ.degree)).mul (S.hom.pow (8 * k))).map (algebraMap 𝒪 K))
      (fun a _ => ⟨Ideal.mem_sup_right (Ideal.mem_span_singleton.2 (dvd_mul_right ..)), (mul_mem (pow_mem S.coord _) (pow_mem S.prim _)).1 a⟩) e'
    rwa [show g - e + κ.degree + S.r * (8 * k) + e' = g by omega, show hilb (⊤ : Ideal (MvPolynomial σ K)) e' = 0 from Submodule.finrank_eq_zero.2 (LinearMap.le_ker_iff_map.1 (le_top.trans (Submodule.ker_mkQ _).ge)), zero_add] at this
  obtain ⟨x, hx, _, d, eq⟩ := Submodule.mem_sup.1 m
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 d
  obtain ⟨b, hb⟩ := (mul_mem (pow_mem S.coord _) (pow_mem S.prim _)).2 y a (eq_sub_of_add_eq eq ▸ hx)
  obtain ⟨I, hI, ch⟩ := S.chart
  obtain ⟨G, hG, -⟩ := exists_lift ch k κ b
  generalize S.h ^ (3 * k) * G = G at hG
  refine ⟨homogeneousComponent e G, homogeneousComponent_isHomogeneous .., fun i' j' e' κ' lt => ?_⟩
  by_cases n : (i' = i ∧ j' = j) ∧ e' = e
  swap
  · rw [ite_eq_right (by tauto)]
    by_cases a : i' = i ∧ j' = j
    · simp [expand, part_embed, a, homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous e G).map (algebraMap 𝒪 K)), not_and.1 n a]
    · simp [expand, part_embed, a]
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := n
  have : X S.j₀ ^ (g - e') * jet S.ν S.j₀ κ' (up G) - (if κ' = κ then up y else 0) ∈ S.I := by
    have := S.I.mul_mem_left (X S.j₀ ^ (g - e' + κ'.degree)) (hI.le (Ideal.mem_map_of_mem _ (mem_jetIdeal.1 hG κ' lt)))
    rw [jet_map, jet_apply]
    split_ifs with q
    · convert sub_mem (add_mem this (S.I.mul_mem_left (up (X S.j₀ ^ (g - e' + κ.degree) * S.h ^ (8 * k))) hb)) hx using 1; simp [q, ← eq]; ring
    · simpa [Ne.symm q, pow_add, mul_assoc] using this
  convert component_mem S.forms this (g - e' + e') using 1
  rw [map_sub, component_mul (isHomogeneous_X_pow ..), Nat.sub_add_cancel l]
  simp [expand, part_embed, ← component_map, jet_component, apply_ite (homogeneousComponent g), homogeneousComponent_eq_self hy,
    homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous ..)]

theorem expand_mem {J : ι → Finset (MvPolynomial σ K)} (hJ : ∀ i, ∀ f ∈ J i, f ∈ Transfer.forms σ K) {n k G} (m : part i j G ∈ thick S.ν k (sat (power J n ⊔ S.I)))
    (l : κ.degree < k) : S.expand g i j e κ G ∈ sat (power J n ⊔ S.I) := by
  have : jet S.ν S.j₀ κ (part i j G) ∈ sat (power J n ⊔ S.I) := by rw [jet_apply]; exact Ideal.mul_mem_left _ _ ((mem_thick _).1 m κ l)
  simp only [expand, LinearMap.comp_apply, LinearMap.mulLeft_apply, jet_component]
  rw [← pow_one S.I] at this ⊢
  exact Ideal.mul_mem_left _ _ (mem_sat.2 fun x => (mem_sat.1 this x).imp fun k m => mul_component_mem hJ S.forms ⟨_, isHomogeneous_X_pow x k⟩ m e)

theorem expand_ball {t b} (l : b ≤ e) : spread t (ball K σ b) ≤ (S.expand g i j e κ).ker := spread_ball_le fun _ _ _ _ e' f hf => by
  simp [expand, part_embed, apply_ite (homogeneousComponent _), homogeneousComponent_of_mem hf, (e'.2.trans_le l).ne']

variable [DecidableEq σ] [IsFractionRing 𝒪 K] {a ρ : ℝ}

theorem small {c : ℝ} (pos : 0 < c) (C : ℝ) : ∀ᶠ δ in 𝓝[>] 0, C * δ < c :=
  nhdsWithin_le_nhds (((continuous_const_mul C).tendsto 0).eventually_lt_const (by simpa))

theorem exists_mark {J : ι → Finset (MvPolynomial σ K)} (hJ : ∀ i, ∀ f ∈ J i, f ∈ Transfer.forms σ K) {c : ι → ℝ} (pos : ∀ i, 0 < c i) (hρ : 0 < ρ) (ha : ρ < a) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ ζ > 0, 4 * ζ < δ → ∀ᶠ η in 𝓝[>] 0, ∃ M, Made 𝒪 M ∧ ∀ᶠ u : ℝ in atTop, ∀ n : ι → ℕ, (∀ i, n i ∈ Icc ⌈(c i - δ) * u⌉₊ ⌈(c i + δ) * u⌉₊) →
      (∀ G ∈ M u, ∀ i j, part i j G ∈ thick S.ν ⌈δ * u⌉₊ (sat (power J n ⊔ S.I))) ∧
      ∀ i < ⌈η * u⌉₊, ∀ j < ⌈η * u⌉₊, ∀ e ∈ Icc ⌈(a - 4 * δ) * u⌉₊ ⌈(a - δ) * u⌉₊, (finrank K ((homogeneousSubmodule σ K e).map ((M u).mkQ ∘ₗ embed i j)) : ℝ) ≤
        (jets τ ⌈(δ + 4 * ζ) * u⌉₊).card * (hilb (sat (power J n ⊔ S.I)) e + hilb S.I e - hilb S.I ⌈(a - ρ) * u⌉₊) := by
  have ch : up S.h ∈ Transfer.chart S.ν S.I := S.chart.elim fun _ h => by rw [I, ← h.1]; exact chart_map _ h.2
  have reg : X S.j₀ ∈ regular S.I := by simpa using S.coord.1
  obtain ⟨C, b, n₀, count⟩ := exists_count hJ S.forms rfl reg ch (S.hom.map _) S.prim.1
  filter_upwards [eventually_mem_nhdsWithin, eventually_all.2 fun i => small (pos i) 1, small hρ (2 * C + 4)] with δ (hδ : 0 < δ) hc hC ζ hζ lt
  have hc (i) : 0 < c i - δ := by linarith [hc i]
  have p (i) (t : ℝ) (_ : 0 ≤ t) : 0 ≤ c i + t := by linarith [pos i]
  have : 0 ≤ C * δ := by positivity
  filter_upwards [exists_colon 𝒪 hJ S.forms (c := (c · + 3 * δ)) (c' := (c · + 4 * δ)) (fun i => p i _ (by positivity)) (fun _ => by linarith) hδ.le
    (d' := δ + 4 * ζ) (by linarith), exists_colon 𝒪 (J := fun _ : Unit => ∅) (by simp) S.forms (fun _ => zero_le_one) (fun _ => one_lt_two) hδ.le
    (d' := δ + 4 * ζ) (by linarith)] with η hY hZ
  have k' := Rate.ceil (c := δ + 4 * ζ) (by positivity)
  obtain ⟨B, hB, ha', big⟩ := ((eventually_gt_atTop 0).and ((eventually_gt_atTop a).and
    (eventually_gt_atTop (b * ∑ i, (c i + δ + (7 : ℕ) * (δ + 4 * ζ)) + (3 : ℕ) * (δ + 4 * ζ))))).exists
  choose Y mY hY using fun l => hY (X l) ⟨_, isHomogeneous_X ..⟩ B hB
  obtain ⟨Z, mZ, hZ⟩ := hZ (up S.h) ⟨_, S.hom.map _⟩ B hB
  have : Nonempty σ := ⟨S.j₀⟩
  refine ⟨_, mZ.sup (.iInf mY), ?_⟩
  filter_upwards [eventually_all.2 hY, hZ, eventually_gt_atTop 0,
    (((Rate.sum fun i => (Rate.ceil (p i _ hδ.le)).add (k'.mul 7)).mul b).add (k'.mul 3)).lt (.ceil hB.le) big,
    eventually_all.2 fun i => (Rate.const (n₀ i)).lt (.ceil (hc i).le) (hc i),
    eventually_all.2 fun i => ((Rate.ceil (p i _ hδ.le)).add (.ceil hδ.le)).lt (.ceil (p i (3 * δ) (by positivity))) (by linarith),
    eventually_all.2 fun i => (Rate.ceil (p i (4 * δ) (by positivity))).lt ((Rate.ceil (hc i).le).add (k'.mul 6)) (by push_cast; linarith),
    show ∀ᶠ u in atTop, ⌈(a - δ) * u⌉₊ < ⌈B * u⌉₊ by rates; linarith,
    show ∀ᶠ u in atTop, C * ⌈(δ + 4 * ζ) * u⌉₊ + ⌈(a - ρ) * u⌉₊ < ⌈(a - 4 * δ) * u⌉₊ by rates; linarith [mul_le_mul_of_nonneg_left lt.le C.cast_nonneg]] with u hY hZ hu l₁ l₂ l₃ l₄ l₅ l₆ n hn
  refine ⟨fun G m i j => ?_, fun i hi j hj e he => ?_⟩
  · obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add]
    refine add_mem ((mem_thick _).2 fun κ l => le_sat (Ideal.mem_sup_right ?_)) ((mem_thick _).2 fun κ l => Ideal.mem_iInf.2 fun x => ?_)
    · exact (mem_away.1 ((mem_thick _).1 (away_thick S.ν (away_mono (sup_le (by simp [power, Ideal.bot_pow, hu]) (pow_le_thick _ le_rfl))
        (hZ.1 z hz i j))) κ l)).elim fun k => pow_mem S.prim.1 k _
    · exact (mem_thick _).1 (away_thick S.ν (away_mono (sup_le ((power_anti fun i => by grw [(hn i).2]; exact (l₃ i).le).trans (power_le_thick _ le_sup_left))
        (pow_le_thick _ le_sup_right)) ((hY x).1 y ((Submodule.mem_iInf _).1 hy x) i j))) κ l
  obtain ⟨e, rfl⟩ := exists_add_of_le (le_self_add.trans (l₆.le.trans he.1))
  refine (count n (fun i => (l₂ i).le.trans (hn i).1) _ e ⌈B * u⌉₊ (l₁.le.trans' (by gcongr with i; exact (hn i).2)) _ fun g hg h => ?_).trans ?_
  · refine (Submodule.Quotient.mk_eq_zero _).2 (h.elim (fun h => Submodule.mem_sup_left ?_) fun h => Submodule.mem_sup_right ((Submodule.mem_iInf _).2 fun x => ?_))
    · exact hZ.2 _ (he.2.trans_lt l₅) g hg (Ideal.mem_sup_right h) i hi j hj
    · exact (hY x).2 _ (he.2.trans_lt l₅) g hg (SetLike.le_def.1 (sup_le_sup_right (power_anti fun i => (l₄ i).le.trans (Nat.add_le_add_right (hn i).1 _)) _) (h x)) i hi j hj
  · grw [hilb_sat_mono (le_add_self : e ≤ C * ⌈(δ + 4 * ζ) * u⌉₊ + e), hilb_mono (fun g h => reg g (h _)) (show ⌈(a - ρ) * u⌉₊ ≤ e by linarith [he.1])]

set_option maxHeartbeats 600000 in
theorem exists_shell [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] {P : ∀ j, ι j → Finset (MvPolynomial σ K)} (hP : ∀ j i, ∀ f ∈ P j i, f ∈ Transfer.forms σ K)
    {c : ∀ j, ι j → ℝ} (pos : ∀ j i, 0 < c j i) (ha : 0 < a) {d : ℕ} {Λ ε : ℝ} (lim : Tendsto (fun e => hilb S.I e / (e : ℝ) ^ d) atTop (𝓝 Λ)) (hε : 0 < ε) :
    ∃ δ > 0, ∃ κ > 0, ∃ (T : ℝ → Submodule K (MvPolynomial (Spare σ) K)) (M : J → _) (V : ℝ → ℕ), Made 𝒪 T ∧ (∀ j, Made 𝒪 (M j)) ∧
      Tendsto (fun u => V u / u ^ (Fintype.card τ + 3)) atTop (𝓝 κ) ∧ ∀ᶠ u : ℝ in atTop, ∀ g ∈ Icc ⌈(a - δ) * u⌉₊ ⌈(a + δ) * u⌉₊, ∀ n : ∀ j, ι j → ℕ,
        (∀ j i, n j i ∈ Icc ⌈(c j i - δ) * u⌉₊ ⌈(c j i + δ) * u⌉₊) → Fits 𝒪 (T u) (M · u) (fun j => sat (power (P j) (n j) ⊔ S.I)) g (V u) (ε * u ^ d) := by
  have mono : Monotone (hilb S.I) := hilb_mono fun g h => S.coord.1 g (by simpa using h _)
  have near {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (l : f 0 < g 0) : ∀ᶠ x in 𝓝[>] 0, f x < g x :=
    nhdsWithin_le_nhds ((hf.tendsto 0).eventually_lt (hg.tendsto 0) l)
  obtain ⟨ρ, (hρ : 0 < ρ), lt, flat⟩ := (eventually_mem_nhdsWithin.and ((small ha 1).and
    (near (f := fun ρ => Λ * (a + ρ) ^ d - Λ * (a - ρ) ^ d) (g := fun _ => ε) (by fun_prop) (by fun_prop) (by simpa)))).exists
  rw [one_mul] at lt
  obtain ⟨δ, (hδ : 0 < δ), sm, mark⟩ := (eventually_mem_nhdsWithin.and ((small hρ (8 * S.r + 4)).and (eventually_all.2 fun j => S.exists_mark (hP j) (pos j) hρ lt))).exists
  obtain ⟨κ, hκ, vol⟩ := tendsto_jets τ
  let w (δ : ℝ) := δ * (κ * δ ^ Fintype.card τ)
  obtain ⟨ζ, (hζ : 0 < ζ), lζ, close⟩ := (eventually_mem_nhdsWithin.and ((small hδ 4).and (near (g := fun _ => w δ * ε)
    (f := fun ζ => (w (δ + 4 * ζ) - w δ) * (Λ * (a + ρ) ^ d) + w (δ + 4 * ζ) * (Λ * (a + ρ) ^ d - Λ * (a - ρ) ^ d)) (by fun_prop) (by fun_prop)
    (by simpa using mul_lt_mul_of_pos_left flat (show 0 < w δ by positivity))))).exists
  obtain ⟨η, (hη : 0 < η), mark⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun j => mark j ζ hζ lζ)).exists
  choose M mM hM using mark
  obtain ⟨T, mT, hT⟩ := exists_ball 𝒪 K σ η (c := a - 2 * δ + ζ) (c' := a - 2 * δ + 2 * ζ) (by linarith)
  obtain ⟨B, mB, hB⟩ := exists_ball 𝒪 K σ η (c := a - 3 * δ - ζ) (c' := a - 3 * δ) (by linarith)
  have tw {δ : ℝ} (p : 0 < δ) := Tendsto.mul (Rate.ceil p.le) (Rate.comp vol p)
  have tw' := tw (δ := δ + 4 * ζ) (by positivity)
  have top := Rate.comp lim (add_pos ha hρ)
  have gap := top.sub (Rate.comp lim (sub_pos.2 lt))
  refine ⟨δ, hδ, η * (η * w δ), by positivity, T, _, fun u => ⌈η * u⌉₊ * (⌈η * u⌉₊ * (⌈δ * u⌉₊ * (jets τ ⌈δ * u⌉₊).card)), mT, fun j => mT.inf (mB.sup (mM j)),
    (Tendsto.mul (Rate.ceil hη.le) (Tendsto.mul (Rate.ceil hη.le) (tw hδ))).congr fun u => by push_cast; ring, ?_⟩
  have : 0 ≤ S.r * δ := by positivity
  have e₁ := gap.eventually_le_const flat
  have e₂ := (((tw'.sub (tw hδ)).mul top).add (tw'.mul gap)).eventually_lt ((tw hδ).mul_const ε) close
  clear flat close tw' top gap vol lim
  filter_upwards [eventually_all.2 hM, hT, hB, eventually_gt_atTop 0, e₁, e₂,
    show ∀ᶠ u in atTop, ⌈(a - 3 * δ) * u⌉₊ + ⌈δ * u⌉₊ < ⌈(a - 2 * δ + ζ) * u⌉₊ by rates; linarith,
    show ∀ᶠ u in atTop, ⌈(a - 2 * δ + 2 * ζ) * u⌉₊ < ⌈(a - 3 * δ - ζ) * u⌉₊ + ⌈(δ + 4 * ζ) * u⌉₊ by rates; linarith,
    show ∀ᶠ u in atTop, ⌈(a - 3 * δ - ζ) * u⌉₊ + ⌈(δ + 4 * ζ) * u⌉₊ < ⌈(a - δ) * u⌉₊ by rates; linarith,
    show ∀ᶠ u in atTop, ⌈δ * u⌉₊ + S.r * (8 * ⌈δ * u⌉₊) + ⌈(a - ρ) * u⌉₊ < ⌈(a - 3 * δ) * u⌉₊ by rates; push_cast; linarith] with u hM hT hB hu e₁ e₂ l₁ l₂ l₃ l₄ g ⟨lo, hi⟩ n hn
  have le {x y : ℝ} (h : x ≤ y) : ⌈x * u⌉₊ ≤ ⌈y * u⌉₊ := by gcongr
  have l₅ := le (show a - 2 * δ + ζ ≤ a - δ by linarith only [lζ, hζ])
  have l₆ := le (show a - 4 * δ ≤ a - 3 * δ - ζ by linarith only [lζ, hζ])
  replace hi := hi.trans (le (show _ ≤ a + ρ by linarith only [sm, this, hδ]))
  refine .mk (V := Fin ⌈η * u⌉₊ × Fin ⌈η * u⌉₊ × Fin ⌈δ * u⌉₊ × jets τ ⌈δ * u⌉₊) (fun v => S.expand g v.1 v.2.1 (⌈(a - 3 * δ) * u⌉₊ + v.2.2.1) v.2.2.2)
    (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]) (fun v => S.expand_int (by have := v.2.2.1.2; omega)) (fun _ => inf_le_left) ?_ (fun j => ?_) ?_
  · rintro j ⟨i, i', e, κ⟩ G ⟨-, m⟩
    obtain ⟨b, hb, G, hG, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add, LinearMap.mem_ker.1 (S.expand_ball le_self_add (hB.2 hb)), zero_add]
    exact S.expand_mem (hP j) ((hM j _ (hn j)).1 G hG i i') (mem_jets.1 κ.2)
  · have := hM j _ (hn j)
    have anti := (hilb_anti (N := sat (power (P j) (n j) ⊔ S.I)) (le_sup_right.trans le_sat) g).trans (mono hi)
    grw [finrank_shell (x := (jets τ ⌈(δ + 4 * ζ) * u⌉₊).card * (hilb (sat (power (P j) (n j) ⊔ S.I)) g + hilb S.I ⌈(a + ρ) * u⌉₊ - hilb S.I ⌈(a - ρ) * u⌉₊))
      hB.1 hT.2 l₂.le fun i hi j hj e he => (this.2 i hi j hj _ ⟨by omega, by omega⟩).trans (by gcongr; exacts [hilb_sat_mono (by omega), mono (by omega)])]
    have k := le (show δ ≤ δ + 4 * ζ by linarith only [hζ])
    replace k := Nat.mul_le_mul k (Finset.card_le_card fun κ m => mem_jets (τ := τ).2 ((mem_jets.1 m).trans_le k))
    rify at k anti
    push_cast; simp only [mul_assoc]; gcongr _ * (_ * ?_)
    simp only [div_mul_div_comm, ← sub_div, ← add_div] at e₂
    rw [div_lt_iff₀ (by positivity), mul_mul_mul_comm, div_mul_cancel₀ _ (by positivity)] at e₂
    linarith only [e₂, mul_le_mul_of_nonneg_left anti (sub_nonneg.2 k)]
  · rintro ⟨i, j, e, κ, hκ⟩
    have := mem_jets.1 hκ
    obtain ⟨e', eq⟩ := exists_add_of_le (show κ.degree + S.r * (8 * ⌈δ * u⌉₊) ≤ ⌈(a - 3 * δ) * u⌉₊ + e by omega)
    obtain ⟨Y, dim, onto⟩ := S.expand_onto (g := g) (i := i) (j := j) (by omega) eq.symm
    refine ⟨Y, ?_, fun y hy m => ?_⟩
    · rw [← sub_div, div_le_iff₀ (by positivity)] at e₁
      exact e₁.trans' (le_sub_iff_add_le.2 (mod_cast by grw [← mono hi, ← dim, mono (show _ ≤ e' by omega)]))
    obtain ⟨G, hG, k⟩ := onto y hy m
    have : up (embed i j G) = embed i j (up G) := by simp [embed_apply, map_rename]
    use embed i j G
    rw [this]
    have lt : ⌈(a - 3 * δ) * u⌉₊ + e < ⌈(a - 2 * δ + ζ) * u⌉₊ := by omega
    refine ⟨spread_le.1 hT.1 _ i.2 _ j.2 _ (Submodule.mem_iSup_of_mem ⟨_, lt⟩ (hG.map _)), fun ⟨i', j', e', κ'⟩ _ => le_sat (Ideal.mem_sup_right ?_)⟩
    simpa [Fin.ext_iff, Subtype.ext_iff] using k i' j' (⌈(a - 3 * δ) * u⌉₊ + e') κ' (mem_jets.1 κ'.2)

end Setup
end GaussianVarieties.Transfer
