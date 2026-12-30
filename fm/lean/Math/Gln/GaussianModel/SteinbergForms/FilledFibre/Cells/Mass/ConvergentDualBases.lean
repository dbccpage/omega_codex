import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.NewtonStep

noncomputable section
namespace SteinbergForms.Filling.Cells.Mass
open SteinbergRankThree.Half Set MvPolynomial SteinbergForms.Local
open Filter hiding map
open SteinbergForms.Leaf (toC norm_toC)
open SteinbergRankThree.Datum (ℓ)

variable [SteinbergRankThree.Datum] {S T R α ι μ κ ν ν' : Type} [CommRing R] [Fintype κ] [Fintype ι] [Fintype ν] [Fintype ν'] {Y : Set S} {u : α → S → Cl} {ev : T → R →+* Cl}

theorem IsPoly.rebuild {q : T → ν → _} (h : IsPoly ev q) (β : ν → _) (F : MvPolynomial μ R) :
    ∃ G, ∀ y, map (ev y) G = rebuild (q y) (fun i => map (ev y) (β i)) (map (ev y) F) := by
  choose g k using h
  exact ⟨∑ i, C (g i F) * β i, by simp [rebuild_apply, k, smul_eq_C_mul]⟩

theorem exists_approx {e : T → κ → (μ → Cl) → Cl} {K} (K₁ : 1 ≤ K) (H : ∀ δ > 0, ∃ η ∈ Ioc 0 δ, ∃ (ν : Type) (_ : Fintype ν) (q : T → ν → _) (β : ν → _),
    IsPoly ev q ∧ ∀ y, Reads (cube μ) (e y) K η (q y) fun i => map (ev y) (β i)) : ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ (ν : Type) (_ : Fintype ν) (q : ℕ → T → ν → _) (β : ν → _),
      ∀ n, IsPoly ev (q n) ∧ ∀ y, Approx (e y) K (δ / 2 ^ n) (q n y) (fun i => map (ev y) (β i)) ∧
        ∀ {f N}, Small (cube μ) N f → ∀ i, ‖q (n + 1) y i f - q n y i f‖ ≤ K * N / 2 ^ n := by
  obtain ⟨δ, δ₀, o⟩ : ∃ δ > 0, K * K * δ = 1 / 2 := ⟨1 / 2 / K / K, by positivity, by field_simp⟩
  have δ₁ : δ ≤ 1 := by nlinarith [show 1 ≤ K * K by nlinarith]
  obtain ⟨η, l, ν, _, q₀, β, poly, R₀⟩ := H (δ / K) (by positivity)
  let P (n : ℕ) (q : T → ν → _) := IsPoly ev q ∧ ∀ y, Approx (e y) K (δ / 2 ^ n) (q y) fun i => map (ev y) (β i)
  have step (n q) (h : P n q) : ∃ r, P (n + 1) r ∧ ∀ y {f N}, Small (cube μ) N f → ∀ i, ‖r y i f - q y i f‖ ≤ K * N / 2 ^ n := by
    obtain ⟨η, l, ν', _, q', β', poly, R⟩ := H (δ / 2 ^ n * (δ / 2 ^ n) * (δ / 2 ^ n / 2) / (K * K)) (by positivity)
    have k (y) := (h.2 y).step (R y) K₁ l.1.le (by positivity) (by grw [div_le_self δ₀.le (one_le_pow₀ one_le_two), o]) ((le_div_iff₀' (by positivity)).1 l.2)
    rw [div_div, ← pow_succ] at k
    refine ⟨_, ⟨fun i F => ?_, fun y => (k y).1⟩, fun y f N s i => ((k y).2 s i).trans ?_⟩
    · obtain ⟨A, a⟩ := poly.rebuild β' F
      obtain ⟨B, b⟩ := h.1.rebuild β A
      obtain ⟨G, c⟩ := poly.rebuild β' (F + (F - B))
      exact (h.1 i G).imp fun g d y => by rw [d, c, map_add (map _), map_sub (map _), b, a]; rfl
    · have := s.nonneg
      calc _ = K * N / 2 ^ n * (K * K * δ) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith)
  choose! r a b using step
  let q (n : ℕ) : T → ν → MvPolynomial μ Cl →ₗ[Cl] Cl := n.rec q₀ r
  have all (n) : P n (q n) := n.rec ⟨poly, fun y => (R₀ y).approx K₁ l.1.le (by simpa using (le_div_iff₀' (by positivity)).1 l.2) (by simpa)⟩ fun n => a n _
  exact ⟨δ, ⟨δ₀, δ₁⟩, ν, ‹_›, q, β, fun n => ⟨(all n).1, fun y => ⟨(all n).2 y, b n _ (all n) y⟩⟩⟩

def shift (e : ι ⊕ κ → (μ → Cl) → Cl) (ζ : ι → Cl) (j : ι ⊕ κ) (x : μ → Cl) : Cl := e j x - Sum.elim ζ 0 j

def thin (e : κ → (μ → Cl) → Cl) (δ : ℝ) : Set (μ → Cl) := {x ∈ cube μ | ∀ j, ‖e j x‖ ≤ δ}

omit [Fintype κ] [Fintype ι] in
theorem exists_shift (E : MvPolynomial μ R) (j : ι ⊕ κ) : ∃ G : MvPolynomial μ (MvPolynomial ι R),
    ∀ (χ : R →+* Cl) ζ x, eval x (map (eval₂Hom χ ζ) G) = eval x (map χ E) - Sum.elim ζ 0 j :=
  ⟨map (C (σ := ι)) E + C (-Sum.elim (X (R := R)) 0 j), fun χ ζ x => by
    rw [map_add, MvPolynomial.map_map, show (eval₂Hom χ ζ).comp C = χ from RingHom.ext fun _ => eval₂Hom_C ..]; cases j <;> simp [sub_eq_add_neg]⟩

theorem Proper.exists_reads [Fintype μ] {e : S → ι ⊕ κ → (μ → Cl) → Cl} (h : Proper Y u e) : ∃ s, ∀ r > 0, ∃ K ≥ 1, ∀ δ > 0, ∃ η ∈ Ioc 0 δ,
    ∃ (ν : Type) (_ : Fintype ν) (q : Y × cube ι → ν → _) (β : ν → _), IsPoly (R := MvPolynomial ι (polysIn u s)) (fun y => eval₂Hom (value u s y.1) y.2.1) q ∧
      ∀ (y : Y × cube ι), ∀ U ⊆ cube μ, thin (shift (e y.1) y.2) r ⊆ U → Reads U (shift (e y.1) y.2) K η (q y) fun i => map (eval₂Hom (value u s y.1) y.2.1) (β i) := by
  obtain ⟨t, H⟩ := h.exists_dual
  obtain ⟨s, le, near⟩ := ((eventually_ge_atTop t).and (eventually_all.2 fun j => fam_over (h.mem j))).exists
  refine ⟨s, fun r p => ?_⟩
  obtain ⟨K, K₁, H⟩ := H r p
  let ev (y : Y × cube ι) := eval₂Hom (value u s y.1) y.2.1
  replace H := H (Y × cube ι) (MvPolynomial ι (polysIn u s)) ev Prod.fst fun f m => ⟨C ⟨f, over_mono le m⟩, by simp [ev]⟩
  have one (δ) (δ₀ : 0 < δ) : ∃ η ∈ Ioc 0 δ, η ≤ 1 ∧ ∃ (ν : Type) (_ : Fintype ν) (q : _ → ν → _) (β : ν → _) (E : ι ⊕ κ → _), IsPoly (R := MvPolynomial ι (polysIn u s)) ev q ∧
      ∀ y U, thin (shift (e y.1) y.2) r ⊆ U → IsDual U (fun j => map (ev y) (E j)) K η (q y) (fun i => map (ev y) (β i)) ∧
        ∀ j, ∀ x ∈ cube μ, ‖eval x (map (ev y) (E j)) - shift (e y.1) y.2 j x‖ ≤ η := by
    obtain ⟨M, o⟩ := exists_pow_lt_of_lt_one (lt_min δ₀ p) inv_p_lt
    rw [lt_min_iff] at o
    have η₁ := pow_le_one₀ (n := M) inv_p_pos.le inv_p_lt.le
    have (j : ι ⊕ κ) : ∃ E : MvPolynomial μ (MvPolynomial ι (polysIn u s)), ∀ y, ∀ x ∈ cube μ, ‖eval x (map (ev y) E) - shift (e y.1) y.2 j x‖ ≤ (ℓ : ℝ)⁻¹ ^ M := by
      obtain ⟨E, k⟩ := near j _ (pow_pos inv_p_pos M)
      obtain ⟨G, e⟩ := exists_shift (R := polysIn u s) E j
      exact ⟨G, fun y x m => by rw [show eval x (map (ev y) G) = _ from e (value u s y.1) y.2 x, shift, sub_sub_sub_cancel_right]; exact k _ y.1.2 x m⟩
    choose E k using this
    obtain ⟨ν, _, q, β, a, b⟩ := H E (fun j y x m => near_trans ((k j y x m).trans η₁) (by cases j <;> simp [shift, y.2.2 _])) M
    exact ⟨_, ⟨pow_pos inv_p_pos M, o.1.le⟩, η₁, ν, _, q, β, E, a, fun y U sub =>
      ⟨b y U fun x m l => sub ⟨m, fun j => le_of_near' ((k j y x m).trans o.2.le) (l j)⟩, (k · y)⟩⟩
  refine ⟨K * K, by nlinarith, fun δ p => ?_⟩
  obtain ⟨η, o, η₁, ν, _, q, β, E, a, b⟩ := one δ p
  refine ⟨η, o, ν, ‹_›, q, β, a, fun y U sub big => (b y U big).1.reads sub K₁ o.1 η₁ (b y U big).2 fun δ p => ?_⟩
  obtain ⟨η, o, -, ν, _, q, β, E, -, b⟩ := one δ p
  exact ⟨η, o, ν, _, _, _, _, b y U big⟩

structure Jets (e : ι ⊕ κ → (μ → Cl) → Cl) (L : ℝ) (K : ℝ → ℝ) (g : ℕ → ν → MvPolynomial μ Cl →ₗ[Cl] MvPolynomial ι Cl) (β : ν → (ι → Cl) → (μ → Cl) → Cl) : Prop where
  int (a) : ∀ ζ ∈ cube ι, ∀ x ∈ cube μ, ‖β a ζ x‖ ≤ 1
  step {f N} : Small (cube μ) N f → ∀ a n, Small (cube ι) (L * N / 2 ^ n) (g (n + 1) a f - g n a f)
  le (N) : ∀ r > 0, ∀ B > 0, ∀ᶠ n in atTop, ∀ f, Small (cube μ) N f → ∀ ζ ∈ cube ι, Low (thin (shift e ζ) r) (shift e ζ) B f → ∀ a, ‖eval ζ (g n a f)‖ ≤ K r * B
  dual (f) : ∀ ε > 0, ∀ᶠ n in atTop, ∀ ζ ∈ cube ι, ∀ x ∈ cube μ, (∀ j, shift e ζ j x = 0) → ‖eval x f - ∑ a, eval ζ (g n a f) * β a ζ x‖ ≤ ε

theorem exists_jets' {e : S → ι ⊕ κ → (μ → Cl) → Cl} (χ : S → R →+* Cl) (H : ∀ r > 0, ∃ K ≥ 1, ∀ δ > 0, ∃ η ∈ Ioc 0 δ,
    ∃ (ν : Type) (_ : Fintype ν) (q : Y × cube ι → ν → _) (β : ν → _), IsPoly (R := MvPolynomial ι R) (fun y => eval₂Hom (χ y.1) y.2.1) q ∧
      ∀ (y : Y × cube ι), ∀ U ⊆ cube μ, thin (shift (e y.1) y.2) r ⊆ U → Reads U (shift (e y.1) y.2) K η (q y) fun i => map (eval₂Hom (χ y.1) y.2.1) (β i)) :
    ∃ (ν : Type) (_ : Fintype ν) (L : ℝ) (K : ℝ → ℝ) (g : S → ℕ → ν → MvPolynomial μ Cl →ₗ[Cl] MvPolynomial ι Cl) (β : ν → MvPolynomial μ (MvPolynomial ι R)),
      (∀ n a d, ∃ G, ∀ y, g y n a (monomial d 1) = map (χ y) G) ∧ ∀ y ∈ Y, Jets (e y) L K (g y) fun a ζ x => eval x (map (eval₂Hom (χ y) ζ) (β a)) := by
  choose! K K₁ H using H
  obtain ⟨δ, o, ν, _, q, β, A⟩ := exists_approx (R := MvPolynomial ι R) (e := fun y : Y × cube ι => shift (e y.1) y.2) (ev := fun y => eval₂Hom (χ y.1) y.2.1)
    (K₁ 1 one_pos) fun δ p => by
      obtain ⟨η, o, ν, _, q, β, a, b⟩ := H 1 one_pos δ p
      exact ⟨η, o, ν, ‹_›, q, β, a, fun y => b y _ subset_rfl (sep_subset _ _)⟩
  choose G k using fun n a d => (A n).1 a (monomial d 1)
  let g (y n a) := (basisMonomials μ Cl).constr Cl fun d => map (χ y) (G n a d)
  have mon (y n a d) : g y n a (monomial d 1) = map (χ y) (G n a d) := (basisMonomials μ Cl).constr_basis ..
  clear_value g
  have E (y : Y × cube ι) (n a f) : eval y.2 (g y.1 n a f) = q n y a f := by
    induction f using MvPolynomial.induction_on' with
    | add _ _ a b => simp only [map_add, a, b]
    | monomial d c =>
      rw [← mul_one c, ← smul_eq_mul, ← smul_monomial, map_smul, map_smul (q n y a), smul_eval, mon, eval_map]
      exact congrArg _ ((k n a d y).trans (by simp))
  have small (N B : ℝ) (p : 0 < B) : ∀ᶠ n : ℕ in atTop, N * (δ / 2 ^ n) ≤ B :=
    (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop δ).const_mul N).eventually_le_const (by simpa)
  refine ⟨ν, ‹_›, K 1, fun r => K 1 * K 1 * K r, g, β, fun n a d => ⟨_, (mon · n a d)⟩, fun y m =>
    ⟨fun a ζ i => ((A 0).2 (⟨y, m⟩, ⟨ζ, i⟩)).1.int a, fun t a n ζ i => ?_, fun N r p B B₀ => ?_, fun f ε p => ?_⟩⟩
  · simpa only [map_sub, E (⟨y, m⟩, ⟨ζ, i⟩)] using ((A n).2 _).2 t a
  · filter_upwards [small N B B₀] with n l f t ζ i low a
    obtain ⟨η, b, ν', _, q', β', -, R⟩ := H r p (δ / 2 ^ n) (div_pos o.1 (by positivity))
    rw [E (⟨y, m⟩, ⟨ζ, i⟩), mul_assoc, mul_assoc]
    have sub : thin (shift (e y) ζ) r ⊆ cube μ := fun _ => And.left
    have A := ((A n).2 (⟨y, m⟩, ⟨ζ, i⟩)).1
    have R := R (⟨y, m⟩, ⟨ζ, i⟩) _ sub fun _ => id
    exact A.le' R (K₁ 1 one_pos) (K₁ r p) b.1.le b.2 ((div_le_self o.1.le (one_le_pow₀ one_le_two)).trans o.2) sub t low l a
  · obtain ⟨N, t⟩ := (eventually_small f).exists
    filter_upwards [small N ε p] with n l ζ i x c z
    obtain ⟨F, b⟩ := ((A n).2 (⟨y, m⟩, ⟨ζ, i⟩)).1.dual t
    simpa only [z, zero_mul, Finset.sum_const_zero, sub_zero, rebuild_apply, map_sub, map_sum, smul_eval, ← E] using (b x c).trans l

theorem Proper.exists_jets [Fintype μ] {e : S → ι ⊕ κ → (μ → Cl) → Cl} (h : Proper Y u e) : ∃ (s : _) (ν : Type) (_ : Fintype ν) (L : ℝ) (K : ℝ → ℝ)
    (g : S → ℕ → ν → MvPolynomial μ Cl →ₗ[Cl] MvPolynomial ι Cl) (β : ν → MvPolynomial μ (MvPolynomial ι (polysIn u s))),
      (∀ n a d, ∃ G, ∀ y, g y n a (monomial d 1) = map (value u s y) G) ∧
      ∀ y ∈ Y, Jets (e y) L K (g y) fun a ζ x => eval x (map (eval₂Hom (value u s y) ζ) (β a)) := by
  obtain ⟨s, H⟩ := h.exists_reads
  exact ⟨s, exists_jets' (value u s) H⟩

end SteinbergForms.Filling.Cells.Mass
