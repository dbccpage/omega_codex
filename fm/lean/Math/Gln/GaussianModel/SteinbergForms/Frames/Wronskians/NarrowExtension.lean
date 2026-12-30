import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.DiagonalVanishing
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.CousinCutoff
import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.TriangleEdges
import Gln.GaussianModel.SteinbergForms.Lamination.Lists.PullbackJets

noncomputable section
namespace SteinbergForms.Lam.Wronskian
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Function Filter Finset
open SteinbergForms.Lam.Lists (wt wt_pos widthExponents)
open SteinbergRankThree (AdicField)
open scoped NNReal Topology
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V ι : Type} {e : ι → Edge V} {𝕜 : Coef} {B : ℝ≥0}
  {Δ : ι → Set D'ˣ} {δ ε : ι → D'ˣ} {y z : V → Hs₂} {w : V → Width} {n : V → Fin 2 → ℕ} {c : ℝ}

def tube (e : ι → Edge V) (B : ℝ≥0) (δ : ι → D'ˣ) : Set (V → Hs₂) := {z | ∀ k j, spread ((e k).base (δ k) z j) (z (e k).tip j) ≤ B}

def Distant (B : ℝ≥0) (Δ : Set D'ˣ) : Prop := Δ.Pairwise fun δ ε => ∀ z : Hs₂, ∃ j, B ≤ spread (unitMat δ j • z j) (unitMat ε j • z j)

theorem exists_spread_base (e : Edge V) (δ y z j) : ∃ v, spread (e.base δ y j) (e.base δ z j) ≤ spread (y v j) (z v j) := by
  obtain ⟨v | _, u⟩ := e
  exacts [⟨v, by simp [Edge.base]⟩, ⟨u, by simp [Edge.base]⟩]

theorem eq_of_tube (d : ∀ k, Distant (B ^ 2 * ℓ ^ 64 + 1) (Δ k)) (a : ∀ k, δ k ∈ Δ k) (b : ∀ k, ε k ∈ Δ k) (u : y ∈ tube e B δ) (v : z ∈ tube e B ε)
    (l : ∀ p : V × Fin 2, spread (y p.1 p.2) (z p.1 p.2) ≤ ℓ ^ 32) : δ = ε := funext fun k => by_contra fun n => by
  obtain ⟨j, h⟩ := d k (a k) (b k) n ((e k).start.elim y Prod.snd)
  obtain ⟨x, s⟩ := exists_spread_base (e k) (ε k) y z j
  refine h.not_gt (lt_add_of_le_of_pos (?_ : spread ((e k).base _ y j) ((e k).base _ y j) ≤ _) one_pos)
  grw [spread_triangle _ (y (e k).tip j), u k j, spread_triangle _ (z (e k).tip j), l (_, j), spread_comm, spread_triangle _ ((e k).base (ε k) z j), s,
    l (x, j), v k j]
  exact le_of_eq (by ring)

variable [Fintype V]

abbrev bundle (w : V → Width) : Cocycle σ (V → Hs₂) (V → Γ) := .pi fun a => canonical (w a)

def ideal (L : Cuts K (V → Hs₂) (V → LeafGroup)) (e : ι → Edge V) (δ : ι → D'ˣ) (t : ι → Width) : L.Sub := ⨆ k, L.boxIdeal ((e k).dist (δ k)) (t k)

theorem isFn_slot (v : V) (j) : IsFn 𝕜 fun z : V → Hs₂ => z v j := (isFn_apply j).comp (isFn_apply v)

theorem nef_wt (𝕜) (n : V → Fin 2 → ℕ) : Nef 𝕜 (wt (𝔪 := m) n) := by
  convert Nef.prod (s := univ) fun v _ => Nef.prod (s := univ) fun j _ => ((nef_canon 𝕜).comp (isFn_slot v j)).pow (n v j)
  ext1; simp only [wt, Finset.prod_apply, Pi.pow_apply]

theorem isNef_wt (w : V → Width) : IsNef fun (i : σ) (_ : V → LeafGroup) => wt (𝔪 := m) (widthExponents w i) :=
  .prod fun v _ => .prod fun j _ => ((nef_canon ⊥).comp (isFn_slot v j)).isNef.power (.expo _)

theorem wt_add (n k : V → Fin 2 → ℕ) (z : V → Hs₂) : wt (n + k) z = wt n z * wt k z := by simp only [wt, Pi.add_apply, pow_add, prod_mul_distrib]

theorem wt_sub (p : 0 ≤ c) (l : ∀ v j, n v j * c ≤ w v j) :
    ∀ᶠ i : σ in σ.𝒰, ∀ z : V → Hs₂, wt (widthExponents w i) z = wt (widthExponents (fun v j => w v j - n v j * c) i) z * wt n z ^ expo c i := by
  filter_upwards [eventually_all.2 fun v => eventually_all.2 fun j => (eventually_exponent_eq_add_sub (by positivity) (l v j)).and (eventually_exponent_nat_mul (n v j) c)] with i h z
  simp only [wt, widthExponents, fun v j => (h v j).1, fun v j => (h v j).2, pow_add, prod_mul_distrib, pow_mul, prod_pow]; ring

theorem isNef_of_semi {g : (V → Hs₂) → ℝ≥0} (s : ∀ R, SemiNef 𝕜 (region _ R) (wt n * g)) (o : ∀ z, g z ≤ 1) (p : 0 ≤ c) (l : ∀ v j, n v j * c ≤ w v j) :
    IsNef fun (i : σ) (_ : V → LeafGroup) z => wt (widthExponents w i) z * g z ^ expo c i := by
  obtain ⟨𝕜', h, k⟩ := ((isNef_wt (σ := σ) fun v j => w v j - n v j * c).eventually_seq.and (eventually_ge_atTop 𝕜)).exists
  refine ⟨(isNef_wt w).1.mul (isWeight_of_le_one fun _ z => pow_le_one' (o z) _), 𝕜', fun R x => ?_⟩
  obtain ⟨N, q, s⟩ := s R
  refine ((h R x).mul (.power (s.mono k) ((IsCount.expo c).div (n := fun _ => N)))).congr ?_
  filter_upwards [wt_sub p l, eventually_dvd_exponent c q.ne'] with i e d z _
  simp only [e, Pi.pow_apply, ← pow_mul, Nat.mul_div_cancel' d, Pi.mul_apply, mul_pow, mul_assoc]

theorem exists_weight [Fintype ι] (f : ∀ k, IsFn 𝕜 fun z : V → Hs₂ => (e k).start.elim z Prod.snd) (r) (a : Fin 2 → ℕ) (δ : ι → D'ˣ) :
    ∃ (g : (V → Hs₂) → ℝ≥0) (C : ℝ≥0), Nef 𝕜 (wt (fun _ j => peakDeg m * 2 * (a j * 2)) * g) ∧ (∀ z, g z ≤ 1) ∧
      (∀ z, g z ≤ C * univ.sup fun p : ι × Fin 2 => (e p.1).dist (δ p.1) p.2 z ^ (r * a p.2)) ∧ ∀ z, g z ≠ 1 → z ∈ tube e (ℓ ^ (r + 8)) δ := by
  obtain ⟨C, o, N⟩ := exists_narrow m
  obtain ⟨g, l, n, h⟩ := exists_envelope (nef_wt 𝕜 fun (_ : V) j => peakDeg m * 2 * (a j * 2)) (wt_pos _)
    (θ := fun z => 1 ⊓ C ^ (r * univ.sup a) * univ.sup fun p : ι × Fin 2 => (e p.1).dist (δ p.1) p.2 z ^ (r * a p.2)) fun _ => inf_le_left
  refine ⟨g, _, n, fun z => (l z).trans inf_le_left, fun z => (l z).trans inf_le_right, fun x ne k j => not_lt.1 fun far => ne ?_⟩
  obtain ⟨F, fn, top, b⟩ := N _ _ _ far
  choose θ u v d using fun v j => exists_rootPeak (x v j)
  have f₁ : IsFn 𝕜 fun z : V → Hs₂ => ∏ v, ∏ j, θ v j (z v j) ^ (a j * 2) :=
    .prod fun v _ => .prod fun j _ => (((u v j).mono bot_le).comp (isFn_slot v j)).pow _
  have f₂ : IsFn 𝕜 fun z : V → Hs₂ => (e k).base (δ k) z j := Hs.isFn_smul ((isFn_apply j).comp (f k)) (unitMat (δ k) j)
  refine h x _ ⟨f₁.mul (((fn.mono bot_le).comp (f₂.prodMk (isFn_slot (e k).tip j))).pow (a j)), fun z _ => ?_⟩
    (by simp only [nnnorm_mul, nnnorm_prod, nnnorm_pow, v, top, one_pow, mul_one, wt, ← pow_mul])
  have one (v) : beyond (x v j) (z v j) ^ a j ≤ ∏ v, ∏ j, beyond (x v j) (z v j) ^ a j := by
    rw [← Fintype.prod_prod_type']
    exact (single_le_prod (f := fun p : V × Fin 2 => beyond (x p.1 p.2) (z p.1 p.2) ^ a p.2) (fun _ _ => one_le_pow₀ (by simp)) (mem_univ (v, j)) :)
  obtain ⟨s, S⟩ := exists_spread_base (e k) (δ k) x z j
  have S : beyond ((e k).base (δ k) x j) ((e k).base (δ k) z j) ≤ beyond (x s j) (z s j) := sup_le_sup_left (div_le_div_of_nonneg_right S zero_le) _
  replace b := pow_le_pow_left' ((b ((e k).base (δ k) z j) (z (e k).tip j)).trans (mul_le_mul' (mul_le_mul' S le_rfl) le_rfl)) (a j)
  rw [mul_pow, mul_pow, ← pow_mul] at b
  rw [nnnorm_mul, nnnorm_pow]
  refine (mul_le_mul' le_rfl (b.trans (mul_le_mul' (mul_le_mul' (one s) (one (e k).tip)) le_rfl))).trans ?_
  rw [← mul_assoc, Pi.mul_apply]
  refine mul_le_mul' ?_ (le_inf (pow_le_one' inf_le_left _) ?_)
  · simp only [wt, nnnorm_prod, ← prod_mul_distrib]; refine prod_le_prod fun v _ => prod_le_prod fun j _ => ?_
    grw [pow_mul (canon _), ← d v j, nnnorm_pow]; exact le_of_eq (by ring)
  · grw [inf_le_right, mul_pow]
    exact mul_le_mul' (pow_le_pow_right' o (Nat.mul_le_mul_left _ (le_sup (mem_univ j)))) (le_sup_of_le (mem_univ (k, j)) (by rw [Edge.dist]))

theorem mem_ideal [Fintype ι] {L : Cuts K (V → Hs₂) (V → LeafGroup)} {s : L.Fun} {τ} {g : (V → Hs₂) → ℝ≥0} {C} {a : Fin 2 → ℕ} {t : Width} (w : IsWeight τ)
    (h : L.Le s fun i x z => τ i x z * g z ^ expo c i) (l : ∀ z, g z ≤ C * univ.sup fun p : ι × Fin 2 => (e p.1).dist (δ p.1) p.2 z ^ a p.2) (p : 0 < c)
    (k : ∀ j, t j ≤ a j * (c / (Fintype.card (ι × Fin 2) + 1))) : s ∈ ideal L e δ fun _ => t := by
  have u : IsWeight fun (i : σ) (_ : V → LeafGroup) (_ : V → Hs₂) => C ^ expo c i := (IsWeight.const C).power (.expo c)
  have v := vanishTo_sup (L := L) (t := fun _ => c / (Fintype.card (ι × Fin 2) + 1)) (fun p : ι × Fin 2 => ((e p.1).isIdeal (δ p.1) p.2).pow (a p.2)) p.le
    (by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_lt_iff₀' (by positivity), card_univ]; linarith)
  refine v.trans (iSup_le fun x => ?_) ⟨_, w.mul u, h.trans fun i x z => by dsimp only; grw [l, mul_pow, mul_assoc]⟩
  rw [vanishTo_pow]
  exact le_iSup_of_le x.1 ((vanishTo_anti (by simp) (k x.2)).trans (vanishTo_le_boxIdeal ((e x.1).dist (δ x.1)) t x.2))

variable (V ι) in
theorem exists_cut [Fintype ι] {s : ℝ} (q : 0 < s) : ∃ B, ∀ {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]
    (e : ι → Edge V) {Δ : ι → _} {δ : ι → _} {t : Width} {w : V → Width}
    {μ ρ : σ → (V → Hs₂) → ℝ≥0} {L : Cuts K (V → Hs₂) (V → LeafGroup)} {u},
    (∀ k, Distant B (Δ k)) → (∀ k, δ k ∈ Δ k) → t.Pos → (∀ v, s • t ≤ w v) → (IsNef fun (i : σ) (_ : V → LeafGroup) => μ i) → (∀ i z, 0 < μ i z) →
    (L.Le u fun i _ => ρ i) → (IsWeight fun i (_ : V → LeafGroup) => ρ i) → (∀ᶠ i in σ.𝒰, ∀ z ∈ tube e B δ, ρ i z ≤ μ i z * wt (widthExponents w i) z) →
      ∃ F, (L.Le F fun i _ z => μ i z * wt (widthExponents w i) z) ∧ (u - F ∈ ideal L e δ fun _ => t) ∧ ∀ ε ≠ δ, (∀ k, ε k ∈ Δ k) → F ∈ ideal L e ε fun _ => t := by
  obtain ⟨s, q', rfl⟩ : ∃ x > (0 : ℝ), (peakDeg m * 8 + 1) * 2 * x = s := ⟨_, by positivity, mul_div_cancel₀ s (by positivity)⟩
  replace q := q'
  obtain ⟨r, big⟩ := exists_nat_ge ((Fintype.card (ι × Fin 2) + 1) / s)
  refine ⟨(ℓ ^ (r + 8)) ^ 2 * ℓ ^ 64 + 1, @fun σ K _ _ _ e Δ δ t w μ ρ L u d mem p wide nef pos le W bd => ?_⟩
  obtain ⟨b, z, a, A⟩ : ∃ b > (0 : ℝ), ∃ a : Fin 2 → ℕ, ∀ j, 1 ≤ a j ∧ t j ≤ a j * b ∧ a j * b ≤ 2 * t j := by
    have z : 0 < t.least := lt_min (p 0) (p 1)
    refine ⟨_, z, fun j => ⌈t j / t.least⌉₊, fun j => ⟨Nat.ceil_pos.2 (div_pos (p j) z), (div_le_iff₀ z).1 (Nat.le_ceil _), ?_⟩⟩
    grw [Nat.ceil_lt_add_one (div_pos (p j) z).le, add_mul, div_mul_cancel₀ _ z.ne', two_mul]; fin_cases j <;> simp [Width.least]
  obtain ⟨𝕜, f⟩ := (eventually_all.2 fun k => (e k).exists_isFn.elim fun 𝕜 f => (eventually_ge_atTop 𝕜).mono fun _ => f.mono).exists
  choose g C N o small near using exists_weight f r a
  let S := {ε : ι → D'ˣ | ε ≠ δ ∧ ∀ k, ε k ∈ Δ k}
  have O (z) : ∏ᶠ ε : S, g ε z ≤ 1 := finprod_induction (· ≤ 1) le_rfl (fun _ _ => mul_le_one') fun _ => o _ _
  have apart (ε η : S) {y z} (u : g ε y ≠ 1) (v : g η z ≠ 1) (l) : ε = η := Subtype.ext (eq_of_tube d ε.2.2 η.2.2 (near _ _ u) (near _ _ v) l)
  have M (R) : SemiNef 𝕜 (region _ R) (wt ((fun _ j => peakDeg m * 2 * (a j * 2)) + 1) * fun z => ∏ᶠ ε : S, g ε z) :=
    (semiNef_finprod (domain_region 𝕜 R) (fun p : V × Fin 2 => isFn_slot p.1 p.2) (nef_wt _ _ R) (fun _ _ => wt_pos _ _) (fun ε : S => N ε R)
      fun ε η _ _ _ _ => apart ε η).congr fun z _ => by
        rw [Pi.mul_apply, wt_add, mul_right_comm]; simp only [wt, Fintype.prod_prod_type, Pi.one_apply, pow_one]
  have fit {g n} (h : ∀ R, SemiNef 𝕜 (region _ R) (wt n * g)) (o : ∀ z : V → Hs₂, g z ≤ 1) (l : ∀ v j, n v j ≤ (peakDeg m * 8 + 1) * a j) :=
    nef.mul (isNef_of_semi (w := w) h o (mul_pos z q).le fun v j => by
      grw [l, ← wide v j]; push_cast; grw [← mul_assoc, mul_assoc _ _ b, (A j).2.2]; apply le_of_eq; simp; ring)
  have T := nef.1.mul (isNef_wt w).1
  have one : (1 : ℝ≥0) ≤ ℓ := one_lt_ell.le
  obtain ⟨F, x, y⟩ := cutoff (A := tube e (ℓ ^ (r + 8)) δ) (α := fun i z => g δ z ^ expo (b * s) i) (β := fun i z => (∏ᶠ ε : S, g ε z) ^ expo (b * s) i)
    (fun p : V × Fin 2 => isFn_slot p.1 p.2) le W T
    (fun i => ⟨fun z => pow_le_one' (o ..) _, fun z => pow_le_one' (O z) _, fun n => by simp [not_imp_comm.1 (near _ _) n], fun {z} ⟨y, u, l⟩ => by
      rw [finprod_eq_one_of_forall_eq_one fun ε : S => by_contra fun n => ε.2.1 (eq_of_tube d mem ε.2.2 u (near _ _ n)
        fun p => (l p).trans (pow_le_pow_right' one (by simp))).symm, one_pow]⟩)
    (by simpa only [mul_assoc] using fit (fun R => .of_nefOn (N δ R)) (o δ) fun _ j => by nlinarith)
    (by simpa only [mul_assoc] using fit M O fun _ j => by dsimp; nlinarith [(A j).1])
    (by simpa only [mul_assoc, mul_pow] using fit (g := fun z => g δ z * ∏ᶠ ε : S, g ε z) (n := (fun _ j => peakDeg m * 2 * (a j * 2)) + ((fun _ j => peakDeg m * 2 * (a j * 2)) + 1))
          (fun R => ((SemiNef.of_nefOn (N δ R)).mul (M R)).congr fun z _ => by simp only [Pi.mul_apply, wt_add]; ring)
          (fun z => mul_le_one' (o ..) (O z)) fun _ j => by dsimp; nlinarith [(A j).1])
    (fun i z => mul_pos (pos i z) (wt_pos ..)) (bd.mono fun i h z ⟨y, u, l⟩ => h z fun k j => by
      obtain ⟨v, s⟩ := exists_spread_base (e k) (δ k) y z j
      grw [spread_triangle _ ((e k).base (δ k) y j), spread_comm, s, l (v, j), spread_triangle _ (y (e k).tip j), u k j, l (_, j)]
      simp only [← pow_mul, ← pow_add]; exact le_add_right (pow_le_pow_right' one (by omega)))
  have deep (j) : t j ≤ (r * a j : ℕ) * (b * s / (Fintype.card (ι × Fin 2) + 1)) := by
    grw [(A j).2.1, Nat.cast_mul, ← big]; apply le_of_eq; field_simp
  refine ⟨F, x.trans fun i _ z => mul_le_of_le_one_right' (pow_le_one' (O z) _), mem_ideal (a := (r * a ·)) (W.sup T) y (small δ) (mul_pos z q) deep,
    fun ε n k => mem_ideal (a := (r * a ·)) T x (fun z => le_trans ?_ (small ε z)) (mul_pos z q) deep⟩
  by_cases h : g ε z = 1
  · exact h ▸ O z
  · exact (finprod_eq_single (fun ε : S => g ε z) ⟨ε, n, k⟩ fun η => not_imp_comm.1 fun u => apart _ _ u h (by simp [one_le_pow₀ one])).le

theorem height_slot (z : V → Hs₂) (v j) : height (z v j) ≤ height z := (height_pi_le.1 ((height_pi_le.1 le_rfl).2 v)).2 j

theorem exists_le_height {P : Type} [Leaf P] {f : P → Cl} (h : IsFn 𝕜 f) : ∃ n : ℕ, ∀ z, ‖f z‖₊ ≤ (ℓ * height z) ^ n := by
  have o (z : P) : 1 ≤ ℓ * height z := one_le_mul one_lt_ell.le (by simp)
  refine Algebra.adjoin_induction (fun g m => ⟨1, fun z => ?_⟩) (fun c => (pow_unbounded_of_one_lt ‖c.1‖₊ one_lt_ell).imp fun n l z => l.le.trans ?_)
    (fun f g _ _ ⟨a, u⟩ ⟨b, v⟩ => ⟨a + b, fun z => Ideals.add_le ((u z).trans (pow_le_pow_right' (o z) (by simp))) ((v z).trans (pow_le_pow_right' (o z) (by simp)))⟩)
    (fun f g _ _ ⟨a, u⟩ ⟨b, v⟩ => ⟨a + b, fun z => by grw [Pi.mul_apply, nnnorm_mul, u, v, pow_add]⟩) (mem_Fn.2 h)
  · rw [pow_one]; exact le_mul_of_one_le_of_le one_lt_ell.le (le_height m z)
  · grw [← one_le_height, mul_one]

theorem exists_decay (V) [Fintype V] : ∃ (θ : (V → Hs₂) → ℝ≥0) (n : ℕ), Nef ⊥ θ ∧ ∀ z, 0 < θ z ∧ θ z * height z ≤ ℓ ^ n * wt (fun _ _ => peakDeg m) z ∧
    wt (fun _ _ => peakDeg m) z ≤ θ z * height z ^ n := by
  let θ (z : V → Hs₂) := ∏ v, ∏ j, standardVertexPeak (z v j)
  have f : IsFn ⊥ θ := .prod fun v _ => .prod fun j _ => isFn_spike.comp (isFn_slot v j)
  have g : IsFn ⊥ fun z => (θ z)⁻¹ := by
    simp only [θ, ← prod_inv_distrib]; exact .prod fun v _ => .prod fun j _ => isInv_spike.isFn.comp (isFn_slot v j)
  have p (z) : 0 < ‖θ z‖₊ := by simp [θ]
  obtain ⟨n, l⟩ := exists_le_height g
  have L := ell_pos
  refine ⟨fun z => ℓ ^ n * ‖θ z‖₊, n + ∑ _ : V, ∑ _ : Fin 2, (m + 1) * peakDeg m, by simpa [Pi.mul_def] using (Nef.ell n).mul f.nef, fun z =>
    ⟨mul_pos (by positivity) (p z), ?_, ?_⟩⟩
  · have h : height z ≤ ∏ p : V × Fin 2, height (z p.1 p.2) :=
      have o := one_le_prod (s := univ) fun (p : V × Fin 2) _ => one_le_height (z p.1 p.2)
      height_pi_le.2 ⟨o, fun v => height_pi_le.2 ⟨o, fun j =>
        (single_le_prod (f := fun p : V × Fin 2 => height (z p.1 p.2)) (fun _ _ => one_le_height _) (mem_univ (v, j)) :)⟩⟩
    grw [mul_assoc, h]
    refine mul_le_mul' (pow_le_pow_right' one_lt_ell.le le_self_add) ?_
    simp only [Fintype.prod_prod_type, θ, nnnorm_prod, ← prod_mul_distrib, wt]; gcongr with v _ j
    exact (div_le_one (by simp)).1 ((div_mul_eq_mul_div ..).ge.trans (spike_mul_height _))
  · grw [pow_add, ← mul_assoc, mul_right_comm _ ‖θ z‖₊, ← mul_pow, ← l, nnnorm_inv, inv_mul_cancel₀ (p z).ne', one_mul]
    simp only [← prod_pow_eq_pow_sum, wt, pow_mul]; gcongr with v _ j
    grw [canon_le, height_slot]

variable (V ι) in
theorem exists_lift [Fintype ι] [DecidableEq V] {s : ℝ} (q : 0 < s) : ∃ B, ∀ {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]
    (e : ι → Edge V) {Δ : ι → _} {δ : ι → _} {t : Width} {w : V → Width} {ρ : σ → (V → Hs₂) → ℝ≥0}
    {L : Label K (V → Hs₂) (V → Γ) (V → LeafGroup)} {u}, (∀ k, Distant B (Δ k)) → (∀ k, δ k ∈ Δ k) → t.Pos → (∀ v, s • t ≤ w v) → (L.Le u fun i _ => ρ i) →
    (IsWeight fun i (_ : V → LeafGroup) => ρ i) → (∃ c > 0, ∃ C, ∀ᶠ i : σ in σ.𝒰, ∀ z ∈ tube e B δ, ρ i z * height z ^ expo c i ≤ size C i * wt (widthExponents w i) z) →
      ∃ F, L.Decays (bundle w) F ∧ (u - F ∈ ideal L.toCuts e δ fun _ => t) ∧ ∀ ε ≠ δ, (∀ k, ε k ∈ Δ k) → F ∈ ideal L.toCuts e ε fun _ => t := by
  refine (exists_cut V ι (half_pos q)).imp fun B H σ K _ _ _ e Δ δ t w ρ L u d mem p wide le W ⟨c, z, C, h⟩ => ?_
  obtain ⟨θ, n, nef, T⟩ := exists_decay V
  have small (k : ℝ) {x : ℝ} (p : 0 < x) : ∀ᶠ b in 𝓝 0, k * b ≤ x := ((continuous_const_mul k).tendsto' 0 0 (by simp)).eventually_le_const p
  obtain ⟨b, pos, x, y⟩ := ((small n z).and (eventually_all.2 fun j => small (peakDeg m) (mul_pos (half_pos q) (p j)))).exists_gt
  have wide (v j) : s * t j ≤ w v j := wide v j
  have E := wt_sub (σ := σ) (n := fun _ _ => peakDeg m) (w := w) pos.le fun v j => by linarith [y j, wide v j, mul_pos q (p j)]
  have N : IsNef fun (i : σ) (_ : V → LeafGroup) z => size ⌈C⌉ i * θ z ^ expo b i := (IsNef.size _).mul (nef.isNef.power (.expo b))
  refine (H e (w := fun v j => w v j - peakDeg m * b) d mem p (fun v j => by dsimp; linarith [y j, wide v j]) N
    (fun i z => mul_pos (size_pos ..) (pow_pos (T z).1 _)) le W ?_).imp fun F => .imp_left fun l => L.decays_of_le l ?_
  · filter_upwards [h, E, eventually_exponent_nat_mul n b, scaledExponent_mono x] with i h E a l z k
    refine le_of_mul_le_mul_right ((h z k).trans ?_) (pow_pos (one_pos.trans_le (one_le_height z)) _)
    grw [E, (T z).2.2, ← pow_le_pow_right' (one_le_height z) l, a, ← Int.le_ceil C]; exact le_of_eq (by ring)
  obtain ⟨D, l⟩ := (IsCount.expo (σ := σ) b).pow_le_size (ℓ ^ n)
  refine (Cocycle.Keeps.pi fun a => keeps_metric (w a)).decays (isNef_wt w).1 (N.mul (isNef_wt _)).1 (t := ⌈C⌉ + D) (half_pos pos) ?_
  filter_upwards [E, l, eventually_mul_lt_exponent (half_lt_self pos)] with i E l k g z
  rw [NNReal.inv_rpow, mul_right_comm _ _⁻¹, le_mul_inv_iff₀ (NNReal.rpow_pos (one_pos.trans_le (one_le_height z)))]
  change _ ≤ _ * wt (widthExponents w i) z
  grw [NNReal.rpow_le_rpow_of_exponent_le (one_le_height z) k.le, NNReal.rpow_natCast, size_add, ← l, E, mul_right_comm, mul_assoc (size ..), ← mul_pow, (T z).2.1]
  exact le_of_eq (by ring)

end SteinbergForms.Lam.Wronskian
