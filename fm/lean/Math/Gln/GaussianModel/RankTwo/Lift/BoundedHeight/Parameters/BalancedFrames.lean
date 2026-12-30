import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.Parameters.Relations
import Gln.GaussianModel.RankTwo.Heights.Frames.BalancedSystems

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Heights Set Real

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] (S : GenericSurface Ω) (j : SitedFieldEmbedding S.const.lin E)

def Coarse (δ r b : ℝ) (X : Sys (Fun E)) : Prop :=
  ∃ d ∈ Ioc 0 δ, ∃ (n : ℕ) (D : _), n * d ≤ b ∧ Degrees S j (fun _ => δ) D ∧ X = prod S j (blocks d r n n) * D

def Shape (τ r : ℝ) (n : ℕ) (O : ℕ → Sys (Fun E) × ℝ) (g c : ℕ) (b : ℝ) (X : Sys (Fun E)) : Prop :=
  ∃ (t : Multiset ℕ) (k k' : ℕ), (∀ i ∈ t, i < g) ∧ t.card < c ∧ 0 < k ∧ 0 < k' ∧ (k + k') * τ ≤ b ∧
    X = (O g).1 * ((t.map fun i => (O i).1).prod * prod S j (blocks (τ / n) r (k * n) (k' * n)))

variable {S j} {𝓛 : Legs S j} {ξ η μ z δ r b H : ℝ} {u : MainLog} {X : Sys (Fun E)}

theorem Coarse.one (d : 0 < δ) (p : 0 ≤ b) : Coarse S j δ r b 1 := ⟨δ, ⟨d, le_rfl⟩, 0, 1, by simpa, Degrees.one.mono fun _ => d.le, by simp [blocks]⟩

theorem Coarse.of_shape {σ : 𝓛.Section} {a} (h : σ.HasShape a H r δ) (k : a ≤ b) : Coarse S j δ r b σ.sys :=
  let ⟨d, n, _, _, i, l, z, e, o⟩ := h.factors
  ⟨d, i, n, _, l.trans k, (z.degrees.mul (b := fun _ => δ) ⟨(o 0).2.1.isOver, fun i Λ _ => (o i).2.2 Λ⟩).mono (by simp), e.trans (mul_assoc ..)⟩

theorem Sharp.mono (h : Sharp 𝓛 u ξ μ X) (l : ξ ≤ η) : Sharp 𝓛 u η μ X :=
  let ⟨m, i, h, Y, y, b⟩ := h
  ⟨m, i, fun Λ p => (h Λ p).trans (by gcongr), Y, y, b.mono le_rfl l one_pos i.1.le⟩

theorem degrees_bases {O : ℕ → Sys (Fun E)} {t : Multiset ℕ} (h : ∀ i ∈ t, Degrees S j (fun _ => z) (O i)) :
    Degrees S j (fun _ => t.card * z) (t.map O).prod := by
  induction t using Multiset.induction with
  | empty => exact Degrees.one.mono (by simp)
  | cons i t ih => simpa [add_mul, add_comm] using (h i (by simp)).mul (ih fun k m => h k (by simp [m]))

theorem balances_coarse (B : 𝓛.HasFrames) : Moderate fun η ζ => ∀ r ≥ ζ⁻¹, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ d' ∈ Ioc (0 : ℝ) δ, ∀ p q n : ℕ, p * d ∈ Icc η η⁻¹ → q * d ∈ Icc η η⁻¹ → n * d' ≤ η⁻¹ →
      let X := prod S j (blocks d r p q + blocks d' r n n)
      Degrees S j ![p * d + n * d' + η, q * d + n * d' + η] X ∧ 𝓛.Balances y z 1 η ((p * d + n * d') * (q * d + n * d')) X := by
  refine (B.coarse.slack (128 ^ 2) 6).step 2 2 fun η e ζ _ _ _ _ x z _ ⟨ξ, _, _, _, k, h⟩ r l => ?_
  have x1 : ξ ≤ 1 := by linarith
  obtain ⟨r₁, r₂, -⟩ := skew_small (ξ := 1) l (by linarith [pow_le_one₀ (n := 6) (by positivity) x1]) le_rfl
  have L : 0 < log r := by linarith
  have key : 4 * ξ⁻¹ * ((1 + log r) / r) ≤ ξ * (ξ / log r) := by
    obtain ⟨t, q, e⟩ : ∃ t > 0, (t ^ 2) ^ 2 = r := ⟨√√r, by positivity, by rw [sq_sqrt, sq_sqrt] <;> positivity⟩
    have a : log r ≤ 4 * t := by simp only [← e, log_pow]; push_cast; linarith [log_le_sub_one_of_pos q]
    have b : 128 ≤ ξ ^ 3 * t ^ 2 := le_of_sq_le_sq (by rw [mul_pow, e]; nlinarith [(inv_le_iff_one_le_mul₀ z).1 l]) (by positivity)
    field_simp
    calc _ ≤ 4 * (4 * t) * (4 * t + 4 * t) := by gcongr; linarith
      _ ≤ _ := by rw [← e]; linarith [mul_le_mul_of_nonneg_right b (sq_nonneg t)]
  have s : ξ / log r ≤ η := (div_le_self (by positivity) r₂).trans (by linarith)
  have o : e * (2 * η⁻¹) ≤ η := by field_simp; linarith
  filter_upwards [h (2 * η⁻¹) (by positivity) r (le_trans (by gcongr) l) (ξ / log r) (by positivity) (by field_simp; nlinarith), self_mem_nhdsWithin] with δ h δ0
  refine h.mono fun z h y y0 => ?_
  filter_upwards [h y y0, eventually_small δ δ0] with d h ⟨d0, d1⟩ d' ⟨e0, e1⟩ p q n ⟨p0, p1⟩ ⟨q0, q1⟩ n1
  have n0 : 0 ≤ n * d' := by positivity
  have P := (((plain_blocks d0 r₁ p q).mono le_rfl d1).add ((plain_blocks e0 r₁ n n).mono le_rfl e1)).mono <| le_trans (by
    rw [← add_mul]; gcongr ?_ * _; linarith [show η⁻¹ ≤ ξ⁻¹ by gcongr; linarith]) key
  have : ξ * (ξ / log r) ≤ η := (mul_le_of_le_one_left (by positivity) x1).trans s
  simp only [Matrix.cons_add_cons, Matrix.empty_add_empty] at P
  refine ⟨P.degrees.mono (Fin.forall_fin_two.2 (by simp [this])), Legs.Balances.mono (θ := e * (2 * η⁻¹)) (η := e) ?_ (by linarith) ‹_›⟩
  refine h ![_, _] _ (min p q) ?_ P ?_ (le_add_right ?_)
  · intro i; fin_cases i <;> constructor <;> simp <;> linarith
  · obtain c | c := le_total p q <;> simp [c] <;> linarith
  · apply add_le_add <;> simp [Multiset.replicate_le_replicate]

theorem likely_sharp (B : 𝓛.HasFrames) : Moderate fun η ζ => ∀ r ≥ ζ⁻¹, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ b ≤ η⁻¹, ∀ (p q : ℕ) (X) (t : Finset _), p * d ∈ Icc η b → q * d ∈ Icc η b → Coarse S j δ r b X → ∀ᶠ O in 𝓛.late y z z,
      𝓛.Likely η fun u => ∀ D ∈ t, Degrees S j (fun _ => 26 * z) D → Sharp 𝓛 u η (9 * b ^ 2 * O.2) (O.1 * (D * prod S j (blocks d r p q)) * X) := by
  classical
  refine (balances_coarse B).step 30 2 fun η e ζ _ _ _ le x _ _ h r l => ?_
  filter_upwards [h r l, eventually_small e] with δ h ⟨_, δ1⟩
  filter_upwards [h, eventually_small (e / 27)] with z h ⟨_, z1⟩ y y0
  filter_upwards [h y y0] with d h b b1 p q X t hp hq ⟨d', i, n, Z, n1, hz, eq⟩
  have b1 : b ≤ e⁻¹ := b1.trans (by gcongr)
  obtain ⟨deg, bal⟩ := h d' i p q n (Icc_subset_Icc le b1 hp) (Icc_subset_Icc le b1 hq) (n1.trans b1)
  have n0 := mul_nonneg n.cast_nonneg i.1.le
  have e1 : 30 * e ≤ η := by nlinarith
  filter_upwards [bal, 𝓛.eventually_isUpperBaseAt_legs (t.image fun D => prod S j (blocks d r p q + blocks d' r n n) * (D * Z))] with O bal o
  refine (bal.of_le le).mono fun u bal D m k => ?_
  rw [show O.1 * (D * prod S j (blocks d r p q)) * X = O.1 * (prod S j (blocks d r p q + blocks d' r n n) * (D * Z)) by rw [eq, prod_add]; ac_rfl]
  obtain ⟨⟨Y, y⟩, W, w⟩ := And.intro (𝓛.exists_reduces u (o.over.mul deg.over)) (𝓛.exists_reduces u (k.mul hz).over)
  obtain ⟨⟨a0, a1⟩, c0, c1⟩ : p * d + n * d' ∈ Icc η (2 * b) ∧ q * d + n * d' ∈ Icc η (2 * b) := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hp.1, hp.2, hq.1, hq.2]
  generalize p * d + n * d' = a, q * d + n * d' = c at *
  have := o.pos; have : 0 < a := by linarith
  have : 0 < c := by linarith
  have red := mul_assoc O.1 .. ▸ y.mul w
  have bal := (w.isLattice.balancedAt (bal Y y)).raise (τ := η / 2) (μ' := (a + 3 * e) * (c + 3 * e) * O.2) <| by
    have k {a} (l : η ≤ a) : (1 - η / 4) * (a + 3 * e) ≤ a := by nlinarith
    calc _ ≤ (1 - η / 4) ^ 2 * ((a + 3 * e) * (c + 3 * e) * O.2) := by gcongr ?_ * _; nlinarith
      _ = (1 - η / 4) * (a + 3 * e) * ((1 - η / 4) * (c + 3 * e)) * O.2 := by ring
      _ ≤ _ := by gcongr ?_ * ?_ * _; exacts [mul_nonneg (by linarith) (by positivity), k a0, k c0]
  have deg := deg.mul (k.mul hz)
  refine ⟨_, ⟨by positivity, le_trans (b := 3 * b * (3 * b) * O.2) (by gcongr ?_ * ?_ * _ <;> linarith) (by linarith)⟩, fun Λ l => ?_, _, red,
    bal.mono le_rfl (by linarith)⟩
  have := o.hull (Λ := Λ / O.2) (Finset.mem_image_of_mem _ m) deg (by gcongr ?_ * ?_ <;> simp <;> linarith)
    (red.isLattice.le_hull Huge.w_mem (o.over.mul deg.over).pos bal) (by positivity)
  rw [add_mul, mul_assoc _ (Λ / _), div_mul_cancel₀ _ o.pos.ne'] at this
  exact this.trans (by gcongr; linarith)

theorem eventually_iterated_short_prod {α M : Type*} [CommMonoid M] (F : α → M) {f : Filter α} {g n} (l : g < n) (c) {p : Finset M → α → Prop} (h : ∀ s, ∀ᶠ x in f, p s x) :
    ∀ᶠ O in iteratedUpdateFilter f n, ∃ s, (∀ t : Multiset ℕ, (∀ k ∈ t, k < g) → t.card < c → (t.map fun k => F (O k)).prod ∈ s) ∧ p s (O g) := by
  classical
  refine eventually_iterated_sequence (p := fun O x => ∃ s, (∀ t : Multiset ℕ, (∀ k ∈ t, k < g) → t.card < c → (t.map fun k => F (O k)).prod ∈ s) ∧ p s x) l
    (fun O O' _ q ⟨s, h, k⟩ => ⟨s, fun t a c => ?_, k⟩) fun O => (h ((c • Multiset.range g).powerset.toFinset.image fun t => (t.map fun k => F (O k)).prod)).mono
      fun _ h => ⟨_, fun t a c => Finset.mem_image.2 ⟨t, ?_, rfl⟩, h⟩
  · convert h t a c using 3 with k m; rw [q k (a k m)]
  rw [Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.le_iff_count]
  intro k
  by_cases m : k ∈ t
  · simpa [Multiset.count_eq_one_of_mem (Multiset.nodup_range g) (Multiset.mem_range.2 (a k m))] using (t.count_le_card k).trans c.le
  · simp [m]

theorem likely_shapes (B : 𝓛.HasFrames) : Moderate fun η ζ => ∀ r ≥ ζ⁻¹, ∃ δ > 0, ∀ b ≤ η⁻¹, ∀ τ ≥ η, ∀ X : Option Bool → _, (∀ o, Coarse S j δ r b (X o)) →
    ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ n in atTop, ∀ᶠ O in iteratedUpdateFilter (𝓛.late y z z) 10,
      𝓛.Likely η fun u => ∀ g < 10, ∀ Y, Shape S j τ r n O g 26 b Y → ∀ o, Sharp 𝓛 u η (9 * b ^ 2 * (O g).2) (Y * X o) := by
  refine (likely_sharp B).step 30 5 fun η e ζ _ _ _ le x _ _ h r l => ?_
  obtain ⟨δ, h, δ0⟩ := ((h r l).and self_mem_nhdsWithin).exists
  refine ⟨δ, δ0, fun b b1 τ t1 X c => ?_⟩
  have t0 : 0 < τ := by linarith
  have b2 : b ≤ e⁻¹ := b1.trans (by gcongr)
  filter_upwards [h, self_mem_nhdsWithin] with z h (z0 : 0 < z) y y0
  have lim : Tendsto (fun n : ℕ => τ / n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat τ, (eventually_gt_atTop 0).mono fun _ _ => mem_Ioi.2 (by positivity)⟩
  filter_upwards [lim.eventually (h y y0), eventually_gt_atTop 0] with n h n0
  let I := (Finset.Icc 1 ⌊η⁻¹ / η⌋₊).filter fun k : ℕ => k * τ ≤ b
  have mem {k} (m : k ∈ I) : (k * n : ℕ) * (τ / n) ∈ Icc e b := by
    simp only [I, Finset.mem_filter, Finset.mem_Icc] at m
    rw [show (k * n : ℕ) * (τ / n) = k * τ by push_cast; field_simp]
    exact ⟨(le.trans t1).trans (le_mul_of_one_le_left t0.le (mod_cast m.1.1)), m.2⟩
  have main : ∀ i ∈ Finset.range 10 ×ˢ I ×ˢ I ×ˢ (.univ : Finset (Option Bool)), ∀ᶠ O in iteratedUpdateFilter (𝓛.late y z z) 10, 𝓛.Likely e fun u => ∀ t : Multiset ℕ,
      (∀ k ∈ t, k < i.1) → t.card < 26 → Degrees S j (fun _ => 26 * z) (t.map fun k => (O k).1).prod → Sharp 𝓛 u e (9 * b ^ 2 * (O i.1).2)
        ((O i.1).1 * ((t.map fun k => (O k).1).prod * prod S j (blocks (τ / n) r (i.2.1 * n) (i.2.2.1 * n))) * X i.2.2.2) := fun i m => by
    simp only [Finset.mem_product, Finset.mem_range] at m
    filter_upwards [eventually_iterated_short_prod Prod.fst m.1 26 fun s => h b b2 _ _ _ s (mem m.2.1) (mem m.2.2.1) (c i.2.2.2)] with O ⟨s, m, h⟩
    exact h.mono fun u h t a c => h _ (m t a c)
  filter_upwards [(eventually_all_finset _).2 main, (eventually_all_finite (finite_Iio 10)).2 fun g l => (tendsto_apply_iteratedFilter l).eventually (𝓛.eventually_isUpperBaseAt_legs ∅)] with O h late
  refine ((Legs.Likely.finset h).of_le ?_).mono ?_
  · have : (I.card : ℝ) ≤ η⁻¹ / η := (Nat.le_floor_iff (by positivity)).1 ((Finset.card_filter_le ..).trans (by simp))
    calc _ = I.card * I.card * (30 * e) := by simp; ring
      _ ≤ η⁻¹ / η * (η⁻¹ / η) * η ^ 5 := by gcongr ?_ * ?_ * ?_
      _ = η := by field_simp
  rintro u h g l _ ⟨t, k, k', a, c, p, p', s, rfl⟩ o
  have mem {k k' : ℕ} (p : 0 < k) (s : (k + k') * τ ≤ b) : k ∈ I :=
    have s : k * τ ≤ b := le_trans (by gcongr; simp) s
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨p, Nat.le_floor ((le_div_iff₀ ‹_›).2 (le_trans (by gcongr) (s.trans b1)))⟩, s⟩
  refine (h (g, k, k', o) (by simp [l, mem p s, mem p' (add_comm (k : ℝ) k' ▸ s)]) t a c ?_).mono le
  exact (degrees_bases fun i m => (late i ((a i m).trans l)).degrees).mono fun _ => by gcongr; exact mod_cast c.le

end RankTwoForms.Lift
