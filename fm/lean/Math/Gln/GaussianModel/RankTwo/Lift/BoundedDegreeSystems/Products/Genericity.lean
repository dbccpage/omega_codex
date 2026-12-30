import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Products.SystemProducts
import Gln.GaussianModel.RankTwo.Heights.MarkovInequality

noncomputable section
namespace RankTwoForms.Lift.Join
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Heights Set Real

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

theorem likely_all {α β : Type*} [Fintype α] {f : Filter β} {q : β → α → MainLog → Prop} {ε ε' : ℝ} (c : α → Prop) (e : 0 ≤ ε) (l : Fintype.card α * ε ≤ ε')
    (h : ∀ a, c a → ∀ᶠ O in f, 𝓛.Likely ε (q O a)) : ∀ᶠ O in f, 𝓛.Likely ε' fun u => ∀ a, c a → q O a u := by
  refine (eventually_all.2 fun a => ?_).mono fun O k => (Legs.Likely.all k).of_le l
  by_cases x : c a
  · simpa only [x, true_imp_iff] using h a x
  · exact .of_forall fun _ => .of_forall (by simp [x]) e

set_option maxHeartbeats 800000 in
theorem eventually_good (models : 𝓛.HasModels) (cuts : 𝓛.HasCuts) (q : ℕ) : ∃ B C : ℕ, ∀ p : ProductParameters, 1 ≤ p.m * p.ℓ ^ B → p.r ∈ Icc ((p.m : ℝ) ^ C) p.ℓ⁻¹.exp →
    p.𝒰.Finite → (∀ U ∈ p.𝒰, MeasurableSet U) → (∀ u ∈ legBox 𝓛.lo 𝓛.hi, ∀ i, stretch u i ∈ Icc (9 * p.H * p.ℓ) p.ℓ⁻¹) →
    ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ n in atTop, ∃ V, ∀ᶠ O in iteratedUpdateFilter (𝓛.late y z z) 10, 𝓛.Likely (p.ℓ ^ 2 * p.ℓ ^ q) (ProductParameters.Good 𝓛 { p with n, V } O) := by
  obtain ⟨⟨C, models⟩, B, cuts⟩ := And.intro models cuts
  refine ⟨(7 + q) * B + 3 + q, (30 * C + 2) * 4, fun p big ⟨lo, hi⟩ fin meas st => ?_⟩
  have ℓ := p.pos; have m := p.m_pos; have ⟨τ, τ1⟩ := p.τ_mem; have ℓ1 := p.tiny.2
  replace big {k} (l : k ≤ (7 + q) * B + 3 + q) : 1 ≤ p.m * p.ℓ ^ k := big.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ℓ.le (by linarith) l) m.le)
  have q0 := pow_pos ℓ q
  have q1 : p.ℓ ^ 7 * p.ℓ ^ q ≤ p.ℓ ^ 7 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ ℓ.le (by linarith))
  have τq : p.τ ≤ p.ℓ ^ 2 * p.ℓ ^ q := by rw [ProductParameters.τ]; field_simp; exact big (by omega)
  have m9 : (99 : ℝ) ≤ p.m := by linarith [p.le_mul 0]
  have m1 : (1 : ℝ) ≤ p.m := by linarith
  have mr {k} (l : k ≤ (30 * C + 2) * 4) : (p.m : ℝ) ^ k ≤ p.r := (pow_le_pow_right₀ m1 l).trans lo
  have r : 1 ≤ p.r := by simpa using @mr 0
  have L := log_nonneg r
  have ξ : 0 < p.ξ := by positivity
  have ξτ : 999 * p.m ^ 22 * p.ξ ≤ p.τ := by
    rw [ProductParameters.ξ, ProductParameters.τ]; field_simp; nlinarith only [p.le_mul 2, m9, le_self_pow₀ m1 (n := 6) (by simp)]
  have ξ1 : p.ξ ≤ p.τ := by nlinarith only [ξτ, ξ, one_le_pow₀ (n := 22) m1]
  have Am : p.A ≤ p.m := mul_le_of_le_one_right m.le (by linarith [p.pow_le 2 0])
  have ⟨s₁, s₂⟩ := log_sq_le (one_le_pow₀ m1) (pow_mul (p.m : ℝ) .. ▸ lo)
  have s₁ : 4 * p.m * ((1 + log p.r) * ((1 + log p.r) / p.r)) ≤ p.ξ ^ C := by
    grw [s₁]; rw [ProductParameters.ξ, inv_pow, pow_add, pow_mul]; field_simp
    nlinarith only [one_le_pow₀ (n := C) (one_le_pow₀ (n := 30) m1), m9, le_self_pow₀ m1 three_ne_zero]
  have s₂ : 2 * p.m * ((1 + log p.r) / p.r) ≤ ((p.m : ℝ) ^ 2)⁻¹ := by
    grw [s₂, ← pow_le_pow_right₀ m1 (Nat.le_add_left 2 (30 * C))]; field_simp; linarith
  have models := models p.ξ ⟨ξ, by linarith [p.pow_le 2 0]⟩ _ ⟨pow_pos ξ C, le_rfl⟩ p.r (by rw [ProductParameters.ξ, inv_pow, inv_inv, ← pow_mul]; exact mr (by omega))
    p.𝒰 fin meas p.A ⟨by linarith [p.pow_le 2 0, p.le_mul 2], by rw [inv_inv]; exact Am.trans (le_self_pow₀ m1 (by simp))⟩
  have cuts := cuts (p.ℓ ^ 7 * p.ℓ ^ q) ⟨by positivity, by linarith [p.pow_le 7 0]⟩ (p.m * p.ℓ ^ 3)⁻¹
    ⟨by positivity, (inv_le_iff_one_le_mul₀ (by positivity)).2 ((big (Nat.le_add_right ..)).trans_eq (by ring))⟩ p.ℓ⁻¹ p.τ ⟨τ, by rw [ProductParameters.τ]; field_simp; linarith [p.pow_le 6 0]⟩ p.r
    (by rw [inv_inv]; nlinarith only [@mr 1 (by omega), p.pow_le 3 0, m]) p.A (le_of_eq (by rw [ProductParameters.A]; field_simp))
  filter_upwards [models, cuts, Ioc_mem_nhdsGT (by positivity : 0 < p.ξ ^ C / (9 * p.m ^ 2))] with z models cuts ⟨z0, z1⟩ y y0
  have t : Tendsto (fun n : ℕ => p.τ / n) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _,
    (eventually_gt_atTop 0).mono fun _ _ => mem_Ioi.2 (by positivity)⟩
  filter_upwards [t.eventually (models y y0), t.eventually (cuts y y0), t (Ioc_mem_nhdsGT (by positivity : 0 < p.ξ ^ C / (2 * (1 + log p.r)))),
    eventually_gt_atTop 0] with n ⟨V₁, v₁, models⟩ cuts ⟨δ0, δ1⟩ n0
  obtain ⟨V₀, v₀⟩ := exists_isBlock δ0 (by positivity : 0 < p.A)
  obtain ⟨V, rfl, v⟩ : ∃ V : Bool → _, V true = V₁ ∧ ∀ i, IsBlock (dir i) (p.τ / n) p.A (V i) := ⟨(cond · V₁ V₀), rfl, Bool.rec v₀ v₁⟩
  have base : ∀ᶠ x in 𝓛.late y z z, IsUpperBaseAt S j ∅ z x.1 x.2 := (eventually_isUpperBaseAt ∅).filter_mono 𝓛.sizeFilter_le_bases
  have fine : ∀ᶠ O in iteratedUpdateFilter (𝓛.late y z z) 10, 𝓛.Likely (p.ℓ ^ 2 * p.ℓ ^ q / 2) fun u => ∀ g : Fin 10, True →
      ∀ x : (Fin g → Fin (p.m ^ 2)) × (Bool → Fin (p.m ^ 2)) × Option Bool, (∀ i, 1 ≤ (x.2.1 i : ℕ)) →
      ProductParameters.Fine 𝓛 { p with n, V } u (O g).2 (fun i => (x.2.1 i : ℕ) * p.τ + if x.2.2 = some i then p.A else 0)
        ((O g).1 * (∏ h : Fin g, (O h).1 ^ (x.1 h : ℕ)) * Heights.prod S j (grid p.τ p.r n (x.2.1 ·) + x.2.2.elim 0 V)) := by
    refine likely_all (ε := 3 * p.m ^ 22 * p.ξ) _ (by positivity) (by rw [Fintype.card_fin]; push_cast; linarith) fun g _ =>
      likely_all _ ξ.le (mul_le_mul_of_nonneg_right ?_ ξ.le) fun ⟨c, a, o⟩ a1 => ?_
    · simp; grw [pow_le_pow_right₀ (one_le_pow₀ m1) g.is_le]; linarith
    have late : ∀ᶠ O in iteratedUpdateFilter (𝓛.late y z z) 10, ∀ h : Fin g, Degrees S j (fun _ => z) (O h).1 := eventually_all.2 fun h =>
      ((tendsto_apply_iteratedFilter (h.2.trans g.2)).eventually base).mono fun _ k => k.degrees
    refine late.mp (eventually_iterated_sequence (p := fun (O : ℕ → Sys (Fun E) × ℝ) x => (∀ h : Fin g, Degrees S j (fun _ => z) (O h).1) → 𝓛.Likely p.ξ fun u =>
      ProductParameters.Fine 𝓛 { p with n, V } u x.2 (fun i => (a i : ℕ) * p.τ + if o = some i then p.A else 0)
        (x.1 * (∏ h : Fin g, (O h).1 ^ (c h : ℕ)) * Heights.prod S j (grid p.τ p.r n (a ·) + o.elim 0 V))) g.2
      (fun O O' x e => by simp only [fun h : Fin g => e h h.2, imp_self]) fun O => eventually_imp_distrib_left.2 fun d => ?_)
    have mem (i) : (a i : ℕ) * p.τ ∈ Icc p.ξ p.m := ⟨ξ1.trans (le_mul_of_one_le_left τ.le (mod_cast a1 i)), by
      grw [(mod_cast (a i).2.le : ((a i : ℕ) : ℝ) ≤ p.m ^ 2)]; exact le_of_eq_of_le (by rw [ProductParameters.τ, ProductParameters.A]; field_simp) Am⟩
    refine models _ _ _ ?_ ?_ ((hasSeed_grid τ n0 ξ1 a1).imp fun _ ⟨x, k, y, l⟩ => ⟨x, k, y, le_add_right l⟩) ?_
    · have k (i) : (a i : ℕ) * p.τ + (if o = some i then p.A else 0) ∈ Icc p.ξ p.ξ⁻¹ := by
        have ⟨_, _⟩ := mem i
        rw [inv_inv]; constructor <;> split_ifs <;> linarith [p.le_mul 2, pow_le_pow_right₀ m1 (by simp : 2 ≤ 30), mul_le_mul_of_nonneg_left m9 m.le]
      exact Fin.forall_fin_two.2 ⟨k _, k _⟩
    · have w : Plain (p.τ / n) (p.τ / n) ![if o = some false then p.A else 0, if o = some true then p.A else 0] (o.elim 0 V) := by
        rcases o with _ | i <;> dsimp only [Option.elim]
        · convert Plain.zero.mono δ0.le; ext k; fin_cases k <;> simp
        · convert (v i).toPlain; ext k; fin_cases k <;> cases i <;> simp [dir]
      convert ((plain_grid τ r n0 (a ·)).add w).mono (ζ' := p.ξ ^ C / (1 + log p.r)) ?_ using 1
      · simp
      grw [(mem false).2, (mem true).2]
      rw [le_div_iff₀ (by positivity)] at δ1 ⊢; linarith
    · have k (s : Finset (Fin g)) : Degrees S j (fun _ => s.card * (p.m ^ 2 * z)) (∏ h ∈ s, (O h).1 ^ (c h : ℕ)) := by
        induction s using Finset.cons_induction with
        | empty => exact Degrees.one.mono (by simp)
        | cons h s _ k =>
          rw [Finset.prod_cons, Finset.card_cons]
          exact (((d h).pow _).mul k).mono fun _ => by grw [(mod_cast (c h).2.le : ((c h : ℕ) : ℝ) ≤ p.m ^ 2)]; push_cast; linarith
      refine (k _).mono fun _ => ?_
      rw [Finset.card_fin]; grw [g.is_le]; push_cast; linarith [(le_div_iff₀ (by positivity)).1 z1]
  have cut : ∀ᶠ O in iteratedUpdateFilter (𝓛.late y z z) 10, 𝓛.Likely (p.ℓ ^ 2 * p.ℓ ^ q / 2) fun u => ∀ x : Bool × Fin (⌊(p.ℓ ^ 3)⁻¹⌋₊ + 1), 0 < (x.2 : ℕ) ∧ 2 * (x.2 : ℕ) * p.ℓ ^ 3 ≤ 1 →
      ProductParameters.Cuts 𝓛 { p with n, V } u x.1 ((x.2 : ℕ) * p.ℓ ^ 2 + p.τ) ((O 0).1 * Heights.prod S j (rod p.τ p.r n x.1 (x.2 * p.m + 1))) := by
    refine likely_all (ε := p.ℓ ^ 7 * p.ℓ ^ q) _ (by positivity) ?_ ?_
    · simp; grw [Nat.floor_le (by positivity)]; field_simp; linarith [p.pow_le 2 0, p.pow_le 5 0]
    rintro ⟨i, k, _⟩ ⟨k0 : 0 < k, k1 : 2 * k * p.ℓ ^ 3 ≤ 1⟩
    have e : (k * p.m + 1) * p.τ = k * p.ℓ ^ 2 + p.τ := by rw [ProductParameters.τ]; field_simp
    have a : k * p.ℓ ^ 2 + p.τ ≤ p.ℓ⁻¹ := by grw [τ1]; field_simp; linarith [p.pow_le 3 0]
    have am : k * p.ℓ ^ 2 + p.τ ≤ p.m := a.trans (by field_simp; linarith [p.le_mul 1])
    have s0 : 0 ≤ (1 + log p.r) / p.r := by positivity
    refine ((tendsto_apply_iteratedFilter (by simp : 0 < 10)).eventually (cuts (dir i) _ ⟨?_, a⟩ (rod p.τ p.r n i (k * p.m + 1)) _ ?_
      (oneDirectional_eq i _ ▸ hasSeed_grid τ n0 le_rfl (by simp)) ?_ (v i))).mono fun _ h => h.mono fun u h N M x y r r' d T c =>
        let ⟨U, J, g, n, a₁, a₂, a₃, a₄, a₅, a₆, s, l, f⟩ := h N M x y r r' d T c
        ⟨U, J, g, n, a₁, a₂, a₃, a₄, a₅, a₆, fun v i => (s v i).trans (mul_le_mul_of_nonneg_right q1 (x.mul y d).rank_pos.le),
          ⟨l.1.trans' (by gcongr (1 - ?_) * _), l.2⟩, f.trans' (by gcongr (1 - ?_) * _)⟩
    · grw [q1]; rw [show p.ℓ ^ 7 * p.ℓ⁻¹ = p.ℓ ^ 6 by field_simp]
      linarith [p.pow_le 6 2, le_mul_of_one_le_left (sq_nonneg p.ℓ) (Nat.one_le_cast.2 k0)]
    · rw [oneDirectional_eq]
      convert (plain_grid τ r n0 (Pi.single i (k * p.m) + 1)).mono (ζ' := (p.m * p.ℓ ^ 3)⁻¹ * p.τ) ?_ using 1
      · ext x; fin_cases x <;> cases i <;> simp [along, dir, e]
      refine (mul_le_mul_of_nonneg_right ?_ s0).trans (s₂.trans (by rw [ProductParameters.τ]; field_simp; linarith))
      cases i <;> simp [e] <;> linarith [p.pow_le 2 0]
    · rw [oneDirectional_eq, across_grid τ r n0]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Bool.not_ne_self i), Pi.one_apply]; push_cast
      rw [e]; grw [(by linarith : k * p.ℓ ^ 2 + p.τ ≤ 2 * p.m), s₂, (log_le_iff_le_exp (by positivity)).2 hi, ← le_self_pow₀ m1 two_ne_zero]
      rw [ProductParameters.τ]; field_simp; linarith [p.pow_le 4 0, p.pow_le 5 0, p.pow_le 6 0]
  use V
  filter_upwards [fine, cut, eventually_all.2 fun g : Fin 10 => (tendsto_apply_iteratedFilter g.2).eventually base] with O fine cut late
  refine ((fine.and cut).of_le (add_halves _).le).mem.mono fun u ⟨x, fine, cut⟩ => ⟨st u x, fun {g} l => ?_, fun {g} c a o l i k => ?_, fun i k a b => ?_⟩
  · exact ⟨(late ⟨g, by omega⟩).pos, _, (late ⟨g, by omega⟩).degrees⟩
  · exact fine ⟨g, by omega⟩ trivial (fun h => ⟨_, i h⟩, fun h => ⟨_, (k h).2⟩, o) fun h => (k h).1
  · exact cut (i, ⟨k, Nat.lt_add_one_of_le (Nat.le_floor (by dsimp only at b; field_simp; linarith))⟩) ⟨a, b⟩

end RankTwoForms.Lift.Join
