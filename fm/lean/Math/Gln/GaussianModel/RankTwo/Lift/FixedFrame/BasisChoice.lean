import Gln.GaussianModel.RankTwo.Lift.FixedFrame.LocalConstruction
import Gln.GaussianModel.RankTwo.Lift.FixedFrame.GenericBalance
import Gln.GaussianModel.RankTwo.Lift.FixedFrame.LocalTwistedBlock
import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.Parameters.BalancedFrames

set_option maxHeartbeats 1000000
noncomputable section
namespace RankTwoForms.Lift.Fixed
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass Filter Topology ValuedField Heights MeasureTheory

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

open Classical in
theorem eventually_isEventualBaseForProducts {y z d ε D} (t s) (k : Degrees S j (fun _ => d) D) (l : z + d ≤ ε) : ∀ᶠ p in 𝓛.late y z z, IsEventualBaseForProducts S j t s ε (p.1 * D) p.2 :=
  ((k.tendsto_bases l).mono_left 𝓛.sizeFilter_le_bases).eventually (Heights.eventually_isUpperBaseAt (t.image (Heights.prod S j s * ·))) |>.mono
    fun _ h => ⟨_, fun _ => Finset.mem_image_of_mem _, h⟩

private abbrev property {η q} (_ : 𝓛.Likely η q) := q

namespace Early
variable {p : MultiplicityParameters} {n : ℕ} (𝓔 : Early 𝓛 p n) {γ δ σ Λ : ℝ}

abbrev Need (n : ℕ) := Bool ⊕ Bool ⊕ Option (Fin n) ⊕ Fin n × Option Bool

def need (seed : Multiset Member) (ρ : (Bool → ℝ) → Multiset Member) (O A B : Sys (Fun E)) : Need n → ℕ × (Bool → ℝ) × Kind E :=
  letI o : Kind E := ⟨O ^ 4 * (A * (A * Heights.prod S j seed)), ρ 0⟩
  fun
  | .inl i => (1, halfFrameDegree p.σ i, 𝓔.t i)
  | .inr (.inl true) => (3, fun _ => 4, o * 𝓔.kind * (⟨A * O ^ 4, ρ (halfFrameDegree p.σ true)⟩ * ⟨A * O ^ 4, ρ (halfFrameDegree p.σ false)⟩))
  | .inr (.inl false) => (3, fun _ => 𝓔.K, o * 𝓔.c)
  | .inr (.inr (.inl k)) => (3, degree 2 (𝓔.b k), o * (𝓔.kind * 𝓔.z k))
  | .inr (.inr (.inr (k, none))) => (4, degree 0 (𝓔.a k), ⟨1, 𝓔.s k⟩)
  | .inr (.inr (.inr (k, some true))) => (4, degree 2 (𝓔.a k), ⟨1, 𝓔.s k⟩ * 𝓔.kind)
  | .inr (.inr (.inr (k, some false))) => (4, degree 2 (𝓔.a k), ⟨1, 𝓔.s k⟩ * (𝓔.kind * ⟨B * o.D * Heights.prod S j (seed + o.s), 0⟩))

structure Near (γ δ σ Λ : ℝ) : Prop where
  small : δ ∈ Set.Ioc 0 γ
  bounds : 0 < σ ∧ σ ≤ p.σ ∧ 9 * γ ≤ p.ε ∧ 1 ≤ 𝓔.K ∧ 𝓔.K + p.B + 2 ≤ Λ
  t (i) : (𝓔.t i).Near S j γ δ 2 (halfFrameDegree p.σ i)
  c : 𝓔.c.Near S j γ δ 1 fun _ => 𝓔.K
  z (k) : (𝓔.z k).Near S j γ δ 1 (degree 0 (𝓔.b k))
  s (k) : Kind.Near S j γ δ 1 (degree 0 (𝓔.a k)) ⟨1, 𝓔.s k⟩ ∧ ∀ i, σ ≤ 𝓔.a k i

variable {𝓔} in
theorem Near.need (h : 𝓔.Near γ δ σ Λ) {seed ρ O A B} (e : Degrees S j (fun _ => γ) (Heights.prod S j seed))
    (r : ∀ a : Bool → ℝ, (∀ i, a i ∈ Set.Icc 0 Λ) → Plain δ δ (fun i => a (i = 1)) (ρ a)) (o : Degrees S j (fun _ => γ) O) (a : Degrees S j (fun _ => 2 * γ) A)
    (b : Degrees S j (fun _ => 2 * γ) B) (i) : letI x := 𝓔.need seed ρ O A B i
    x.1 ∈ Set.Icc 1 9 ∧ (∀ i, x.2.1 i ∈ Set.Icc σ Λ) ∧ x.2.2.Near S j γ δ 99 x.2.1 := by
  obtain ⟨d, ⟨_, _, -, _, _⟩, t, c, z, s⟩ := h
  have ⟨⟨_, _⟩, _, _⟩ := And.intro d (And.intro p.slack.2.1 p.outer.1)
  have r₀ := r 0 (by simp; linarith)
  have k : Kind.Near S j γ δ 9 0 ⟨O ^ 4 * (A * (A * Heights.prod S j seed)), ρ 0⟩ :=
    ⟨((o.pow 4).mul (a.mul (a.mul e))).mono fun _ => by push_cast; linarith, r₀.mono (by linarith)⟩
  have l (i) : Kind.Near S j γ δ 6 (halfFrameDegree p.σ i) ⟨A * O ^ 4, ρ (halfFrameDegree p.σ i)⟩ :=
    ⟨(a.mul (o.pow 4)).mono fun _ => by push_cast; linarith, (r _ (by grind [halfFrameDegree])).mono (by linarith)⟩
  have T := ((t true).mul (t false)).mono (m := 4) (b := fun _ => 2) d (by simp [halfFrameDegree])
  rcases i with i | (_ | _) | i | ⟨i, _ | _ | _⟩ <;> refine ⟨by simp [Early.need], fun x => ?_, ?_⟩ <;> dsimp only [Early.need]
  · grind [halfFrameDegree]
  · exact (t i).mono d fun _ => rfl
  · grind
  · exact (k.mul c).mono d (by simp)
  · grind
  · exact ((k.mul T).mul ((l true).mul (l false))).mono d (by norm_num [halfFrameDegree])
  · rw [degree]; grind [𝓔.b_mem i (bif x then 1 else 0)]
  · exact (k.mul (T.mul (z i))).mono d (by simp [degree, add_comm])
  · rw [degree]; grind [𝓔.a_mem i (bif x then 1 else 0), (s i).2 (bif x then 1 else 0)]
  · exact (s i).1.mono d fun _ => rfl
  · rw [degree]; grind [𝓔.a_mem i (bif x then 1 else 0)]
  · exact ((s i).1.mul (T.mul (m := 20) (b := 0) ⟨by
      rw [prod_add]; exact ((b.mul k.1).mul (e.mul r₀.degrees)).mono fun _ => by simp; linarith, Plain.zero.mono (by positivity)⟩)).mono d (by simp [degree])
  · rw [degree]; grind [𝓔.a_mem i (bif x then 1 else 0)]
  · exact ((s i).1.mul T).mono d (by simp [degree])

open Classical in
theorem eventually_serves {V} (bases : 𝓛.HasBases) (twisted : HasTwisted 𝓛) (seeds : 𝓛.HasSeeds) (lo : 𝓛.lo ≤ 0) (hi : 0 < 𝓛.hi) (mV : MeasurableSet V)
    (vol : volume.real V ∈ Set.Ioo 0 1) (p : MultiplicityParameters) (n) (lΛ : 0 ≤ Λ) {u₀ : ℝ} (pos : 0 < u₀) : ∃ C : ℕ, ∃ π > 0, ∀ (𝓔 : Early 𝓛 p n) {γ δ σ ζ H} t, 0 < ζ →
    Sounds 𝓛 σ Λ (p.ε * p.θ) (p.τ ^ 2) ζ π γ δ → 𝓔.Near γ δ σ Λ → (∀ i, 𝓛.HasSize i H 𝓔.T.whole) → 𝓛.Likely ((n + 1) * (π + π)) 𝓔.FramesBalancedAt →
      ∀ᶠ Θ : ℝ in atTop, ∃ Q W Y x y, Disjoint 𝓔.U Q ∧ IsLift p.ε (Θ ^ C) 𝓔.κ 𝓔.T Q W Y ∧ 0 < y ∧ legCube x y ⊆ legBox 0 u₀ ∧ 1 ≤ y * Θ ^ C ∧
        ∃ G, volume.real (legCube x y \ G) ≤ p.ε * third y ∧ ∀ u ∈ G, 𝓔.Serves V t Θ Q W Y u := by
  obtain ⟨⟨_, _, _, -, -, _, -, _, _, _⟩, -, -, _, _, _, _, -⟩ := And.intro p.outer p.inner
  obtain ⟨C, h⟩ := exists_stages (Λ := p.Λ) (θ₀ := p.ε * p.θ) (e := p.τ ^ 2) (e₁ := p.e₁) twisted seeds lo hi mV vol Λ
    ⟨by linarith, lΛ, by positivity, by nlinarith, by positivity, by linarith, by linarith⟩
  obtain ⟨x, h, ⟨_, _⟩, -, x₁⟩ := (h.and ((eventually_small u₀).and (eventually_small 𝓛.hi))).exists
  obtain ⟨C₁, _, size⟩ := eventually_size 𝓛
  have _ := 𝓛.vol_pos; have _ := third_pos (half_pos ‹0 < x›)
  obtain ⟨π, π₀, π₁⟩ := (eventually_small (p.ε / 4 * third (x / 2) / ((2 * n + 3 + Fintype.card (Need n)) * 𝓛.vol))).exists
  rw [le_div_iff₀ (by positivity)] at π₁
  refine ⟨2 * ((C + 1) * 48), π, π₀, fun 𝓔 γ δ σ ζ H t _ sounds near sized early => ?_⟩
  have ⟨⟨_, _⟩, _, _, _, _, _⟩ := And.intro near.small near.bounds
  have large (c : ℝ) : ∀ᶠ Θ : ℝ in atTop, c ≤ Θ := eventually_ge_atTop c
  filter_upwards [large 1, large (99 / p.ε), (tendsto_id.const_mul_atTop (by positivity : 0 < 99 / p.ε)).eventually <| (h δ ⟨‹_›, by linarith⟩).and <|
    (large (H ⊔ C₁ ⊔ 2 * (𝓔.κ * 𝓔.T.rank) ⊔ 4 / (p.τ ^ 2) ^ 3 ⊔ 999)).and <| tendsto_inv_atTop_zero.eventually_le_const
      (by positivity : 0 < π ⊓ x / 2 ⊓ ζ * (σ * σ) / 2 ⊓ p.ε / 28 / 𝓛.vol)] with Θ' Θ₁ Θ₂ h
  dsimp only [id] at h
  generalize eΘ : 99 / p.ε * Θ' = Θ at h
  simp only [sup_le_iff, le_inf_iff] at h
  obtain ⟨⟨w, ⟨w₀, _⟩, G, w₁, likely, h⟩, ⟨⟨⟨⟨_, _⟩, _⟩, Θ₃⟩, _⟩, ⟨⟨_, _⟩, _⟩, Θ₄⟩ := h
  have lL : Θ ≤ Θ ^ (C + 1) := le_self_pow₀ (by linarith) (by simp)
  have lC : (Θ ^ (C + 1)) ^ 48 ≤ Θ' ^ (2 * ((C + 1) * 48)) := by rw [← pow_mul, pow_mul Θ']; gcongr; grw [← eΘ, Θ₂, sq]
  obtain ⟨z, h, sounds, ⟨z₀, z₁⟩, -, z₂⟩ := (h.and (sounds.and ((eventually_small γ (by linarith)).and (eventually_small (p.τ ^ 2))))).exists
  obtain ⟨y, y₀, _⟩ := bases z z₀ z z₀
  obtain ⟨⟨b, ρ, list, ⟨b₁, b₂⟩, oneDirectionalDecomposition, h⟩, seed, s₁, s₂, sounds⟩ := And.intro (h y y₀) (sounds y y₀)
  have db : Degrees S j (fun _ => γ) _ := b₁.degrees.mono (by simpa)
  have ds : Degrees S j (fun _ => γ) _ := s₁.degrees.mono (by simp)
  let N (O : ℕ → Sys (Fun E) × ℝ) := 𝓔.need seed ρ (O 0).1 ((O 1).1 * Heights.prod S j b) ((O 3).1 * Heights.prod S j b)
  let X (O) := (N O (.inr (.inl true))).2.2.D * Heights.prod S j (seed + (N O (.inr (.inl true))).2.2.s)
  have h₁ (i) : ∀ᶠ O in iteratedUpdateFilter (𝓛.late y z z) 10, _ := eventually_iterated_sequence (g := (N (fun _ => (1, 1)) i).1)
    (by rcases i with i | (_ | _) | i | ⟨i, _ | _ | _⟩ <;> simp [N, need])
    (fun O O' x e => by rcases i with i | (_ | _) | i | ⟨i, _ | _ | _⟩ <;> simp (disch := norm_num [N, need]) only [N, need, e] <;> exact id)
    fun O => sounds (N O i).2.1 (N O i).2.2 ⟨(O 0).1 ^ 4, ρ (N O i).2.1⟩ (Heights.prod S j b)
  have h₂ := eventually_iterated_short_prod Prod.fst (g := 3) (n := 10) (by simp) 12 fun s => (eventually_all_finset (s ×ˢ s ×ˢ s ×ˢ list)).2 fun a _ =>
    𝓛.eventually_isUpperBaseAt_legs (y := y) (z := z) {Heights.prod S j b * X (fun k => (if k = 0 then a.1 else a.2.1, 1)) * (a.2.2.1 * a.2.2.2)}
  have h₃ := tendsto_apply_iteratedFilter (g := 4) (n := 10) (by simp) |>.eventually <| eventually_all.2 fun k => (eventually_all_finite [t, t.image (𝓔.T.whole * ·)].finite_toSet).2
    fun t _ => eventually_isEventualBaseForProducts (𝓛 := 𝓛) (y := y) (z := z) (ε := p.ε) t (𝓔.s k) (db.mul ds) (by linarith)
  have h₄ := (eventually_all_finite (Set.finite_lt_nat 10)).2 fun g l => (tendsto_apply_iteratedFilter l).eventually ((𝓛.eventually_isUpperBaseAt_legs (y := y) (z := z) ∅).and 𝓛.eventually_hasSize)
  obtain ⟨O, h, h₁, ⟨s, mem, h₂⟩, h₃, h₄⟩ := (h.and ((eventually_all.2 h₁).and (h₂.and (h₃.and h₄)))).exists
  have dO (g) (l : g < 10) := (h₄ g l).1.degrees.mono fun _ => z₁
  have dβ (g l) := ((dO g l).mul db).mono (b := fun _ => 2 * γ) fun _ => (two_mul γ).ge
  have ok := near.need ds (fun a l => (oneDirectionalDecomposition a l).1) (dO 0 (by simp)) (dβ 1 (by simp)) (dβ 3 (by simp))
  replace h₁ (i) : Sound 𝓛 (p.ε * p.θ) (p.τ ^ 2) ζ π ((O (N O i).1).1 * Heights.prod S j b, (O (N O i).1).2) seed (N O i).2.1 (N O i).2.2 ⟨(O 0).1 ^ 4, ρ (N O i).2.1⟩ := by
    rw [show (N O i).1 = (N (fun _ => (1, 1)) i).1 by rcases i with i | (_ | _) | i | ⟨i, _ | _ | _⟩ <;> rfl]
    exact h₁ i (ok i).2.1 (ok i).2.2 ⟨((dO 0 (by simp)).pow 4).mono fun _ => by push_cast; linarith,
      (oneDirectionalDecomposition _ fun k => ⟨‹0 < σ›.le.trans ((ok i).2.1 k).1, ((ok i).2.1 k).2⟩).1.mono (by linarith)⟩ db
  obtain ⟨v, m, window⟩ := exists_window (c := p.ε / 4) (likely.and (early.and (.all fun i => (h₁ i).2))) lo x₁ w₀ (by linarith) (by positivity)
    (by grw [‹Θ⁻¹ ≤ π›]; linarith)
  obtain ⟨𝒲, ⟨⟨eO, eρ, eβ⟩, dB, u, u₁, u₂, A, u₃, eB⟩, lM, d, at₁, at₂⟩ := h v m 𝓔.sites (𝓔.countable.union 𝓔.is_T.1.countable |>.union 𝓔.is_C.1.countable)
    fun u => ∀ i, property (h₁ i).2 u
  have _ := 𝒲.numbers
  have tame (i) (F) (f : Based F (𝒲.base (N O i).1) (⟨1, seed⟩ * (N O i).2.2)) : 𝒲.Tamed (N O i).1 (N O i).2.1 F := by
    obtain ⟨l, a, -⟩ := ok i
    have q (k) : 0 < (N O i).2.1 k := ‹0 < σ›.trans_le (a k).1
    have e := f.is
    simp only [mul_D, mul_s, one_mul, eβ] at e
    refine ⟨e.1, mul_pos (mul_pos (q _) (q _)) (𝒲.κ_pos l.2), by rw [Form.whole, e.eq, (eβ _).2]; exact (h₁ i).1,
      fun k => (eβ _).2 ▸ ((at₁ _ _ k).1 i).1 _ (e.reduces _), fun k r => ?_⟩
    obtain ⟨M, F, m, f, d, rfl⟩ := f
    exact 𝒲.linked (ζ := ζ) k (by simpa only [eβ, eO, eρ, mul_D, mul_s, one_mul] using ((at₁ _ _ k).1 i).2) l (fun k => ⟨q k, r k⟩)
      (by grw [← mul_le_mul (a true).1 (a false).1 (by positivity) (q _).le]; linarith [(at₁ _ _ k).2.1]) m f d
  have eN : N O = 𝓔.need seed 𝒲.pair 𝒲.O (𝒲.base 1) (𝒲.base 3) := by simp only [N, eO, eρ, eβ]
  have roof : (∀ i, 𝓛.HasSize i ((Θ ^ (C + 1)) ^ 36) (𝒲.base 3 * X O)) ∧ (𝒲.base 3 * X O * 𝒲.B.sys).hull (surface S j).const
      ((2 * 𝒲.H ^ 2) ^ 2 / (p.τ ^ 2) ^ 3 * 𝒲.κ 3) ≤ 14 * p.τ ^ 2 * ((2 * 𝒲.H ^ 2) ^ 2 / (p.τ ^ 2) ^ 3 * 𝒲.κ 3) := by
    simp only [eβ]
    refine ⟨fun i => ?_, ?_⟩
    · have β (g) (l : g < 10) := ((h₄ g l).2 i).mul (b₂ i)
      have r (a l) := (((h₄ 0 (by simp)).2 i).pow 4).mul ((oneDirectionalDecomposition a l).2 i)
      have s := (β 1 (by simp)).mul (size (H := Θ) s₁ (by nlinarith only [s₂, ‹1 ≤ C₁›, ‹C₁ ≤ Θ›]) i)
      have h (k) := s.mul ((β 1 (by simp)).mul (r (halfFrameDegree p.σ k) fun x => ⟨‹0 < σ›.le.trans ((ok (.inl k)).2.1 x).1, ((ok (.inl k)).2.1 x).2⟩))
      convert ((β 3 (by simp)).mul (r 0 (by simpa)) |>.mul (sized i) |>.mul (h true) |>.mul (h false)).mono (H' := (Θ ^ (C + 1)) ^ 36) (by
        grw [← pow_le_pow_right₀ (show 1 ≤ Θ ^ (C + 1) by linarith) (show 2 ≤ 36 by simp), sq (Θ ^ _),
          ← mul_le_mul_of_nonneg_right (‹999 ≤ Θ›.trans lL) (show 0 ≤ Θ ^ (C + 1) by linarith)]
        push_cast; linarith) using 1
      simp only [X, N, need, Form.whole, 𝓔.is_T.eq, mul_D, mul_s, prod_add]
      ac_rfl
    · have l := h₂ (_, _, _, A) <| Finset.mk_mem_product (mem {0} (by simp) (by simp)) <| Finset.mk_mem_product (mem {1} (by simp) (by simp)) <|
        Finset.mk_mem_product (mem u u₁ u₂) u₃
      simp only [Multiset.map_singleton, Multiset.prod_singleton, ← eB] at l
      have ⟨d, e⟩ := (ok (.inr (.inl true))).2.2
      have _ : 𝒲.H ≤ 𝒲.H ^ 2 := le_self_pow₀ (by linarith) (by simp)
      rw [mul_assoc (O 3).1, mul_assoc (O 3).1]
      exact hull_le_of_degrees l (Finset.mem_singleton_self _) (((db.mul (d.mul (prod_add S j seed _ ▸ ds.mul e.degrees))).mul dB).mono fun _ => by dsimp only [need]; linarith)
        (by linarith) z₂ (by linarith)
  simp only [X, eN, ← mul_assoc (𝒲.base 3)] at roof tame
  obtain ⟨Q, W, Y, dQ, h⟩ := 𝓔.exists_lift 𝒲 (V := V) (t := t) (Θ' := Θ') (seed := seed) rfl
    ⟨fun i => tame (.inl i), tame (.inr (.inl true)), fun k => tame (.inr (.inr (.inl k))), tame (.inr (.inl false)),
      fun k => have t (x) := tame (.inr (.inr (.inr (k, x)))); ⟨t none, t true, t false⟩⟩ d (by rw [← eΘ]; field_simp) (by linarith) (by linarith)
    ⟨by have := 𝒲.H_pos; positivity, by
      have := 𝒲.H_pos
      grw [pow_add 𝒲.H 5 4, ← le_self_pow₀ (show 1 ≤ 𝒲.H by linarith) (show 5 ≠ 0 by simp),
        ← mul_le_mul_of_nonneg_right (Θ₃.trans (show Θ ≤ 𝒲.H by linarith)) (by positivity : 0 ≤ 𝒲.H ^ 4)]
      exact le_of_eq (by ring)⟩ roof (fun k t m => by simpa only [eβ, mul_assoc (O 4).1] using h₃ k t m) fun u 𝒦 k => (at₁ u 𝒦 k).2.2
  have w₂ := third_pos w₀
  have bad := window (at₂.and h) (by
    have : 0 < Θ := by linarith
    grw [← lM, div_div_eq_mul_div, div_eq_mul_inv (third w), div_eq_mul_inv (3 * third w), Θ₄]
    exact le_of_eq (by field_simp; ring))
  generalize eG : {u | u ∈ legCube v w ∧ _ ∧ _} = G at bad
  have good (u) (m : u ∈ G) := by
    obtain ⟨m, ⟨a, b, c⟩, d, e⟩ := eG ▸ m
    exact e _ (d m a c).choose_spec b
  obtain ⟨u, i⟩ : G.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => by
    grw [e, Set.sdiff_empty, ← third_le_legCube w₀.le] at bad; nlinarith only [bad, w₂, ‹p.ε ≤ 1›]
  have lift := (good u i).1
  exact ⟨Q, W, Y, v, w, dQ, { lift with costs := lift.costs.mono (by gcongr) }, w₀, (legCube_subset m).trans (legBox_mono le_rfl ‹_›),
    by grw [← lC, ← le_self_pow₀ (show 1 ≤ Θ ^ (C + 1) by linarith) (by simp), w₁], G, by linarith [mul_pos ‹0 < p.ε› w₂], fun u m => (good u m).2⟩

end Early
end RankTwoForms.Lift.Fixed
