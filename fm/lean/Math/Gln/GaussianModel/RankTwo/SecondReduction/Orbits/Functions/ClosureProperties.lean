import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.MaximumPrinciple

noncomputable section
namespace RankTwoForms.Integers.Orbits.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology Finset

variable {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Polys τ F} {𝔸 : Type} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

def rankOf (A : Angle × 𝔸 → F.Sub ι) : ℝ := limUnder (most 𝔸) fun z => rk (A z)

instance [Infinite 𝔸] : (most 𝔸).NeBot := NeBot.comap_of_surj inferInstance Prod.snd_surjective

variable [Zero 𝔸] (Z : Cover 𝒜 𝔸)

structure Inside (b : ℝ) (A : Angle × 𝔸 → F.Sub ι) (c : ℕ → ℝ) (H : ∀ v, ℕ → F.Sub (Fin v × ι)) : Prop where
  nonneg : 0 ≤ b
  off (z) : On 𝒜.sitesᶜ (A z)
  steady : Steady A
  tendsto : Tendsto (fun z => rk (A z)) (most 𝔸) (𝓝 (rankOf A))
  out : ∀ v > (0 : ℕ), ∀ η > 0, ∀ᶠ i in grid, ∃ Γ, Z.Fits i η Γ (fun θ a => A (θ, a)) ∧ v * rankOf A ≤ rk Γ + b + η ∧ Γ ≤ H v i.1 ∧ exc (H v i.1) Γ ≤ c v + η

def Sections (b : ℝ) (A : Angle × 𝔸 → F.Sub ι) : Prop := ∃ c H, Z.Inside b A c H

variable {Z} {A B : Angle × 𝔸 → F.Sub ι} {b b' ρ : ℝ} {c c' : ℕ → ℝ} {H H' : ∀ v, ℕ → F.Sub (Fin v × ι)}

namespace Fits
variable {v : ℕ} {i : ℕ × ℝ} {ξ ξ' : ℝ} {Γ Γ' : F.Sub (Fin v × ι)} {X Y : Adele → 𝔸 → F.Sub ι}

theorem inf (h : Z.Fits i ξ Γ X) (k : Z.Fits i ξ' Γ' Y) (o : ∀ θ a, On 𝒜.sitesᶜ (X θ a)) (o' : ∀ θ a, On 𝒜.sitesᶜ (Y θ a)) :
    Z.Fits i (ξ + ξ') (Γ ⊓ Γ') fun θ a => X θ a ⊓ Y θ a := by
  filter_upwards [h, k] with a h k
  rw [Z.cond_inf (o · a) (o' · a)]; exact (excess_inf_inf ..).trans (by linarith)

theorem sup (h : Z.Fits i ξ Γ X) (k : Z.Fits i ξ' Γ' Y) : Z.Fits i (ξ + ξ') (Γ ⊔ Γ') fun θ a => X θ a ⊔ Y θ a := by
  filter_upwards [h, k] with a h k
  exact (excess_mono₃ le_rfl (sup_le (Z.glue_mono fun _ => right_mono le_sup_left) (Z.glue_mono fun _ => right_mono le_sup_right))).trans
    ((excess_sup_sup ..).trans (by linarith))

theorem map (h : Z.Fits i ξ Γ X) (f : Mat ι κ) : Z.Fits i ξ (Γ.map (f.right _)) fun θ a => (X θ a).map f :=
  Eventually.mono h fun _ h => (excess_mono₃ le_rfl ((Z.map_glue_le f).trans (Z.glue_mono fun _ => (right_map ..).ge))).trans ((excess_map_le₃ ..).trans h)

theorem const (Y : F.Sub ι) : Z.Fits i 0 (Y.right (Fin v)) fun _ _ => Y := .of_forall fun _ => by rw [excess_eq_zero₂.2 (Z.le_glue fun _ => le_rfl), zero_mul]

end Fits

namespace Inside

theorem mono (h : Z.Inside b A c H) (l : b ≤ b') (k : c ≤ c') : Z.Inside b' A c' H := ⟨h.1.trans l, h.2, h.3, h.4, fun v p η q =>
  (h.out v p η q).mono fun _ ⟨Γ, f, r, s, e⟩ => ⟨Γ, f, by linarith, s, by linarith [k v]⟩⟩

theorem congr (h : Z.Inside b A c H) (e : ∀ v, ∀ d > 0, H' v d = H v d) : Z.Inside b A c H' := ⟨h.1, h.2, h.3, h.4, fun v p η q => by
  filter_upwards [h.out v p η q, eventually_fine p] with i h k; rwa [e _ _ k.1]⟩

variable [Infinite 𝔸]

theorem of_pair {B : Angle × 𝔸 → F.Sub κ} (b0 : 0 ≤ b) (o : ∀ z, On 𝒜.sitesᶜ (A z)) (o' : ∀ z, On 𝒜.sitesᶜ (B z)) (s : Steady A) (s' : Steady B)
    (t : ∀ η > 0, ∀ᶠ z in most 𝔸, rk (A z) + rk (B z) ≤ ρ + η)
    (h : ∀ v > (0 : ℕ), ∀ η > 0, ∀ᶠ i in grid, ∃ (Γ : _) (Γ' : F.Sub (Fin v × κ)), Z.Fits i η Γ (fun θ a => A (θ, a)) ∧ Z.Fits i η Γ' (fun θ a => B (θ, a)) ∧
      v * ρ ≤ rk Γ + rk Γ' + b + η ∧ Γ ≤ H v i.1 ∧ exc (H v i.1) Γ ≤ c v + η) : Z.Inside b A c H := by
  have other {l} (f : ∀ η > 0, ∃ᶠ z in most 𝔸, l - η ≤ rk (A z)) : ∀ v > (0 : ℕ), ∀ η > 0, ∀ᶠ i in grid,
      ∃ Γ, Z.Fits i η Γ (fun θ a => A (θ, a)) ∧ v * l ≤ rk Γ + b + η ∧ Γ ≤ H v i.1 ∧ exc (H v i.1) Γ ≤ c v + η := fun v p η q => by
    obtain ⟨ξ, k, ξ0, hξ⟩ := ((Z.caps (l := ρ - l) o' s' (fun η q => ((f _ (half_pos q)).and_eventually (t _ (half_pos q))).mono
      fun _ h => by linarith [h.1, h.2]) p (half_pos q)).and (eventually_small 2 q)).exists
    filter_upwards [k, h v p ξ ξ0, eventually_fine p] with i k ⟨Γ, Γ', f, f', r, l, e⟩ z
    exact ⟨Γ, f.mono z.2.1.le (by linarith) le_rfl, by linarith [k.rk_le f'], l, by linarith⟩
  obtain ⟨l, t⟩ : ∃ l, Tendsto (fun z => rk (A z)) (most 𝔸) (𝓝 l) := by
    refine tendsto_of_no_upcrossings dense_univ (fun x _ y _ l ⟨f, g⟩ => ?_) (isBoundedUnder_of ⟨_, fun _ => rk_le_card _⟩) (isBoundedUnder_of ⟨_, fun _ => rk_nonneg _⟩)
    obtain ⟨v, p, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 l)).eventually_gt_atTop (b + 2))).exists
    obtain ⟨ξ, k, ξ0, hξ⟩ := ((Z.caps (l := x) o s (fun _ _ => f.mono fun _ _ => by linarith) p one_pos).and (eventually_small 1 one_pos)).exists
    obtain ⟨i, k, Γ, f, r, -⟩ := (k.and (other (l := y) (fun _ _ => g.mono fun _ _ => by linarith) v p ξ ξ0)).exists
    linarith [k.rk_le f]
  have t := tendsto_nhds_limUnder ⟨l, t⟩
  exact ⟨b0, o, s, t, other fun η q => (t.eventually_const_le (sub_lt_self _ q)).frequently⟩

theorem const {X : F.Sub ι} (o : On 𝒜.sitesᶜ X) : Z.Inside 0 (fun _ => X) 0 fun v _ => X.right (Fin v) := by
  have e : rankOf (fun _ : _ × 𝔸 => X) = rk X := tendsto_const_nhds.limUnder_eq
  exact ⟨le_rfl, fun _ => o, .of_snd fun _ => X, e ▸ tendsto_const_nhds, fun v p η q => (eventually_fine p).mono fun i z =>
    ⟨_, (Fits.const X).mono z.2.1.le q.le le_rfl, by simp [e, q.le]⟩⟩

theorem inf_and_sup (h : Z.Inside b A c H) (k : Z.Inside b' B c' H') : Z.Inside (b + b') (fun z => A z ⊓ B z) (c + c') (fun v d => H v d ⊓ H' v d) ∧
    Z.Inside (b + b') (fun z => A z ⊔ B z) (c + c') fun v d => H v d ⊔ H' v d := by
  have o z := Class.inf _ (h.off z) (k.off z); have o' z := Class.sup _ (h.off z) (k.off z)
  have s := h.steady.map₂ k.steady (· ⊓ ·) dist_inf_inf; have s' := h.steady.map₂ k.steady (· ⊔ ·) dist_sup_sup
  refine ⟨of_pair (ρ := rankOf A + rankOf B) (add_nonneg h.1 k.1) o o' s s' ?a ?b, of_pair (ρ := rankOf A + rankOf B) (add_nonneg h.1 k.1) o' o s' s ?c ?d⟩
  case a | c => exact fun η q => ((h.tendsto.add k.tendsto).eventually_le_const (lt_add_of_pos_right _ q)).mono fun z _ => by linarith [rk_sup_add_inf (A z) (B z)]
  all_goals
    intro v p η q
    filter_upwards [h.out v p _ (half_pos q), k.out v p _ (half_pos q)] with i ⟨Γ, f, r, l, e⟩ ⟨Γ', f', r', l', e'⟩
    have a := f.inf f' (fun _ _ => h.off _) fun _ _ => k.off _
    have a' := f.sup f'
    have := rk_sup_add_inf Γ Γ'
    rw [add_halves] at a a'
  · exact ⟨_, _, a, a', by linarith, inf_le_inf l l', (excess_inf_inf ..).trans (by dsimp; linarith)⟩
  · exact ⟨_, _, a', a, by linarith, sup_le_sup l l', (excess_sup_sup ..).trans (by dsimp; linarith)⟩

theorem map (h : Z.Inside b A c H) (f : Mat ι κ) : Z.Inside b (fun z => (A z).map f) c fun v d => (H v d).map (f.right _) := by
  have o : On 𝒜.sitesᶜ (Lin.Sub.ker f : F.Sub ι) := Class.comap _ (Class.bot _)
  refine of_pair (ρ := rankOf A) h.1 (fun z => Class.map _ (h.off z)) (fun z => Class.inf _ (h.off z) o) (h.steady.map _ (dist_map_le f))
    (h.steady.map₂ (.of_snd fun _ => Lin.Sub.ker f) (· ⊓ ·) dist_inf_inf)
    (fun η q => (h.tendsto.eventually_le_const (lt_add_of_pos_right _ q)).mono fun z _ => by linarith [rk_exact f (A z)]) fun v p η q => ?_
  filter_upwards [h.out v p η q] with i ⟨Γ, a, r, l, e⟩
  exact ⟨_, _, a.map f, add_zero η ▸ a.inf (.const _) (fun _ _ => h.off _) fun _ _ => o,
    by rw [right_comap, right_bot]; linarith [rk_exact (f.right _) Γ], Lin.Sub.map_mono _ l, (excess_map_le₃ ..).trans e⟩

omit [Infinite 𝔸] [Zero 𝔸] in
theorem _root_.RankTwoForms.Integers.Orbits.Cover.Steady.of_near (h : Steady A) (t : ∀ η > 0, ∀ᶠ z in most 𝔸, dist (A z) (B z) ≤ η) : Steady B := fun η q => by
  filter_upwards [h (η / 3) (by positivity)] with δ h
  filter_upwards [h, eventually_most.1 (t (η / 3) (by positivity))] with a h t θ θ' n
  linarith [h θ θ' n, t θ, t θ', dist_triangle4 (B (θ, a)) (A (θ, a)) (A (θ', a)) (B (θ', a)), dist_comm (B (θ, a)) (A (θ, a))]

theorem of_le (b0 : 0 ≤ b) (o : ∀ z, On 𝒜.sitesᶜ (A z)) (s : Steady A) (t : ∀ η > 0, ∀ᶠ z in most 𝔸, rk (A z) ≤ ρ + η)
    (h : ∀ v > (0 : ℕ), ∀ η > 0, ∀ᶠ i in grid, ∃ Γ, Z.Fits i η Γ (fun θ a => A (θ, a)) ∧ v * ρ ≤ rk Γ + b + η ∧ Γ ≤ H v i.1 ∧ exc (H v i.1) Γ ≤ c v + η) :
    Z.Inside b A c H := by
  refine of_pair (ρ := ρ) (B := fun _ => (⊥ : F.Sub ι)) b0 o (fun _ => Class.bot _) s (.of_snd fun _ => ⊥) (by simpa only [rk_bot, add_zero]) fun v p η q => ?_
  filter_upwards [h v p η q, eventually_fine p] with i ⟨Γ, f, r⟩ z
  exact ⟨Γ, ⊥, f, (Fits.const ⊥).mono z.2.1.le q.le bot_le, by rwa [rk_bot, add_zero]⟩

omit [Infinite 𝔸] in
theorem _root_.RankTwoForms.Integers.Orbits.Cover.Fits.of_near {v : ℕ} {i : ℕ × ℝ} {ξ η} {Γ : F.Sub (Fin v × ι)} {X Y} (h : Z.Fits i ξ Γ X) (z : 0 < i.1 ∧ 0 < i.2 ∧ i.2 ≤ v)
    (o : ∀ θ a, On 𝒜.sitesᶜ (X θ a)) (o' : ∀ θ a, On 𝒜.sitesᶜ (Y θ a)) (n : ∀ᶠ a in cofinite, ∀ θ ∈ Adele.cell 1, exc (X θ a) (Y θ a) ≤ η) :
    Z.Fits i (ξ + η) Γ Y := by
  filter_upwards [h, n] with a h n
  have := (Z.excess_cond_le_mul_avg (a := a) (o · a) (o' · a) z.1 z.2.1.le z.2.2).trans (mul_le_mul_of_nonneg_left (avg_le z.1 n) z.2.1.le)
  exact (excess_triangle₄ ..).trans ((add_le_add h this).trans_eq (by ring))

theorem of_near (h : Z.Inside b A c H) (o : ∀ z, On 𝒜.sitesᶜ (B z)) (t : ∀ η > 0, ∀ᶠ z in most 𝔸, dist (A z) (B z) ≤ η) : Z.Inside b B c H := by
  refine of_le (ρ := rankOf A) h.1 o (h.steady.of_near t) (fun η q => ?_) fun v p η q => ?_
  · filter_upwards [t _ (half_pos q), h.tendsto.eventually_le_const (lt_add_of_pos_right _ (half_pos q))] with z _ _
    linarith [neg_le_of_abs_le (abs_rk_sub_le (A z) (B z))]
  filter_upwards [h.out v p _ (half_pos q), eventually_fine p] with i ⟨Γ, f, r, l, e⟩ z
  exact ⟨Γ, add_halves η ▸ f.of_near z (fun _ _ => h.off _) (fun _ _ => o _)
    ((eventually_most.1 (t _ (half_pos q))).mono fun _ h _ _ => (excess_le_dist₂ ..).trans (h _)), by linarith, l, by linarith⟩

end Inside

omit [Tensor F] in
theorem comap_eq_map (X : F.Sub ι) (f : Mat κ ι) : ((X.map .inr ⊔ Lin.Sub.map .inl ⊤) ⊓ relOfMat f).map .fst = X.comap f := by
  have : X.map .inr ⊔ Lin.Sub.map .inl ⊤ = X.comap (.snd : Mat (κ ⊕ ι) ι) :=
    (sup_le (map_le_iff.2 fun x => by simp) (map_le_iff.2 fun x => by simp)).antisymm fun x m =>
      Lin.Sub.mem_sup.2 ⟨_, ⟨_, m, rfl⟩, _, ⟨Mat.fst.app x, trivial, rfl⟩, by ext (_ | _) <;> simp⟩
  rw [this]; exact relPreimage_relOfMat ..

namespace Sections

theorem nonneg : Z.Sections b A → 0 ≤ b | ⟨_, _, h⟩ => h.nonneg
theorem off : Z.Sections b A → ∀ z, On 𝒜.sitesᶜ (A z) | ⟨_, _, h⟩ => h.off
theorem steady : Z.Sections b A → Steady A | ⟨_, _, h⟩ => h.steady
theorem tendsto : Z.Sections b A → Tendsto (fun z => rk (A z)) (most 𝔸) (𝓝 (rankOf A)) | ⟨_, _, h⟩ => h.tendsto

theorem out : Z.Sections b A → ∀ v > (0 : ℕ), ∀ η > 0, ∀ᶠ i in grid, ∃ Γ : F.Sub (Fin v × ι), Z.Fits i η Γ (fun θ a => A (θ, a)) ∧ v * rankOf A ≤ rk Γ + b + η
  | ⟨_, _, h⟩, v, p, η, q => (h.out v p η q).mono fun _ h => h.imp fun _ h => ⟨h.1, h.2.1⟩

theorem mono : Z.Sections b A → b ≤ b' → Z.Sections b' A | ⟨_, _, h⟩, l => ⟨_, _, h.mono l le_rfl⟩

variable [Infinite 𝔸]

theorem of_le (b0 : 0 ≤ b) (o : ∀ z, On 𝒜.sitesᶜ (A z)) (s : Steady A) (t : Tendsto (fun z => rk (A z)) (most 𝔸) (𝓝 ρ))
    (h : ∀ v > (0 : ℕ), ∀ η > 0, ∀ᶠ i in grid, ∃ Γ : F.Sub (Fin v × ι), Z.Fits i η Γ (fun θ a => A (θ, a)) ∧ v * ρ ≤ rk Γ + b + η) : Z.Sections b A :=
  ⟨fun v => Nat.card (Fin v × ι), fun _ _ => ⊤, .of_le b0 o s (fun _ q => t.eventually_le_const (lt_add_of_pos_right _ q)) fun v p η q =>
    (h v p η q).mono fun _ h => h.imp fun Γ h => ⟨h.1, h.2, le_top, by rw [corank_eq]; linarith [rk_nonneg Γ]⟩⟩

theorem const {X : F.Sub ι} (o : On 𝒜.sitesᶜ X) : Z.Sections 0 fun _ => X := ⟨_, _, .const o⟩
theorem inf : Z.Sections b A → Z.Sections b' B → Z.Sections (b + b') fun z => A z ⊓ B z | ⟨_, _, h⟩, ⟨_, _, k⟩ => ⟨_, _, (h.inf_and_sup k).1⟩
theorem sup : Z.Sections b A → Z.Sections b' B → Z.Sections (b + b') fun z => A z ⊔ B z | ⟨_, _, h⟩, ⟨_, _, k⟩ => ⟨_, _, (h.inf_and_sup k).2⟩
theorem map (f : Mat ι κ) : Z.Sections b A → Z.Sections b fun z => (A z).map f | ⟨_, _, h⟩ => ⟨_, _, h.map f⟩

theorem comap (f : Mat κ ι) (h : Z.Sections b A) : Z.Sections b fun z => (A z).comap f := by
  simpa only [comap_eq_map, add_zero] using
    (((h.map .inr).sup (const (X := Lin.Sub.map .inl ⊤) (by in_class))).inf (const (Class.relOfMat _ (f := f)))).map .fst

theorem of_near : Z.Sections b A → (∀ z, On 𝒜.sitesᶜ (B z)) → (∀ η > 0, ∀ᶠ z in most 𝔸, dist (A z) (B z) ≤ η) → Z.Sections b B
  | ⟨_, _, h⟩, o, t => ⟨_, _, h.of_near o t⟩

end Sections
end RankTwoForms.Integers.Orbits.Cover
