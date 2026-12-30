import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.ConstantDensity

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d e : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E₀ E : Stage F} (K : Rounding F.first) {Δ : Deform F}
  {g : Point} (π : ∀ n, Shifted (E.M n) 0) {δ ε : ℝ} {C : ℚ≥0 → ℝ} {a b : ℚ≥0}

theorem deg_smul (b : ℚ≥0) (g : Point) (n) : F.deg (b • g) n = (b : ℝ) • F.deg g n := by simp [Frame.deg, smul_sum, mul_smul]

theorem convex_add (g n) {D : Deg H} (c : IsConvex D.1) : IsConvex (F.deg g n + D).1 := Divisors.add_mem (F.convex_deg g n) c

theorem halves : (2⁻¹ + 2⁻¹ : ℚ≥0) = 1 := by norm_num

theorem apex_slow (a s t) : apex a s + Dir.slow.by t = apex a (s + t) := by simp [apex, Pi.single_add, add_assoc]

theorem apex_one (a b t) : apex a t + Dir.one.by b = apex (a + b) t := by simp only [apex, Dir.by, Pi.single_add]; abel

def proj : E.Endo 0 := ⟨fun _ => 0, Frame.tiny_zero.congr, π⟩

def part : (K.on E).Sub := summand fun n => (π n).pow _

def crown : (K.on E).Part := principal (part K π) ⊔ (K.family E).bot

theorem crown_eq : crown K π = ((proj π).pow K.toMult).map ⊤ ⊔ (K.family E).bot := by rw [← principal_top, Endo.map_principal]; rfl

def breadth (n : ι) (a : Deg H) : ℝ := xs ((π n).app a a).range ⊥ / E.unit n

variable (Δ) in
def IsLinear : Prop := ∀ {κ : Type} [Fintype κ] {E : κ → Stage F} {π : ∀ i n, Shifted ((E i).M n) 0} {g : κ → Point} {s : κ → ℝ}, (∀ i, IsProj (π i)) →
  (∀ i, (K.family (E i)).Has (g i)) → (∀ i j, g i .slow = g j .slow) →
    (∀ n (D : Deg H), IsConvex D.1 → ∑ i, s i * breadth (π i) n (F.deg (g i) n + D) = 0) →
    ∀ u, ∑ i, s i * whole Δ (K.family (E i)) (g i) u (crown K (π i)) = 0

variable (E₀) in
structure IsLike : Prop where
  isProj : IsProj π
  eq (n : ι) {a : Deg H} : IsConvex a.1 → breadth π n a = dim (E₀.M n) a / E₀.unit n

variable {π}

theorem IsProj.pow (h : IsProj π) : IsProj (E := K.on E) fun n => (π n).pow _ := fun n a c v => funext fun j => h n a c (v j)

theorem lows_crown_steep [Δ.Fits (K.family E)] (π) (h : (K.family E).Has g) : IsLowSubspace Δ (K.family E) g (steep d) (crown K π) 0 := by
  simpa only [add_zero, crown_eq] using (IsLowSubspace.top (Δ := Δ) h).map (f := (proj π).pow K.toMult) ⟨_, rfl⟩ rfl

theorem has_apex (E) (l : K.ℓ < a) {t} (p : 0 < t) (q : 0 < b) : (K.family E).Has (apex a t + b • ray) := fun i => by
  cases i <;> simp [Rounding.family, apex, ray, *]

theorem term_part (π : ∀ n, Shifted (E.M n) 0) (a n) : term a (part K π) ⊥ n = K.q n / K.ν n * breadth π n (a n) := by
  have := relLength_pi₂ (fun _ : Fin (K.q n) => ((π n).app (a n) (a n)).range) fun _ => ⊥
  rw [sum_const, card_fin, nsmul_eq_mul, Submodule.pi_univ_bot, ← LinearMap.range_compLeft] at this
  rw [breadth, div_mul_div_comm, ← this]
  exact congr(xs $(summand_apply (E := K.on E) (fun n => (π n).pow _) n (a n)) _ / _)

theorem exists_part_le : ∃ c > 0, ∀ {E₀ E : Stage F} {π : ∀ n, Shifted (E.M n) 0}, IsLike E₀ π → ∀ g, (part K π).size g ≤ c * Sub.size (⊤ : E₀.Sub) g := by
  obtain ⟨c, h⟩ := K.le
  refine ⟨c ⊔ 1, by positivity, fun {E₀ E π} like g => le_of_tendsto_of_tendsto' (Sub.tendsto_size ..) ((Sub.tendsto_size ..).const_mul _) fun n => ?_⟩
  rw [term_part, like.eq n (F.convex_deg ..), ← term_top]
  exact mul_le_mul_of_nonneg_right (le_sup_of_le_left ((div_le_iff₀ (K.pos n)).2 (h n))) (term_nonneg ..)

theorem excess_principal_bot (N : E.Sub) (g) : exc g (principal N) ⊥ = N.size g := by rw [← principal_bot, excess_principal, sup_bot_eq, Sub.size_bot, sub_zero]

theorem excess_crown_le_size (π : ∀ n, Shifted (E.M n) 0) (g) : exc g (crown K π) (K.family E).bot ≤ (part K π).size g :=
  (excess_sup_self₂ ..).trans_le ((excess_mono₂ le_rfl bot_le _).trans_eq (excess_principal_bot ..))

theorem whole_eq {W : Stage F} (𝒟 : Family W) (g u T) : whole Δ 𝒟 g u T = Δ.φ 𝒟 g T - Δ.φ 𝒟 g 𝒟.bot - u * exc g T 𝒟.bot := by
  rw [whole, penalisedRank, penalisedRank, excess_self₂]; ring

theorem abs_whole_le [fits : Δ.Fits (K.family E)] {I u} (h : (K.family E).Def g I) (s : Sits g I (crown K π)) (m : u ∈ Set.Icc 0 (steep d)) :
    |whole Δ (K.family E) g u I| ≤ steep d * (part K π).size g := by
  have t := lows_crown_steep K (Δ := Δ) π h.has
  have a := t.sub (.bot h.has) (.of_le le_sup_right)
  have b := φ_le Δ t.1 h
  have c := φ_le Δ h (.bot h.has)
  rw [(sits_span s _).eq] at b; rw [(sits_span (.of_le (h.bot_le fits.fine)) _).eq] at c; rw [penalisedRank, penalisedRank, excess_self₂] at a
  have l := mul_le_mul_of_nonneg_left (excess_crown_le_size K π g) (steep_pos d).le
  rw [whole_eq, abs_le]
  constructor <;> linarith [mul_le_mul m.2 (s.excess_le_excess₂ (.of_le (le_refl (K.family E).bot))) (excess_nonneg₃ ..) (steep_pos d).le, mul_nonneg m.1 (excess_nonneg₃ g I (K.family E).bot)]

theorem exists_chi_poly {Y : X.Over} (E : Y.Cx H) (a) {h} (amp : Transport.IsAmple (Y.all.rich H) h) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ b : ℚ, E.obj.chi ((b : ℝ) • h + a) = p.eval ↑b := by
  refine (amp.rich.divisible.exists_poly ((Transport.switch amp.axes).obj ((Shear.tw _ _ a).obj E))).imp fun p k => ⟨k.1, fun b => .trans ?_ (k.2 b)⟩
  have k j : ((Transport.switch amp.axes).obj ((Shear.tw _ _ a).obj E)).obj.hl (amp.rich.divisible.deg b) j = E.obj.hl ((b : ℝ) • h + a) j :=
    (Transport.Same.homologyLength_large_obj (𝔸' := amp.axes) ((Shear.tw _ _ a).obj E).obj _ j).trans (Axes.cohomologyLength_twist₂ ..)
  simp only [Axes.Large.chi, k]

theorem exists_dim_poly {Y : X.Over} (S : Y.Sheaf H) {a h : Deg H} (c : IsConvex a.1) (amp : Transport.IsAmple (Y.all.rich H) h) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ b : ℚ≥0, dim S.M ((b : ℝ) • h + a) = p.eval ↑b := (exists_chi_poly S.cx a amp).imp fun _ k =>
  ⟨k.1, fun b => (S.hilbert_eq (g := (b : ℝ) • h + a) (Divisors.add_mem (Divisors.smul_mem b.cast_nonneg amp.nef) c)).symm.trans (k.2 b)⟩

theorem exists_poly (E : Stage F) (g : Point) {f : ℚ≥0 → ℝ} (h : ∀ {κ : Type} [Fintype κ] (b : κ → ℚ≥0) (s : κ → ℝ), (∀ i, 0 < b i) →
    (∀ n (D : Deg H), IsConvex D.1 → ∑ i, s i * (dim (E.M n) (F.deg (g + b i • ray) n + D) / E.unit n) = 0) → ∑ i, s i * f (b i) = 0) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ b, 0 < b → f b = p.eval ↑b := exists_eq_eval fun b s p k => h b s p fun n D c => by
  obtain ⟨q, l, val⟩ := exists_dim_poly (E.sheaf n) (convex_add (F := F) g n c) (isAmple_deg (F := F) (g := ray) _ (by simp [ray]) n)
  simp only [← mul_div_assoc, ← sum_div]
  refine div_eq_zero_iff.2 (.inl ((sum_congr rfl fun i _ => congrArg _ ?_).trans (k q l)))
  rw [F.deg_add, deg_smul, add_comm (F.deg g n), add_assoc]; exact val _

theorem IsLike.exists_size (h : IsLike E₀ π) (g) : ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ b : ℚ≥0, 0 < b → (part K π).size (g + b • ray) = p.eval ↑b :=
  exists_poly E₀ g fun b s _ k => tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => (Sub.tendsto_size ..).const_mul _) <| tendsto_const_nhds.congr fun n => by
    simp only [term_part, h.eq n (F.convex_deg ..), mul_left_comm (s _), ← mul_sum]
    exact (mul_eq_zero_of_right _ (by simpa only [add_zero] using k n 0 (convex P).Convex.zero_mem)).symm

theorem IsLike.exists_whole (h : IsLike E₀ π) (lin : IsLinear K Δ) (l : K.ℓ < a) (u) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ b : ℚ≥0, 0 < b → whole Δ (K.family E) (apex a 1 + b • ray) u (crown K π) = p.eval ↑b :=
  exists_poly E₀ (apex a 1) fun b s p k => lin (E := fun _ => E) (fun _ => h.isProj) (fun i => has_apex K E l one_pos (p i)) (by simp [ray])
    (fun n D c => (sum_congr rfl fun i _ => congrArg _ (h.eq n (convex_add _ n c))).trans (k n D c)) u

theorem eventually_whole (e C) (l : K.ℓ < a) (R : ℚ≥0) (pos : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ {E₀ E : Stage F} {π : ∀ n, Shifted (E.M n) 0} {Δ : Deform F} [Δ.Fits (K.family E)],
    IsCone E₀ e C δ → IsLike E₀ π → IsLinear K Δ →
      (∃ c, ∀ b ∈ Set.Ioc 0 R, |whole Δ (K.family E) (apex a 1 + b • ray) (steep d)⁻¹ (crown K π) - c * b ^ e| ≤ ε) ∧
      ∃ c, ∀ b ∈ Set.Ioc 0 R, |exc (apex a 1 + b • ray) (crown K π) (K.family E).bot - c * b ^ e| ≤ ε := by
  obtain ⟨c, p, size⟩ := exists_part_le K
  filter_upwards [eventually_multiple d e (steep d * (c * C a)) R pos, eventually_multiple d e (c * C a) R pos] with δ h k E₀ E π Δ _ cone like lin
  replace size b := (size like _).trans ((mul_le_mul_of_nonneg_left (cone a b) p.le).trans_eq (mul_assoc ..).symm)
  refine ⟨h (like.exists_whole K lin l _) fun b x => (abs_whole_le K (lows_crown_steep K (Δ := Δ) π (has_apex K E l one_pos x)).1 (.of_le le_rfl)
    ⟨(inv_pos.2 (steep_pos d)).le, by linarith [two_le_steep d, inv_le_one_of_one_le₀ (one_le_two.trans (two_le_steep d))]⟩).trans
      ((mul_le_mul_of_nonneg_left (size b) (steep_pos d).le).trans_eq (mul_assoc ..).symm),
    k ?_ fun b _ => (abs_of_nonneg (excess_nonneg₃ ..)).trans_le ((excess_crown_le_size ..).trans (size b))⟩
  obtain ⟨f, x, u⟩ := like.exists_whole K lin l 0
  obtain ⟨g, y, v⟩ := like.exists_whole K lin l 1
  exact ⟨f - g, (Polynomial.natDegree_sub_le ..).trans (max_le x y), fun b q => by rw [Polynomial.eval_sub, ← u b q, ← v b q, whole_eq, whole_eq]; ring⟩

theorem IsCone.le (h : IsCone E₀ e C δ) (p : 0 < a) (q : 0 < b) (t) : Sub.size (⊤ : E₀.Sub) (apex a (2⁻¹ + t) + b • ray) ≤ (2⁻¹ + t) * C a * (b ^ e + δ) := by
  have eq (t : ℚ≥0) := (Family.Def.top (𝒟 := E₀.plain) (g := apex a 2⁻¹ + b • ray) fun i => by cases i <;> simp [apex, ray, *]).size_slow t
  simp only [show (apex a 2⁻¹ + b • ray) .slow = 2⁻¹ by simp [apex, ray], ← principal_top, Sub.size_principal, add_right_comm _ (b • ray), apex_slow] at eq
  have one := eq 2⁻¹
  rw [halves] at one; push_cast at one eq
  linarith only [eq t, congrArg ((2⁻¹ + t : ℝ) * ·) one, mul_le_mul_of_nonneg_left (h a b) (show (0 : ℝ) ≤ 2⁻¹ + t by positivity)]

theorem IsLike.exists_generates (h : IsLike E₀ π) (cone : IsCone E₀ e C δ) {θ : ℚ≥0} (pos : 0 < θ) :
    ∃ z : Fin (e + 1) → (K.on E).Scalar (θ • ray), Generates (part K π) {g | ∃ a > 0, ∃ t, apex a (2⁻¹ + t) = g} z := by
  refine First.exists_generates (h.isProj.pow K) (by simpa [ray]) ?_
  rintro _ ⟨a, p, t, rfl⟩
  obtain ⟨f, -, val⟩ := h.exists_size K (apex a (2⁻¹ + t))
  obtain ⟨c, z, size⟩ := exists_part_le K
  refine ⟨f.comp (.C (θ : ℝ) * .X), ?_, fun j q => ?_⟩
  · rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ (by positivity), mul_one]
    refine natDegree_le_of_bound (C := c * ((2⁻¹ + t) * C a)) (δ := δ) fun b q => ?_
    grw [← val b q, abs_of_nonneg ((excess_nonneg₃ ..).trans_eq (excess_principal_bot ..)), size h, cone.le p q, ← mul_assoc]
  · rw [excess_principal_bot, ← Nat.cast_smul_eq_nsmul ℚ≥0, smul_smul]; exact (val _ (by positivity)).trans (by simp [mul_comm (j : ℝ)])

end FormsAsCovers.Summit.Products.First
