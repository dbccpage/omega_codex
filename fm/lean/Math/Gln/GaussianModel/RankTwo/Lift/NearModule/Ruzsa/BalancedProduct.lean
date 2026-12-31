import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.FlatBases
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.BalancedFrameBlocks

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Heights Points Set ValuedField
open Heights.Cuts (small)

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] (S : GenericSurface Ω) (j : SitedFieldEmbedding S.const.lin E) {a x y : Fin 2 → ℝ}
  {c c' : Leg} {ξ τ μ e : ℝ}

def IsFrame (t : Finset (Sys (Fun E))) (ε : ℝ) (a : Fin 2 → ℝ) (κ : ℝ) (X : Sys (Fun E)) : Prop :=
  ∃ O Y t', IsUpperBaseAt S j t' ε O κ ∧ (∀ Z ∈ t, Y * Z ∈ t') ∧ Precise S j ε a Y ∧ O * Y = X

def Narrow (ξ : ℝ) (a : Fin 2 → ℝ) (μ : ℝ) (Z : Sys (Fun E)) (ε : ℝ) : Prop :=
  ∀ ⦃t κ X D⦄, IsFrame S j t ε a κ X → Degrees S j (fun _ => ε) D → D * Z ∈ t → Fits S j ξ (μ * κ) (X * (D * Z))

theorem eventually_narrow (c c' : Leg) (a0 : ∀ i, 0 < a i) (x0 : 0 ≤ x) (e : 0 < ξ) (e1 : ξ ≤ 1) (l : (a 0 + x 0) * (a 1 + x 1) ≤ (1 + ξ / 2) * μ) :
    ∀ᶠ p in Descent.late, ∀ᶠ ε in 𝓝[>] 0, Narrow S j ξ a μ (Heights.prod S j (blocksFor c c' p x)) ε := by
  have pos : 0 < (a 0 + x 0) * (a 1 + x 1) := mul_pos (add_pos_of_pos_of_nonneg (a0 0) (x0 0)) (add_pos_of_pos_of_nonneg (a0 1) (x0 1))
  have := pos_of_mul_pos_right (pos.trans_le l) (by positivity)
  obtain ⟨δ, h, d : 0 < δ⟩ := ((eventually_fits S j (a := a + x) (ξ := ξ / 3) pos (by positivity)).and self_mem_nhdsWithin).exists
  filter_upwards [eventually_plain c c' x0 (show 0 < δ / 3 by positivity)] with p s
  filter_upwards [small (ε := δ / 3)] with ε ⟨_, _⟩ t κ X D ⟨O, Y, t', o, m, y, eq⟩ k z
  obtain ⟨v, Λ, Λ0, h₁, h₂⟩ := h (by simpa using (y.mul ((Precise.of_degrees k).mul (.of_plain s))).mono (δ' := δ) (by linarith))
    (o.mono le_rfl (by linarith)) (m _ z)
  have := o.pos
  rw [← eq, mul_assoc]; simp only [Pi.add_apply] at h₁
  exact ⟨v, Λ, Λ0, by linear_combination h₁ + κ * ((1 + ξ / 3) * l + μ * ξ / 6 * e1), by linear_combination h₂ + 2 / 3 * Λ * e⟩

variable {S j} (𝓛 : Legs S j)

theorem Narrow.fits {Z t ε κ X} (h : Narrow S j ξ a μ Z ε) (x : IsFrame S j t ε a κ X) (z : Z ∈ t) : Fits S j ξ (μ * κ) (X * Z) := by
  have ⟨_, _, _, o, _⟩ := x
  simpa using h x (Degrees.one.mono fun _ => o.degree_pos.le) (by simpa)

def Serves (τ : ℝ) (a : Fin 2 → ℝ) (μ : ℝ) (Z : Sys (Fun E)) (ε : ℝ) : Prop := ∀ ⦃t κ X u θ C F⦄, IsFrame S j t ε a κ X → Z ∈ t → u ∈ legBox 0 ε → 0 < θ →
  𝓛.Holds u X C → C.toSample₂.BalancedAt 𝓛.Q.w θ ε (a 0 * a 1 * κ) → F.Valid → 𝓛.Reduces u Z F.toSample₂ → Disjoint C.sites F.sites →
  (C * F).toSample₂.BalancedAt 𝓛.Q.w θ τ (μ * κ)

theorem blocksFor_add (h : ∀ i, x i = 0 ∨ y i = 0) (p) : blocksFor c c' p (x + y) = blocksFor c c' p x + blocksFor c c' p y := by
  have split (i d) : ⌊(x i + y i) / d⌋₊ = ⌊x i / d⌋₊ + ⌊y i / d⌋₊ := by obtain h | h := h i <;> simp [h]
  simp only [blocksFor, blocksAt, Pi.add_apply, split, Multiset.replicate_add]; ac_rfl

variable {𝓛}

theorem eventually_serves (poised : 𝓛.Q.Poised 𝓛.Q.w) (c c' : Leg) (a0 : ∀ i, 0 < a i) (t0 : 0 < τ) (t1 : τ ≤ 1) (e0 : 0 < e) (e1 : 393 * e ≤ τ ^ 3)
    (big : ∀ i, x i = 0 ∨ a i ≤ e * x i) (m0 : 0 < μ) (l : μ ≤ (a 0 + x 0) * (a 1 + x 1)) :
    ∀ᶠ p in Descent.late, ∀ᶠ ε in 𝓝[>] 0, Serves 𝓛 (2 * τ) a μ (Heights.prod S j (blocksFor c c' p x)) ε := by
  have other (i) : ∃ y, 0 ≤ x i ∧ 0 ≤ y ∧ (y = 0 ∨ x i = 0) ∧ a i ≤ e * (y + x i) := by
    obtain h | h := big i
    · exact ⟨a i / e, h.ge, (div_pos (a0 i) e0).le, .inr h, by rw [h, add_zero, mul_div_cancel₀ _ e0.ne']⟩
    · exact ⟨0, (pos_of_mul_pos_right ((a0 i).trans_le h) e0.le).le, le_rfl, .inl rfl, by simpa⟩
  choose y x0 y0 zero big using other
  have pos (i) : 0 < (y + x) i := pos_of_mul_pos_right ((a0 i).trans_le (big i)) e0.le
  have prod (i) : (a i + y i) * (a i + x i) = a i * (a i + (y i + x i)) := by obtain h | h := zero i <;> rw [h] <;> ring
  have := a0 0; have := a0 1; have := x0 0; have := x0 1; have := y0 0; have := y0 1; have := pow_le_one₀ (n := 3) t0.le t1
  obtain ⟨δ, fits, d0, d1⟩ := ((eventually_fits S j (a := a + y) (ξ := 3 * e) (by simp only [Pi.add_apply]; positivity) (by positivity)).and (small e0)).exists
  filter_upwards [eventually_flat poised c c' pos d0, eventually_plain c c' y0 (show 0 < δ / 3 by positivity),
    eventually_narrow S j (ξ := 3 * e) c c' a0 x0 (by positivity) (by linarith) (le_mul_of_one_le_left (by positivity) (by linarith))] with p flat plain narrow
  obtain ⟨u₀, u0, flat⟩ := Metric.eventually_nhds_iff.1 flat
  filter_upwards [narrow, small (ε := δ / 3), Ioo_mem_nhdsGT u0] with ε narrow ⟨_, _⟩ ⟨_, _⟩ t κ X u θ C F frame z u1 p0 hC bal hF red d
  have ⟨O, Y, t', o, _, hY, eq⟩ := frame
  have cS := hC.valid.countable.union hF.countable
  obtain ⟨G, hG, dG, rG⟩ := 𝓛.exists_holds u (over_prod S j (blocksFor c c' p y)) cS
  obtain ⟨O', κ', M, o', hM, dM, b⟩ := flat (y := u) (by grw [dist_zero_right, norm_le_of_legBox u1]; rwa [abs_zero, abs_of_pos ‹0 < ε›, max_eq_right ‹0 < ε›.le]) u1.1.1
    {X * Heights.prod S j (blocksFor c c' p y)} _ (cS.union hG.valid.countable)
  have := o.pos; have := o'.pos
  have hN := hM.mul hG (by sites)
  have d₁ : Disjoint C.sites (M.sites ∪ G.sites) := by sites
  have d₂ : Disjoint (M.sites ∪ G.sites) F.sites := by sites
  obtain ⟨R, -, r⟩ := (mul_left_comm O' X _ ▸ fits (by simpa [eq] using (((Precise.of_degrees o.degrees).mul hY).mul (.of_plain plain)).mono (δ' := δ) (by linarith))
    o' (Finset.mem_singleton_self _)).exists_isRel (hC.mul hN d₁)
  obtain ⟨R', -, r'⟩ := (narrow.fits frame z).exists_isRel (hC.mul ⟨hF, red.isLattice⟩ d)
  have close := (𝓛.reduces_plain u (blocksFor c c' p (y + x))).close (v := 𝓛.Q.w) (by rw [blocksFor_add zero, Heights.prod_add]; exact rG.mul red)
  replace b := (close.mul_left _).balancedAt (b θ p0) p0 (mul_pos (mul_pos (pos 0) (pos 1)) o'.pos).le
  rw [← mul_assoc, ← Space.toSample_mul hM.valid hG.valid (by sites), ← Space.toSample_mul hN.valid hF d₂] at b
  simp only [Pi.add_apply] at b r
  refine (balanced_mul (e := 3 * e) (τ := τ) (ρ := (a 0 + y 0) * (a 1 + y 1) * κ' / (a 0 * a 1 * κ)) (σ := (a 0 + x 0) * (a 1 + x 1) / (a 0 * a 1)) (R := R) (R' := R')
    hC.valid hN.valid hF d₁ d d₂ (bal.mono le_rfl (by linarith)) ((b.raise (τ := 2 * e) ?_).mono le_rfl (by linarith))
    (by convert r _ Huge.w_mem using 1; field_simp) (by convert r' _ Huge.w_mem using 1; field_simp) (by linarith) t1 p0 (by positivity) (by positivity)
    (by positivity) t0 (by positivity)).of_le (le_of_le_of_eq (mul_le_mul_of_nonneg_right l o.pos.le) (by field_simp))
  calc _ = (1 - 2 * e) * ((a 0 + y 0) * (a 0 + x 0) / a 0 * ((a 1 + y 1) * (a 1 + x 1) / a 1)) * κ' := by field_simp
    _ ≤ _ := by
      rw [prod, prod, mul_div_cancel_left₀ _ (a0 0).ne', mul_div_cancel_left₀ _ (a0 1).ne']
      linear_combination κ' * ((a 1 + (y 1 + x 1)) * (big 0 + e * a0 0) + (a 0 + (y 0 + x 0)) * (big 1 + e * a0 1) + a 0 * a0 1)

end RankTwoForms.Lift.Near
