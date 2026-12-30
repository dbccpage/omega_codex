import Gln.GaussianModel.RankTwo.Heights.Frames.Links.DoubleCutSections
import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.SmallFrames
import Gln.GaussianModel.RankTwo.Heights.Frames.ProductExistence
import Gln.GaussianModel.RankTwo.Heights.MarkovInequality

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Set Space Filter Topology Points Real

namespace Links

theorem exists_seed {ζ σ δ r c : ℝ} (o : 1 ≤ r) (s : 0 < c) (d : 0 < δ) (k : σ ≤ c) (z : 2 * c * ((1 + log r) / r) ≤ ζ) :
    ∃ t, Plain ζ δ (fun _ => c) t ∧ ∀ s, HasSeed r σ (t + s) := by
  obtain ⟨n, l⟩ := exists_nat_gt (c / δ)
  have p : (0 : ℝ) < n := (div_pos s d).trans l
  refine ⟨blocks (c / n) r n n, ?_, fun _ => ⟨_, div_pos s p, n, k.trans_eq (by field_simp), le_self_add⟩⟩
  convert (plain_blocks (div_pos s p) o n n).mono (z.trans_eq' (by field_simp; ring)) ((div_le_comm₀ d p).1 l.le) using 2 with i
  fin_cases i <;> simp [field]

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

theorem exists_small (F : 𝓛.HasFrames) (B : 𝓛.HasBases) : Moderate fun η ζ => ∀ H > 0, ∀ b ∈ Icc (η * H) H, ∀ᶠ z in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0, ∀ (a) (s : Bool → _),
    (∀ i, a i ∈ Icc 0 H) → (∀ k, Plain (ζ * H) δ a (s k)) → ∃ Z, Degrees S j (fun _ => b) Z ∧ ∀ t, ∃ O κ, IsUpperBaseAt S j t z O κ ∧ 𝓛.Likely η fun u =>
      ∀ M, 𝓛.Reduces u (O * Z) M → M.BalancedAt 𝓛.Q.w H η (b * b * κ) ∧ ∀ k, (M * 𝓛.plain u (s k)).BalancedAt 𝓛.Q.w H η ((a 0 + b) * (a 1 + b) * κ) := by
  refine (F.seeded.slack 8 3).step 4 1 fun η ξ ζ e e₁ x _ x₁ _ _ ⟨ω, o, _, o₁, o₂, f⟩ H p b ⟨b₀, b₁⟩ => ?_
  rw [pow_one] at x₁
  have b₂ : 4 * ξ * H ≤ b := le_trans (by gcongr) b₀
  have bp : 0 < b := lt_of_lt_of_le (by positivity) b₀
  have xb : ξ * b ≤ b / 8 := by nlinarith
  obtain ⟨σ, eσ⟩ : ∃ σ, σ = ω ^ 2 * H / 4 := ⟨_, rfl⟩
  have sp : 0 < σ := by rw [eσ]; positivity
  have sl : σ ≤ ξ * b := by grw [eσ, o₁, ← b₂]; linarith [show 0 < ξ ^ 2 * H by positivity]
  have o₃ : ω ≤ 1 / 8 := by linarith
  have ol : ω * σ ≤ σ := mul_le_of_le_one_left sp.le (by linarith)
  have r : 1 ≤ ω⁻¹ := (one_le_inv₀ o).2 (by linarith)
  have g : 1 + log (ω⁻¹ ^ 7) ≤ 7 * ω⁻¹ := by rw [log_pow]; push_cast; linarith [log_le_sub_one_of_pos (inv_pos.2 o)]
  have g' : σ * (7 * ω⁻¹) ≤ ω * (2 * H) := by rw [eσ]; field_simp; norm_num
  filter_upwards [f (2 * H) (by positivity) (ω⁻¹ ^ 7) (le_self_pow₀ r (by simp)) σ sp (le_trans (by gcongr; linarith) g'), eventually_mem_nhdsWithin] with z f zp
  obtain ⟨y, yp, _⟩ := B z zp z zp
  filter_upwards [f y yp, eventually_mem_nhdsWithin] with δ f dp a s ha hs
  have xp := mul_pos x bp
  have cp : 0 < b - ξ * b := by linarith
  obtain ⟨s₁, p₁, seed⟩ := exists_seed (ζ := ω * σ / 2) (σ := σ) (one_le_pow₀ r (n := 7)) cp dp (by linarith) <| by
    have := log_nonneg (one_le_pow₀ r (n := 7))
    calc _ ≤ 2 * H * (7 * ω⁻¹ / ω⁻¹ ^ 7) := by gcongr; linarith
      _ = 56 * ω ^ 3 * (ω * σ) := by rw [eσ]; field_simp; norm_num
      _ ≤ 56 * (1 / 8) ^ 3 * (ω * σ) := by gcongr
      _ ≤ _ := by linarith [mul_pos o sp]
  have key a s (ha : ∀ i, a i ∈ Icc 0 H) (hs : Plain (ω * σ / 2) δ a s) : ∀ᶠ q in 𝓛.late y z z, 𝓛.Likely ξ fun u =>
      ∀ M, 𝓛.Reduces u (q.1 * prod S j s₁) M → (M * 𝓛.plain u s).BalancedAt 𝓛.Q.w H η ((a 0 + b) * (a 1 + b) * q.2) := by
    have := f _ _ (fun i => by constructor <;> simp only [Pi.add_apply] <;> linarith [(ha i).1, (ha i).2]) ((p₁.add hs).mono (by linarith)) (seed s)
    filter_upwards [this, 𝓛.sizeFilter_le_bases (eventually_isUpperBaseAt ∅)] with q l (k : IsUpperBaseAt ..)
    refine l.mono fun u l M m => ?_
    have l := l (M * 𝓛.plain u s) (by simpa [mul_assoc] using m.mul (𝓛.reduces_plain u s))
    have := k.pos; have a₀ := (ha 0).1; have a₁ := (ha 1).1
    simp only [Pi.add_apply] at l
    refine (l.raise (τ := 2 * ξ) ?_).mono (by linarith) (by linarith)
    rw [← mul_assoc]; gcongr ?_ * _
    linarith [show 0 ≤ ξ * (2 * a 0 * a 1 + b * (a 0 + a 1) + ξ * b * b) by positivity]
  refine ⟨prod S j s₁, p₁.degrees.mono fun _ => by linarith, fun t => ?_⟩
  have l : ζ * H ≤ ω * σ / 2 := by rw [eσ]; linarith [mul_le_mul_of_nonneg_right o₂ p.le]
  obtain ⟨q, k, l₀, l⟩ := (Eventually.and (𝓛.sizeFilter_le_bases (eventually_isUpperBaseAt t)) <| (key 0 0 (by simp [p.le]) (Plain.zero.mono (by positivity))).and <|
    eventually_all.2 fun k => key a _ ha ((hs k).mono l)).exists
  exact ⟨_, _, k, ((l₀.and (.all l)).of_le (by simp; linarith)).mono fun u h M m => ⟨by simpa [Sample.plain] using h.1 M m, fun k => h.2 k M m⟩⟩

end Links

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

theorem Legs.HasRoofs.hasMultipliers (R : 𝓛.HasRoofs) (F : 𝓛.HasFrames) (B : 𝓛.HasBases) (P : 𝓛.SeesPoints) : 𝓛.HasMultipliers := by
  refine (P.balancedAt.trans <| (moderate_le 68 3).trans <| Moderate.trans R (Links.exists_small F B)).step 8 1 ?_
  rintro η η' ζ e e₁ - - e₂ zp - ⟨ρ, -, rl, P, ξ, -, x₁, x₂, ω, o₀, o₁, r, f⟩ H p
  rw [pow_one] at e₂
  have op := zp.trans_le o₀
  have x := op.trans_le o₁
  have rp := x.trans_le x₁
  have x₃ : 68 * ξ ≤ ρ := x₂.trans (pow_le_of_le_one rp.le (by linarith) (by simp))
  have bl : ρ / 2 * H ≤ H := mul_le_of_le_one_left p.le (by linarith)
  filter_upwards [r H p, f H p (ρ / 2 * H) ⟨by gcongr; linarith, bl⟩, Ioo_mem_nhdsGT (mul_pos (half_pos rp) p)] with z r f zl
  filter_upwards [r, f] with δ r f a s D t ha hs hD
  classical
  obtain ⟨Z₀, dZ, f⟩ := f a s ha hs
  obtain ⟨t', r⟩ := r a s D (insert Z₀ t) ha (fun k => (hs k).mono (by gcongr)) fun k => (hD k).mono fun _ => by gcongr
  obtain ⟨O, κ, late, f⟩ := f t'
  filter_upwards [eventually_isUpperBaseAt t'] with q hq
  refine ((r.and f).mem.of_le (by linarith)).mono fun u ⟨hu, r, f⟩ X hX d T cT dT => ?_
  have hx k : 𝓛.Holds u (D k * prod S j (s k)) (X k) := let ⟨v, _, l, e⟩ := hX k; ⟨v, e ▸ l.mul (𝓛.isLattice_plain u _)⟩
  obtain ⟨M₀, m₀, d₀, red⟩ := 𝓛.exists_holds u (late.over.mul dZ.over) (countable_iUnion fun k => (hx k).valid.countable)
  have d₀ k := (disjoint_iUnion_left.1 d₀ k).symm
  have cT' := cT.union m₀.valid.countable
  have dT' k := disjoint_union_left.2 ⟨dT k, d₀ k⟩
  obtain ⟨B, Q, Y, ⟨Z', oB, b⟩, cQ, -, dB, y, r⟩ := r X hX d _ cT' dT'
  obtain ⟨G, U, g, sU, le⟩ := Huge.exists_isRoof hx b (fun k => ((hD k).over.mul (over_prod ..)).mul oB) d cT' dT' cQ dB p x y
  set W := X true * X false * B
  have key {O κ Z b M} (l : IsUpperBaseAt S j t' z O κ) (i : Z ∈ insert Z₀ t) (dZ : Degrees S j b Z) (hb : ∀ i, b i ≤ H) (m : 𝓛.Holds u (O * Z) M)
      (sM : M.sites ⊆ T ∪ M₀.sites) (bal : ∀ k, (M * X k).toSample₂.BalancedAt 𝓛.Q.w H ω ((a 0 + b 0) * (a 1 + b 1) * κ)) :
      ∃ R, On ((M * W).sites ∪ Q) R ∧ (∀ v ∈ 𝓛.means, v.share (M * W).kernel R ≤ ξ * (M * W).rank) ∧
        ∀ k l, (M * (X k * G k)).Fills (M * (X l * G l)) R H (17 * ξ * H ^ 3 * κ) := by
    obtain ⟨R, on, sh, ex⟩ := r O κ l Z i b M dZ hb m sM bal
    have := l.pos; have := dZ.nonneg 0; have := dZ.nonneg 1; have := (ha 0).1; have := (ha 1).1
    refine ⟨R, on, sh, g.fills m.valid sM p (by positivity) bal (sh _ Huge.w_mem) (fun k => ?_) ex ?_⟩
    · cases k; exacts [le_sup_of_le_right (inf_le_inf_left _ (le _)), le_sup_of_le_left (inf_le_inf_left _ (le _))]
    · calc _ = H * (ξ * H ^ 2 * κ + (a 0 + b 0) * (a 1 + b 1) * κ * (ω + 3 * ξ)) := by ring
        _ ≤ H * (ξ * H ^ 2 * κ + (H + H) * (H + H) * κ * (ξ + 3 * ξ)) := by gcongr; exacts [(ha 0).2, hb 0, (ha 1).2, hb 1]
        _ = _ := by ring
  refine ⟨G, W.kernel, fun k => ⟨g.const k, (g.disjoint k).mono_left (by gcongr; simp)⟩, ?_, fun Z i b M dZ hb m sM bal => ?_⟩
  · have kp := late.pos; have := (ha 0).1; have := (ha 1).1
    obtain ⟨f₀, f⟩ := f _ red
    obtain ⟨R, -, sh, fl⟩ := key late (Finset.mem_insert_self ..) dZ (fun _ => bl) m₀ subset_union_right fun k => by
      obtain ⟨v, _, l, e⟩ := hX k
      rw [Space.toSample_mul m₀.valid v (d₀ k), e, ← mul_assoc, mul_right_comm M₀.toSample₂]
      exact l.balancedAt (f k)
    have gauss := P hu (late.degrees.mul dZ) m₀.lattice f₀ (by linarith [zl.2]) p (by positivity) _ Huge.γ_mem
    refine g.link m₀.valid subset_union_right p (by positivity) gauss (sh _ Huge.γ_mem) fl ?_ (by linarith)
    calc _ ≤ ρ ^ 3 / 4 * H ^ 3 * κ := by gcongr ?_ * _ * _; linarith
      _ = ρ / 2 * H * (ρ / 2 * H) * κ * H * ρ := by ring
      _ ≤ _ := by gcongr _ * ?_; linarith
  · have kp := hq.pos; have := dZ.nonneg 0; have := dZ.nonneg 1; have := (ha 0).1; have := (ha 1).1
    have sM' : M.sites ⊆ T ∪ M₀.sites := sM.trans subset_union_left
    obtain ⟨R, on, sh, fl⟩ := key hq (Finset.mem_insert_of_mem i) dZ hb m sM' fun k => (bal k).mono le_rfl o₀
    have pos k := (m.valid.mul (g.valid_mul k) (g.apart sM' k)).rank_pos
    refine ⟨R, On.mono on ?_, fun v i => (sh v i).trans ?_, fun k => (fl k _).trans ?_⟩
    · rw [mul_sites M, mul_sites M, g.sites_eq, union_assoc]; gcongr
    · rw [mul_rank M, ← g.rank_eq true]; exact mul_le_mul_of_nonneg_right (by linarith) (pos true).le
    · have := pos !k; gcongr ?_ * _ * _ * _; linarith

end RankTwoForms.Heights
