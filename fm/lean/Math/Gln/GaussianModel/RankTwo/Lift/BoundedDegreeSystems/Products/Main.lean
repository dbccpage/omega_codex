import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Products.Genericity
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Products.GenericExistence
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Properties.Main

noncomputable section
namespace RankTwoForms.Lift.Join
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Heights Set Real

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

theorem ProductParameters.Good.exists_isBoundedDegreeFamily {p : ProductParameters} {O u U} (g : p.Good 𝓛 O u) (s : U ∈ p.𝒰 ∧ Uᶜ ∈ p.𝒰) :
    ∃ 𝒦 : Kit 𝓛.K 𝓛.Q.P, IsBoundedDegreeFamily 𝓛 p.H p.η p.ℓ p.r p.m p.n O u U 𝒦.toData := ⟨(g.data_boundedDegreeHypotheses s).toBoundedDegreeSystems, p.isBoundedDegreeFamily_data 𝓛 O u U⟩

theorem _root_.RankTwoForms.Heights.Legs.HasModels.hasKits (models : 𝓛.HasModels) (cuts : 𝓛.HasCuts) : HasBoundedDegreeFamilies 𝓛 := by
  obtain ⟨B, C, good⟩ := eventually_good models cuts (2 * datum.d)
  obtain ⟨D, d⟩ := pow_unbounded_of_one_lt (max (-𝓛.lo).exp 𝓛.hi.exp) one_lt_two
  refine ⟨(B + 5) * C + B + D + 40, fun H H2 η ⟨η0, η1⟩ ℓ ⟨ℓ0, le⟩ => ?_⟩
  have H0 : 0 < H := by linarith
  have half : η / H ≤ 2⁻¹ := by field_simp; linarith
  have small (a b : ℕ) (l : a + b ≤ D + 40) : ℓ ≤ (2 ^ a)⁻¹ * (η / H) ^ b :=
    le.trans ((pow_le_pow_of_le_one (m := a + b) (by positivity) (by linarith) (by omega)).trans (by rw [pow_add, ← inv_pow]; gcongr))
  have two : 2 ≤ ℓ⁻¹ := (le_inv_comm₀ two_pos ℓ0).2 (by simpa using small 1 0)
  have one := one_le_two.trans two
  obtain ⟨m, lo, hi⟩ : ∃ m : ℕ, ℓ⁻¹ ^ (B + 4) ≤ m ∧ m ≤ ℓ⁻¹ ^ (B + 5) := ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by
    rw [pow_succ _ (B + 4)]; nlinarith only [two, one_le_pow₀ (n := B + 4) one])⟩
  have large {k} (l : k ≤ B + 4) : 1 ≤ m * ℓ ^ k := (inv_le_iff_one_le_mul₀ (by positivity)).1 (inv_pow ℓ k ▸ (pow_le_pow_right₀ one l).trans lo)
  refine ⟨m, ⟨(le_self_pow₀ one (by simp)).trans lo, hi.trans (pow_le_pow_right₀ one (by omega))⟩, fun r ⟨r0, r1⟩ 𝒰 meas => ?_⟩
  have key := good ⟨H, η, ℓ, r, m, 0, 0, 𝒰 ∪ compl '' 𝒰, H2, ⟨η0, η1⟩, ℓ0, by
      grw [small 27 13 (by simp)]; field_simp; linarith [pow_le_one₀ (n := 10) η0.le η1], large (by simp)⟩ (large (by simp))
    ⟨le_trans (by dsimp only; grw [hi]; rw [← pow_mul]; exact pow_le_pow_right₀ one (by omega)) r0, r1⟩ (toFinite _)
    (by rintro _ (h | ⟨_, h, rfl⟩); exacts [meas _ h, (meas _ h).compl]) fun u ⟨⟨a, _⟩, b, _⟩ i => by
      refine Icc_subset_Icc (a₁ := (2 ^ D)⁻¹) (b₁ := 2 ^ D) ?_ ((le_inv_comm₀ (by positivity) ℓ0).2 (by simpa using small D 0)) ?_
      · dsimp only; grw [small (D + 4) 1 (by omega)]; rw [pow_add]; field_simp; linarith
      have o := one_le_pow₀ (n := D) (one_le_two (α := ℝ))
      rw [max_lt_iff] at d; cases i
      exacts [⟨inv_le_of_inv_le₀ (exp_pos u.1) (exp_neg u.1 ▸ (exp_le_exp.2 (neg_le_neg a)).trans d.1.le), (exp_le_exp.2 b).trans d.2.le⟩, ⟨inv_le_one_of_one_le₀ o, o⟩]
  filter_upwards [key] with z key y y0
  filter_upwards [key y y0] with n ⟨V, key⟩
  exact key.mono fun O k => k.mono fun u g U x => g.exists_isBoundedDegreeFamily ⟨.inl x, .inr ⟨U, x, rfl⟩⟩

end RankTwoForms.Lift.Join
