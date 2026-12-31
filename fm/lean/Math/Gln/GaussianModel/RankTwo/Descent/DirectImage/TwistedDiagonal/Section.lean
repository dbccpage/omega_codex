import Gln.GaussianModel.RankTwo.Descent.DirectImage.HallExact
import Gln.GaussianModel.MaassForms.Variety.Hull.Product
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace RankTwoForms.Descent.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls
variable {L : Lin} [Tensor L] {k : SubField L} {R T Z : Set Site} {P A N K N' K' M : L.Sub Unit} {μ ε : ℝ}

structure Absorbs (k : SubField L) (R : Set Site) (μ ε : ℝ) (P A N K : L.Sub Unit) : Prop where
  rich : k.Rich
  pos : 0 < μ
  const_P : k P
  const_N : k N
  on_P : On R P
  on_A : On R A
  on_N : On Rᶜ N
  on_K : On Rᶜ K
  flat : (1 - ε ^ 2) * μ * exc P A ≤ rawHull k μ P A
  small : rawHull k (2 * μ) (P ⊓ N) (A ⊔ K) ≤ (1 + ε ^ 2) * μ * (exc P A * exc N K)

theorem exists_move (r : R.Countable) (c : Z.Countable) {X : L.Sub Unit} (o : On (R ∩ Z)ᶜ X) :
    ∃ g, (∀ {Y : L.Sub Unit}, On R Y → perm g Y = Y) ∧ On Zᶜ (perm g X) := by
  obtain ⟨g, U, x, -, -, d, u⟩ := exists_perm_fresh r c X
  have : On (R ∩ Z)ᶜ (perm g X) := on_perm.2 (On.mono o fun s n m => n (g.injective (x _ m.1) ▸ m))
  exact ⟨g, fun y => (On.congr (h := 1) y x).trans (perm_one _), by sites⟩

variable [Complete L]

theorem Absorbs.share_le (h : Absorbs k R μ ε P A (N ⊓ N') K') (m : IsMinimiser k (2 * μ) (P ⊓ N) (A ⊔ K) M) (l : K ≤ K') (c : k N') (n : On T (P ⊓ N))
    (a : On T (A ⊔ K)) (o : On T M) (n' : On Tᶜ N') : exc (M ⊓ N') (A ⊔ K') ≤ 2 * ε ^ 2 * (exc P A * exc (N ⊓ N') K') := by
  have p := h.pos
  have i := m.inf_const h.rich c n a o n'
  have s := unnormalisedHull_sub_le_of_le i.mem i.source p.le (by linarith : μ ≤ 2 * μ) i.le (A ⊔ K')
  rw [i.unnormalisedHull_self m.nonneg le_rfl (sup_le_sup_left l A), i.unnormalisedHull_self p.le (by linarith) (sup_le_sup_left l A), inf_assoc] at s
  have t := le_unnormalisedHull_inf_sup h.rich p.le h.const_P h.const_N h.on_P h.on_A h.on_N h.on_K
  refine le_of_mul_le_mul_left ?_ p
  linarith [h.small, mul_le_mul_of_nonneg_right h.flat (exc_nonneg (N ⊓ N') K')]

theorem Absorbs.exists_section (h : Absorbs k R μ ε P A N K) (all : ⊤ ≤ old k) (m : IsMinimiser k (2 * μ) (P ⊓ N) (A ⊔ K) M) (r : R.Countable) (t : T.Countable)
    (n : On T N) (o : On (R ∪ T) M) (e : 0 < ε) (j : 0 < exc N K) (ρ : 0 < exc P A) (c : Z.Countable) (d : Disjoint Z R) :
    ∃ g, k g ∧ On Zᶜ g ∧ exc g A = rk g ∧ (1 - 3 * ε - ε ^ 2) * exc P A ≤ rk g ∧ ∀ Z : Set Site, Z.Countable → Disjoint Z T →
      ∃ U, k U ∧ U ≤ N ∧ On Zᶜ U ∧ rk U ≤ (1 + 2 * ε) * exc N K ∧ N ⊓ g ≤ P ⊓ U ⊔ M := by
  obtain ⟨rich, p, kp, kn, oP, oA, oN, oK, flat, small⟩ := h
  obtain ⟨δ, δ0, δ₁, δ₂⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε * exc N K ∧ δ ≤ ε ^ 2 * μ * exc P A / (1 + ε) := ⟨_, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨X, U, l, x, kx, ku, lu, u, ru, cost, span⟩ := Image.exists_span (J := M) (u := (1 + ε) * exc N K) rich r kn oN oP (all trivial) (all trivial) (by positivity) δ0
  replace kx := kx k le_rfl kp m.mem
  have codim : exc P X ≤ 3 * ε * μ * exc P A := by
    have a := (le_unnormalisedHull_inf_sup rich p.le kx kn x oA oN oK).trans (rawHull_le p.le m.mem)
    have b := mul_le_mul_of_nonneg_right (flat.trans (rawHull_le_add_excess p.le P X A)) j.le
    have c := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).1 δ₂) j.le
    refine le_of_mul_le_mul_left ?_ (mul_pos e j)
    linarith [m.eq, mul_nonneg p.le (exc_nonneg M (A ⊔ K))]
  obtain ⟨g, kg, lg, miss, -, rg⟩ := rich.exists_compl_in (X := A) (all trivial) kx
  obtain ⟨π, fix, og⟩ := exists_move r c (X := g) (by sites)
  refine ⟨perm π g, k.perm_mem _ kg, og, ?_, ?_, fun Z c d => ?_⟩
  · rw [← fix oA, Emb.excess_hom_eq, excess_eq_rank_sub_rank_inf₂, inf_comm, miss]; simp
  · rw [Emb.rk_eq, rg]
    refine le_of_mul_le_mul_left ?_ p
    linarith [flat.trans (rawHull_le p.le kx)]
  obtain ⟨σ, fix', ou⟩ := exists_move (r.union t) c (X := U) (by sites)
  refine ⟨perm σ U, k.perm_mem _ ku, fix' (On.inr n) ▸ (perm σ).mono lu, ou, by rw [Emb.rk_eq]; linarith, ?_⟩
  have := (perm σ).mono span
  simp only [Hom.map_inf, Hom.map_sup, fix' (On.inr n), fix' (On.inl x), fix' (On.inl oP), fix' o] at this
  exact le_trans (le_inf (inf_le_of_right_le (fix x ▸ (perm π).mono lg)) inf_le_left) this

end RankTwoForms.Descent.Twist
