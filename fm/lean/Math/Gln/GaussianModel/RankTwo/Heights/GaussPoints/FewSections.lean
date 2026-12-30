import Gln.GaussianModel.RankTwo.Foundations.Cuts.Dimension
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.HallLemma
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.PetridisInequality
import Gln.GaussianModel.MaassForms.Variety.Hull.Product

namespace RankTwoForms.Heights.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Samp

variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {P : Type} {w : Weight P} {t q r d d₀ δ δ₀ D Λ ε : ℝ}

theorem exists_relations {S R : Set Site} {X Y Y₀ J J₀ : K.Sub Unit} {A B : P → K.Sub Unit} [HasLim A] [HasLim B] (s : S.Countable)
    (d : Disjoint S R) (p : IsPetridis ⊤ R t X ⊤ (J ⊔ Y₀) Y) (t0 : 0 ≤ t) (y : On S Y) (y₀ : On S Y₀) (j : On (S ∪ R) J) (j₀ : On Rᶜ J₀)
    (a : ∀ z, On S (A z)) (b : ∀ z, On R (B z)) (rank : ∀ z, exc ⊤ (B z) = q) (q0 : 0 ≤ q) (share : w.share (fun z => A z ⊔ B z) J ≤ q * δ) (m : ℕ) :
    ∃ (C : _) (_ : HasLim C) (I : _), (∀ z, On (S ∪ R)ᶜ (C z)) ∧ On Rᶜ I ∧ sampledSystem₂ ⊤ C = sampledSystem₂ ⊤ B ^ m ∧
      exc Y (Y₀ ⊔ I) ≤ t ^ m * exc Y J₀ ∧ w.share (fun z => A z ⊔ C z) I ≤ q ^ m * (w.share A J₀ + m * δ) := by
  induction m with
  | zero => exact ⟨fun _ => ⊥, inferInstance, J₀, by simp, j₀, rfl, by simpa using excess_mono₃ (le_refl Y) le_sup_right, by simp⟩
  | succ m ih =>
  obtain ⟨C, _, I, oC, oI, e, corank, small⟩ := ih
  have big := p.exc_le_petridis (S := S ∪ R) (M := ⊤) (Y := Y₀ ⊔ I) rich_top (by sites) (by sites) (by sites) trivial (by simp) trivial (by sites)
  have eq : sampledSystem₂ ⊤ (fun z => C z ⊔ B z) = sampledSystem₂ ⊤ B ^ (m + 1) := by
    rw [pow_succ, ← e, sampledSystem_mul (S := Rᶜ) (by simp) (by sites) (by simp) (by sites), inf_idem]
  have rC (z) : exc ⊤ (C z) = q ^ m := by simpa only [rank_sampledSystem, rank_pow, rank] using congr(($e).rank z)
  obtain ⟨T, u, oJ, oT⟩ := exists_common_sites (J ⊔ I) fun z => C z ⊔ B z
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint s u p.countable d.symm
  have still {X : K.Sub Unit} (x : On S X) : perm g X = X := On.fixed x fix
  have move {X : K.Sub Unit} (x : On T X) (o : On Sᶜ X) : On (S ∪ R)ᶜ (perm g X) := On.mono (On.image (On.inter x o) g) <| by
    rintro _ ⟨x, ⟨a, b⟩, rfl⟩ (h | h)
    exacts [b (g.injective (fix _ h) ▸ h), off.notMem_of_mem_left h ⟨x, a, rfl⟩]
  refine ⟨fun z => perm g (C z ⊔ B z), inferInstance, _, fun z => move (oT z) (by sites), On.compl (On.image oJ g) off,
    by rw [← eq, ← sampled_perm g ⊤ fun z => C z ⊔ B z]; simp, ?_, ?_⟩
  · conv_lhs => rw [← still y, ← still y₀, ← Hom.map_sup, Emb.excess_hom_eq]
    grw [pow_succ', mul_assoc, ← corank]
    simp only [inf_top_eq] at big
    exact (excess_mono₃ le_rfl (by order)).trans big
  have x : w.share (fun z => A z ⊔ (C z ⊔ B z)) J = w.share (fun z => A z ⊔ B z) J * q ^ m := by
    simp only [Weight.share, ← w.mul_const]; congr 1; ext z
    rw [← rC z, ← excess_inf_sup_of_on_compl₂ j (by sites) (by simp) (oC z), inf_top_eq, sup_comm (C z), sup_assoc]
  have y : w.share (fun z => A z ⊔ (C z ⊔ B z)) I = w.share (fun z => A z ⊔ C z) I * q := by
    simp only [Weight.share, ← w.mul_const]; congr 1; ext z
    rw [← rank z, ← excess_inf_sup_of_on_compl₂ oI (by sites) (by simp) (by sites), inf_top_eq, sup_assoc]
  have e (z) : A z ⊔ perm g (C z ⊔ B z) = perm g (A z ⊔ (C z ⊔ B z)) := by rw [Hom.map_sup _ (A z), still (a z)]
  simp only [e, w.share_emb]
  grw [w.share_sup_le, x, y, share, small]
  exact le_of_eq (by push_cast; ring)

theorem exists_gap {N M Z G : Samp K P} (size : Z.size = 1) (rank : ∀ z, Z.rank z = G.size) (g : G.IsSub Z) (r0 : 0 ≤ r) (r1 : r ≤ M.size)
    (rel : (N * M * Z).DimLE w d (G.size * δ)) (rel₀ : (N * M).DimLE w d₀ δ₀) (t0 : 0 ≤ t) (l : 0 ≤ Λ) (e : 0 < ε)
    (grow : ∀ X, (N * G).IsSub X → X.IsSub (N * Z) → D ≤ r * ((N * Z).size - X.size) + (M * X).hull w Λ) :
    ∃ Y : Samp K P, Y.IsSub (N * M) ∧ (t - G.size) * ((N * M).size - Y.size) ≤ d - D + Λ * (G.size * δ) + ε ∧ ∀ m : ℕ, ∀ Λ ≥ 0,
      (Y * Z ^ m).hull w Λ ≤ r * (N * Z ^ m).hull w Λ + t ^ m * d₀ + Λ * (G.size ^ m * (δ₀ + m * δ)) := by
  obtain ⟨G, T, B, _, -, rfl, rfl⟩ := g
  obtain rfl : T = ⊤ := rk_eq_card.1 (by simpa using size)
  obtain ⟨R, cR, oG, oB⟩ := exists_common_sites G B
  obtain ⟨N, A, S₁, c₁, d₁, oN, oA, -, rfl⟩ := N.exists_off cR
  obtain ⟨M, C, S₂, c₂, d₂, oM, oC, -, rfl⟩ := M.exists_off (cR.union c₁)
  have := HasLim.of_on c₁ oA; have := HasLim.of_on c₂ oC
  have eNM : sampledSystem₂ N A * sampledSystem₂ M C = _ := sampledSystem_mul oN oA (by sites) (by sites)
  rw [eNM] at rel rel₀ ⊢
  rw [sampledSystem_mul (S := Rᶜ) (by sites) (by sites) (by simp) (by sites), inf_top_eq] at rel
  rw [sampledSystem_mul oN oA (by sites) (by sites), sampledSystem_mul oN oA (by simp) (by sites), inf_top_eq] at grow
  obtain ⟨⟨_, i, corank, share⟩, _, i₀, corank₀, share₀⟩ := And.intro rel rel₀
  obtain ⟨J, lJ, rfl⟩ := isSub_iff.1 i
  obtain ⟨J₀, lJ₀, oJ₀, rfl⟩ := i₀.exists_off cR (by sites) (by sites)
  simp only [size_sampled, rank_sampledSystem, mean_rank_sampled, ← excess_of_ge₂ lJ, ← excess_of_ge₂ lJ₀] at corank share corank₀ share₀ rank r1 ⊢
  clear rel rel₀ i i₀ eNM size
  obtain ⟨U, cU, oJ⟩ := exists_on J
  obtain ⟨f, gen⟩ := exists_isGeneral (T := R ∪ S₁ ∪ U \ S₂) c₂ ((cR.union c₁).union (cU.mono Set.sdiff_subset)) (by sites) oM r0 r1
  have := gen.neBot
  obtain ⟨H, ⟨lH, rfl, oH⟩, hall⟩ := (gen.mem.and (gen.hall_one (X := N) (J := J ⊔ N ⊓ G ⊓ M) (by sites) (by sites) e)).exists
  have prime : D ≤ exc (N ⊓ H ⊔ N ⊓ G ⊓ M) J + Λ * (rk G * δ) + ε := by
    have oX := hallSub_off (S := S₂) (N := M) (r := rk H) (X := N) (J := J ⊔ N ⊓ G ⊓ M) (by sites)
    have lX := hallSub_le (S := S₂) (N := M) (r := rk H) (X := N) (J := J ⊔ N ⊓ G ⊓ M)
    rw [hallRank] at hall; generalize hallSub S₂ M (rk H) N _ = X at hall oX lX
    have a := grow (sampledSystem₂ (X ⊔ N ⊓ G) _) (isSub_sampled_of_le le_sup_right) (isSub_sampled_of_le (sup_le lX inf_le_left))
    rw [mul_comm (sampledSystem₂ M C), sampledSystem_mul (S := S₂ᶜ) (by sites) (by sites) (by sites) (by sites), hull_sampled _ _ _ l, Indep.sup_inf (by sites) (by sites)] at a
    simp only [size_sampled, sup_right_comm _ (B _), pow_unit] at a hall
    grw [w.hull_le _ _ _ J, share, ← rk_mono (le_sup_left (a := X))] at a
    rw [excess_sup_eq_add₅] at a ⊢; linarith
  clear hall grow gen
  obtain ⟨S, cS, sub, oH'⟩ := Site.exists_large ((Site.eventually_subset ((c₁.union c₂).union cU)).and (eventually_on H))
  replace oH' := On.inter oH' oH
  obtain ⟨Y, p, oY, -⟩ := exists_isPetridis ⊤ t0 cR (Class.top _) (N ⊓ M) (J ⊔ N ⊓ H)
  replace oY := oY (S \ R) (by sites) (by sites)
  refine ⟨_, isSub_sampled_of_le p.le, ?_, fun m Λ l => ?_⟩
  · have a := p.min (Y := N ⊓ M) trivial le_rfl (by sites)
    have b := excess_triangle₄ (N ⊓ G ⊓ M) Y (J ⊔ N ⊓ H)
    rw [inf_right_comm N G, excess_inf_eq_mul_rk₂ (S := Rᶜ) (A := Y) (by sites) (by sites) (by sites), excess_of_ge₂ p.le] at b
    rw [sup_comm, excess_sup_eq_add₅, inf_right_comm N G] at prime
    rw [inf_top_eq, inf_top_eq, exc_sup_eq_sub_of_le (inf_le_inf_left N lH)] at a
    rw [size_sampled]; linarith
  obtain ⟨E, _, I, oE, -, eq, a, b⟩ := exists_relations (A := fun z => A z ⊔ C z) (cS.mono Set.sdiff_subset) Set.disjoint_sdiff_left p t0 oY (by sites)
    (by sites) oJ₀ (by sites) oB rank (rk_nonneg _) share m
  rw [← eq, sampledSystem_mul oY (by sites) (by simp) (by sites), sampledSystem_mul oN oA (by simp) (by sites), hull_sampled _ _ _ l, hull_sampled _ _ _ l, inf_top_eq, inf_top_eq,
    mul_comm (rk H), ← w.hull_inf_const (S := S₁ ∪ Sᶜ) (by sites) (by sites) (by sites) l]
  have := rk_nonneg G
  grw [w.hull_le_add_excess _ Y (N ⊓ H ⊔ I), w.hull_sup_le _ _ _ l, w.hull_le_mul _ I, a, b, share₀, excess_mono₃ p.le le_rfl, corank₀, add_right_comm]
  gcongr with z; exact le_sup_left

end RankTwoForms.Heights.Gauss
