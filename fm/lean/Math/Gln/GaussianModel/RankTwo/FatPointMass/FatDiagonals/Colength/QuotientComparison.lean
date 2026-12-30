import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.Colength.MovingIdealHulls
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.Colength.Schwarz

namespace RankTwoForms.Diagonals.Colength
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Lin.Sub Filter Topology SubsystemClass Hulls

section Term
variable {Ω : Lin} [Tensor Ω] {M V V₁ P g N A Y Z H : Ω.Sub Unit} {U : Set Site}

theorem excess_inf_inf_eq_mul_rank (x : Indep N g) (y : Indep A g) : exc (N ⊓ g) (A ⊓ g) = exc N A * rk g := by simpa using excess_inf_pow₃ x y

theorem excess_sup_inf_self (l : H ≤ N) (Y) : exc N (H ⊔ N ⊓ Y) = exc N (H ⊔ Y) := by rw [inf_comm, ← sup_inf_assoc_of_le _ l, excess_inf_self₂]

theorem excess_sup_inf_eq_mul_excess_top {S : Set Site} (l : H ≤ N) (n : On S N) (h : On S H) (y : On Sᶜ Y) : exc N (H ⊔ N ⊓ Y) = exc N H * exc ⊤ Y := by
  simpa [excess_sup_inf_self l] using excess_inf_sup_of_on_compl₂ n h (Class.top _) y

theorem excess_inf_le_image (l : V₁ ⊓ Z ≤ V) (m : Indep M Z) (v : Indep V₁ Z) (p : Indep P Z) (i : Indep g Z) (j : Indep P g) (k : Indep H g) :
    exc (M ⊓ Z) V ≤ exc M (V₁ ⊔ P ⊓ g) * rk Z + exc (P ⊓ Z) H * rk g + exc (H ⊓ g) V := by
  rw [← excess_inf_inf_eq_mul_rank m (v.sup_left (p.inf_left i)), ← excess_inf_inf_eq_mul_rank (j.inf_left i.symm) k, v.sup_inf (p.inf_left i), inf_right_comm]
  linarith [excess_triangle₄ (M ⊓ Z) (V₁ ⊓ Z ⊔ P ⊓ Z ⊓ g) V, excess_sup_le₂ (V₁ ⊓ Z) (P ⊓ Z ⊓ g) V, excess_eq_zero₂.2 l, excess_triangle₄ (P ⊓ Z ⊓ g) (H ⊓ g) V]

theorem image_le (l : V ≤ V₁) (v : V₁ ≤ N) (b : g ≤ N) (c : H ≤ N) (y : Y ≤ Z) (z : H ≤ Z) :
    exc g V + exc H V + exc N V₁ ≤ exc Z V + exc g (V₁ ⊔ Y) + exc N V + exc H V₁ := by
  have h₁ : exc N (V ⊔ N ⊓ Z) ≤ exc N (V ⊔ g) + (exc g (V₁ ⊔ Y) + exc V₁ (V ⊔ H)) := by
    rw [excess_sup_inf_self (l.trans v)]
    refine (excess_triangle₄ _ (V ⊔ g) _).trans (add_le_add le_rfl ?_)
    grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_left, zero_add, excess_triangle₄ g (V₁ ⊔ Y), excess_sup_le₂, excess_eq_zero₂.2 (le_sup_of_le_right y), add_zero, z]
  have h₂ := exc_sup_eq_sub_of_le v (V ⊔ H)
  rw [sup_right_comm, sup_of_le_right l, exc_sup_eq_sub_of_le c, exc_sup_eq_sub_of_le c] at h₂
  rw [exc_sup_eq_sub_of_le inf_le_left, exc_sup_eq_sub_of_le b] at h₁
  linarith [excess_mono₃ (inf_le_right : N ⊓ Z ≤ Z) (le_refl V)]

theorem exists_factors {J : SubsystemClass Ω} {F : Sys Ω} (e : sys N A = J.whole * F) (c : U.Countable) (n : On Uᶜ N) (a : On Uᶜ A) :
    ∃ (S : Set Site) (H P D M G : _), (S.Countable ∧ On (S \ U) H ∧ On (S \ U) P ∧ On (S \ U) D ∧ On (Sᶜ \ U) M ∧ On (Sᶜ \ U) G) ∧
      subsystemClassMk H P D = J ∧ sys M G = F ∧ P ⊓ M = N ∧ D ⊔ G = A := by
  obtain ⟨H, P, D, S, s, -, h, p, d, rfl⟩ := J.exists_off Set.countable_empty
  obtain ⟨M, G, T, -, j, m, g, rfl⟩ := F.exists_off s
  rw [whole_subsystemClassMk, sys_mul_of_disjoint j p d m g] at e
  obtain ⟨σ, e, e'⟩ := sys_eq_iff.1 e.symm
  obtain ⟨τ, f, o⟩ := exists_perm_off_family c (X := fun b : Bool => bif b then N else A) (Bool.rec a n) fun i => perm σ (![H, P, D, M, G] i)
  have off {X : Ω.Sub Unit} (x : On T X) : On (τ '' (σ '' S))ᶜ (perm τ (perm σ X)) := by
    simpa only [Equiv.image_compl] using On.image (On.image (On.compl x j) σ) τ
  exact ⟨_, _, _, _, _, _, ⟨(s.image σ).image τ, On.inter (On.image (On.image h σ) τ) (o 0), On.inter (On.image (On.image p σ) τ) (o 1),
    On.inter (On.image (On.image d σ) τ) (o 2), On.inter (off m) (o 3), On.inter (off g) (o 4)⟩, by simp, by simp, by simpa [← e] using f true, by simpa [← e'] using f false⟩

end Term

variable {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {X Q : ℕ → Sys (Fun K.k)} {ε : ℝ}

set_option maxHeartbeats 800000 in
theorem thins_compare (h : O.Small B) (t : Tendsto u (hyperfilter ℕ) atTop) (x : (K.scaled u).Line X) (e : 0 < ε) :
    ∀ᶠ p in thins O B u, ∀ᶠ n in hyperfilter ℕ, letI q := p.fat.probe n; ∀ (U : Set Site) N A, U.Countable → Disjoint q.sites U → On U N → On U A →
      sys N A = X n → ∃ H P D E, (On Uᶜ H ∧ On Uᶜ P ∧ On Uᶜ D) ∧ subsystemClassMk H P D = O.moving B (u n) * full (p.pad n) ∧ K.S.V.const E ∧ E ≤ P ⊓ N ∧
        (∀ S, On S (P ⊓ N) → On S (D ⊔ A) → On S E) ∧ exc E (D ⊔ A) ≤ ε * (exc P D * exc N A) ∧ ∀ Z ≤ N, On U Z →
          exc (P ⊓ N) (H ⊓ N ⊔ E ⊔ P ⊓ Z) ≤ O.weight B * p.κ n * exc P D * (exc N A - exc (q.part ⊓ Z) (q.value N A) / p.fat.mass n + ε * (exc N A + rk Z)) := by
  have w0 := h.weight_pos
  have e' : 0 < ε / 8 := by positivity
  obtain ⟨δ, d, δ₁, δ₂⟩ : ∃ δ > 0, δ ≤ ε / 8 ∧ δ ≤ ε / 8 * O.weight B := ⟨_, lt_min e' (mul_pos e' w0), min_le_left .., min_le_right ..⟩
  filter_upwards [thins_span h t e', thins_corank h t x d, tendsto_fat_fatPointFilter.eventually ((fatPointFilter_line .one).and (fatPointFilter_line x))] with p span corank ⟨one, serves⟩
  filter_upwards [span, corank, one.corank e', serves.excess_le_centreImageRankLeak e', h.eventually_centreImageRankLeak_moving_le t (p.line.over.mul x.over) e', p.eq, p.line.over, p.box.even.over, x.over]
    with n span corank one leak lh eq op of ox U N A cU off oN oA s
  have := (p.fat.probe n).on_part; have := (p.fat.probe n).on_kernel
  obtain ⟨S, H, P, D, F, G, ⟨cS, oH, oP, oD, oF, oG⟩, j, f, part, ker⟩ := exists_factors (J := O.moving B (u n) * full (p.pad n)) (F := p.rest n)
    ((p.fat.eq n).trans (by rw [← eq, whole_mul, Origin.whole_moving, whole_full]; ac_rfl)) cU (by sites) (by sites)
  have ⟨kN, fA, r0⟩ := Sys.over_sys.1 (s ▸ ox : (sys N A).Over K.S.V.const K.S.V.field)
  have ⟨kF, fG, g0⟩ := Sys.over_sys.1 (f ▸ of : (sys F G).Over K.S.V.const K.S.V.field)
  obtain ⟨g, kg, lg, og, dis, rg⟩ := Jets.exists_section kF fG (cS.union cU) (by sites) (by sites)
  have eg : exc g G = exc F G := by simp [excess_eq_rank_sub_rank_inf₂ g, dis, rg]
  have p0 := (O.moving_of_eq B _ op j).2.2
  have j' : subsystemClassMk (H ⊓ N) (P ⊓ N) (D ⊔ A) = O.moving B (u n) * full (p.pad n * X n) := by
    rw [full_mul, ← mul_assoc, ← j, ← s, full_sys, subsystemClassMk_mul oH oP oD] <;> sites
  have m := (O.moving_of_eq B _ (op.mul ox) j').1
  obtain ⟨E, kE, lE, on, share, corank⟩ := corank _ _ _ j'
  specialize lh _ _ _ j'
  rw [excess_inf_sup_of_on_compl₂ oP oD (by sites) (by sites)] at share corank lh
  refine ⟨H, P, D, E, ⟨by sites, by sites, by sites⟩, j, kE, lE, on, share.trans (by gcongr; linarith), fun Z l oZ => ?_⟩
  have oE := on (S ∪ U) (by sites) (by sites)
  have oV := (p.fat.probe n).on_value (S := ∅) (Class.top _) (Class.bot _)
  clear on
  have rank : exc (p.fat.probe n).part (p.fat.probe n).kernel = exc P D * exc F G := by rw [← part, ← ker, excess_inf_sup_of_on_compl₂ oP oD] <;> sites
  have le : P ⊓ g ≤ (p.fat.probe n).part := part ▸ inf_le_inf_left _ lg
  replace span := span (H ⊓ g) (P ⊓ g) (sys g G) ⟨Sys.over_sys.2 ⟨kg, fG, eg ▸ g0⟩, by simp [eg, rg]⟩
    (by rw [mul_comm (sys g G), full_mul, ← mul_assoc, ← j, ← ker, full_sys, subsystemClassMk_mul oH oP oD] <;> sites) le (by rw [rank, ← ker, excess_inf_sup_of_on_compl₂ oP oD, eg] <;> sites)
  replace one := (one ⊤ ⊥ rfl (Class.top _) (Class.bot _)).2
  simp only [inf_top_eq, excess_bot₂, rk_top, Nat.card_unique, Nat.cast_one, mul_one] at one
  have mE := Ground.Moving.of_const kE m.source m.kernel lE
  have src : (p.fat.probe n).part ⊓ N = P ⊓ N ⊓ F := by rw [← part, inf_right_comm]
  replace leak := leak N A ((H ⊓ N ⊔ E) ⊓ F) s (by sites) (by sites) (Class.inf _ (m.sup mE).part (K.S.V.le kF)) (src ▸ inf_le_inf_right _ (m.sup mE).le)
  rw [src, ← ker, sup_right_comm D, O.centreImageRankLeak_mul B _ (S := S ∪ U) (m.sup mE) kF fG (by sites) (by sites) (by sites) (by sites) (by sites)] at leak
  have key := excess_inf_le_image (M := (p.fat.probe n).part) (V₁ := (p.fat.probe n).value ⊤ ⊥) (V := (p.fat.probe n).value N A) (P := P) (g := g) (H := H ⊓ N ⊔ E)
    ((inf_le_inf_left _ l).trans (by
      simpa using (p.fat.probe n).value_inf_le (S := ∅) K.S.V.const.top kN (Class.top _) (Class.bot _) (by sites) A))
    (by sites) (by sites) (by sites) (by sites) (by sites) (by sites)
  have κ0 := p.κ_pos n
  have := rk_nonneg Z
  grw [O.centreImageRankLeak_sup_le B _ m mE, lh, O.centreImageRankLeak_le_excess_of_const B _ mE kE, share, δ₁] at leak
  grw [exc_sup_eq_sub_of_le le, rg, one, ← span, excess_mono₃ (inf_le_inf_left (H ⊓ N ⊔ E) lg) le_rfl, leak] at key
  grw [exc_sup_eq_sub_of_le (inf_le_inf_left _ l), corank, δ₂]
  simp only [MovingFatPoint₂.mass, rank, Thin.κ] at key κ0 ⊢
  field_simp
  linear_combination 8 * key + 6 * O.weight B * ε * p.fat.frame.κ n * exc P D * exc F G * this

theorem exists_image {T : MovingFatPoint₂ O B u} (x : T.Serves X) (y : T.Serves (X * Q)) (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, letI q := T.probe n;
    ∀ (S : Set Site) N A Y R, S.Countable → Disjoint q.sites S → On S Y → On (q.sites ∪ S)ᶜ N → On (q.sites ∪ S)ᶜ A → On q.sitesᶜ R →
      sys N A = X n → sys ⊤ Y = Q n → K.S.V.const R → R ≤ N → ∃ Z ≤ N ⊓ Y ⊔ R, On q.sitesᶜ Z ∧ rk Z ≤ 2 * exc N A ∧
        T.mass n * ((1 - ε) * exc N A - exc (N ⊓ Y) (A ⊔ R)) ≤ exc (q.part ⊓ Z) (q.value N A) + exc q.part (q.value ⊤ Y ⊔ Y) * exc N A := by
  replace e : 0 < ε / 5 := by positivity
  filter_upwards [x.eventually_excess_value e, y.eventually_excess_value e, x.rational.over] with n x y ox S N A Y R c off oY oN oA oR s t kR l
  have m0 := T.mass_pos n
  generalize T.probe n = q at *
  have := q.on_part
  have ⟨kN, fA, _⟩ := Sys.over_sys.1 (s ▸ ox : (sys N A).Over K.S.V.const K.S.V.field)
  obtain ⟨b, kb, lb, ob, db, rb⟩ := Jets.exists_section kN fA (q.countable.union c) oN oA
  obtain ⟨C, kC, lC, oC, dC, rC⟩ := Jets.exists_section kR fA q.countable oR (by sites)
  refine ⟨b ⊓ Y ⊔ C, by gcongr, by sites, by grw [rk_sup_le, inf_le_left, rb, rC, l, two_mul], ?_⟩
  have oV := q.on_value (Class.top _) oY
  replace x (C o k l) := abs_le.1 (x N A C s (by sites) (by sites) o k l)
  replace y (C o k l) := abs_le.1 (y N (A ⊔ Y) C (by rw [Pi.mul_apply, ← s, ← t, sys_mul oN oA, inf_top_eq] <;> sites) (by sites) (by sites) o k l)
  have x₁ := (x b (by sites) kb lb).1
  have x₂ := (x C oC kC (lC.trans l)).1
  have x₃ := (x N (by sites) kN le_rfl).2
  have y₁ := (y N (by sites) kN le_rfl).1
  have y₂ := (y C oC kC (lC.trans l)).2
  have le : q.value N A ≤ q.value N (A ⊔ Y) := q.value_mono kN kN le_rfl le_sup_left
  have big : q.value ⊤ Y ⊓ b ≤ q.value N (A ⊔ Y) := by
    grw [lb]; simpa [sup_comm] using q.value_inf_le K.S.V.const.top kN (Class.top _) oY oN A
  have quot : exc (q.part ⊓ b) (q.value N (A ⊔ Y) ⊔ q.part ⊓ (b ⊓ Y)) ≤ exc q.part (q.value ⊤ Y ⊔ Y) * exc N A := by
    rw [← excess_sup_inf_self ((q.value_le K.S.V.const.top Y).trans inf_le_left), ← rb, ← excess_inf_inf_eq_mul_rank (by sites) (by sites), Indep.sup_inf (by sites) (by sites)]
    exact excess_mono₃ le_rfl (sup_le_sup big (by order))
  have rel : exc N (A ⊔ R) ≤ exc N (A ⊔ Y ⊔ R) + exc (N ⊓ Y) (A ⊔ R) := by
    have k : N ⊓ (A ⊔ Y) = N ⊓ A ⊔ N ⊓ Y := by simpa using kernel_inf_sup oN oA (Class.top _) (by sites : On _ Y)
    rw [← sub_le_iff_le_add, ← exc_sup_eq_sub_of_le inf_le_left, sup_comm (A ⊔ Y), ← excess_sup_inf_self l, k]
    exact excess_mono₃ le_rfl (by order)
  have key := image_le (Z := q.part ⊓ (b ⊓ Y ⊔ C)) le (q.value_le kN _) (inf_le_inf_left _ lb) (inf_le_inf_left _ (lC.trans l))
    (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  rw [exc_sup_eq_sub_of_le l, exc_sup_eq_sub_of_le l] at rel
  rw [excess_eq_rank_sub_rank_inf₂ b, db, rk_bot, rb] at x₁
  rw [excess_eq_rank_sub_rank_inf₂ C, dC, rk_bot, rC] at x₂
  linear_combination key + quot + x₁ + x₂ + x₃ + y₁ + y₂ + T.mass n * (rel + excess_mono₃ lC (le_refl (A ⊔ Y)) +
    2 * (ε / 5) * excess_mono₃ (le_refl N) (le_sup_left : A ≤ A ⊔ Y))

end RankTwoForms.Diagonals.Colength
