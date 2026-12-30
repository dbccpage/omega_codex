import Gln.GaussianModel.SteinbergForms.Descent.Shadows.NarrowFactor
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.TestParts
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.TestProduct

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass SteinbergRankThree.Picard.Slices Real Finset Weight Shadow Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] {I I' : Type} [DecidableEq I] [Fintype I]
  [DecidableEq I'] [Fintype I'] {w w' : Weight I} {G G' : Cx Ω (Finset I)} {P : Class Ω} {Z : Set Site} {ε : ℝ} {J S₀ : Finset I}

abbrev Test.relabel (T : Test Ω I) (f : I ↪ I') : Test Ω I' :=
  { T with
    coins := T.coins.map f
    corner a := (T.corner a).map f
    corner_subset a := map_subset_map.2 (T.corner_subset a)
    support r := ⟨(T.support r).1, map_subset_map.2 (T.support r).2⟩
    graded n S := Kernel.ite_mem T fun m R => m = n ∧ R.map f = S }

namespace Test
variable {T : Test Ω I} {C : CoinSiteAssignment Ω I}

structure Correct (T : Test Ω I) (C : CoinSiteAssignment Ω I) (w : Weight I) (Z : Set Site) (ε : ℝ) : Prop where
  stable : w.IsStable
  countable : Z.Countable
  disjoint : Disjoint Z C.all
  on_part (S) : On (Z ∪ ⋃ k ∈ T.coins \ S, C.sites k) (T.part S)
  near {Ω' : Lin} [Tensor Ω'] [Complete Ω'] [IsRich Ω'] (e : SitedFieldEmbedding Ω Ω') {G : Cx Ω' (Finset I)} {S₀} :
    G.In (((C.map e).drop T.coinsᶜ).within (On Zᶜ)) → Disjoint S₀ T.coins →
      ∑ᶠ n : ℤ, |((T.map e.toHom).act G).h n S₀ / C.unit S₀ - ((C.map e).drop T.coinsᶜ).rank (w.mul (single S₀) T.coins) (n * π - π / 2) G| ≤
        ε * ∑ S ∈ T.coins.powerset, G.size (S ∪ S₀) / C.unit (S ∪ S₀)

variable (C) in
theorem exists_correct (s : w.IsStable) (J : Finset I) {R : Set Site} (r : R.Countable) (e : 0 < ε) :
    ∃ (T : Test Ω I) (Z : Set Site), T.coins = J ∧ Disjoint Z R ∧ T.Correct C w Z ε := by
  have s' := s.mul J (.single ∅)
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt e (∑ S, C.unit (S ∩ J) / C.unit S)
  obtain ⟨m, H⟩ := (Nice.uniform C.μ s' (disjoint_empty_left J) p).exists
  obtain ⟨D, h, d⟩ := exists_nice C s' (-(π / 2)) (disjoint_empty_left J) (by simp +contextual [Weight.mul, single]) (r.union C.countable_all) m
  rw [Set.disjoint_union_right] at d
  have c : ((D.test J).twist 0).coins = J := by simp [Datum.test, h.sound.coins]
  refine ⟨_, D.Z, c, d.1, s, h.sound.countable, d.2, fun S => ?_, fun {Ω'} _ _ _ e G S₀ g d => Nice.finsum_le fun F => ?_⟩
  · rw [Nice.part_eq, c]; refine inf_right_comm (D.test J).sub .. ▸ (On _).inf (Nice.on_part h.sound.coins (On.inl h.sound.on_kernel) J.nodup_toList fun k m n => ?_) ((On _).comap (On _).bot)
    rw [mem_toList] at m
    exact On.mono (h.sound.generic k m).on_sites (Set.union_subset (fun _ h => .inr (Set.mem_biUnion (mem_sdiff.2 ⟨m, n⟩) h)) ((h.sound.subset k m).trans Set.subset_union_left))
  rw [c] at g d ⊢
  obtain ⟨i, k⟩ := Nice.rank_face (C := C.map e) (C' := C.map e) (J := J) (G := G) (S₀ := S₀) (P := On D.Zᶜ) (.refl I) (by simp) s s (by simp) (by simpa) (by simpa)
  have H := H Ω' ((C.map e).drop Jᶜ) _ _ rfl ((h.map e).congr ⟨rfl, by simp +contextual⟩) _ i F
  have x (n) : (D.image e.toHom id).h J 0 ∅ n (Nice.faceOf G (.refl I) J S₀) = ((((D.test J).twist 0).map e.toHom).act G).h n S₀ := by
    rw [Datum.h, Datum.test, Nice.test_map, h_value, Nice.twist_map]
    exact Nice.h_act_comap _ _ (fun R m => by simp [h.sound.coins] at m ⊢; rw [inter_eq_left.2 m, d.sdiff_eq_left, union_comm]) n
  have u := C.unit_pos
  rw [map_refl, show (C.map e).unit = C.unit from rfl] at k
  simp only [x, neg_add_eq_sub] at H
  simp only [k, ← sub_div, abs_div, abs_of_pos (u _), ← sum_div]
  have z (S) := div_nonneg (G.size_nonneg S) (u S).le
  refine (div_le_div_of_nonneg_right H (u _).le).trans (le_trans ?_ (mul_le_mul_of_nonneg_right l.le (sum_nonneg fun _ _ => z _)))
  rw [mul_comm _ δ, mul_assoc, mul_div_assoc, CoinSiteAssignment.size, sum_div, sum_mul]; gcongr δ * ∑ S, ?_ with S
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (single_le_sum (fun _ _ => z _) (mem_powerset.2 (inter_subset_right (s₁ := S)))) (div_pos (u _) (u _)).le)
  have := u (S ∩ J)
  change G.size ((S ∩ J).map _ ∪ S₀) / C.unit S / _ = _
  rw [map_refl, show C.unit (_ ∪ _) = C.unit (S ∩ J) * C.unit S₀ from prod_union (d.symm.mono_left inter_subset_right)]; field

namespace Correct
variable (h : T.Correct C w Z ε)
include h

theorem map (e : SitedFieldEmbedding Ω Ω') : (T.map e.toHom).Correct (C.map e) w Z ε :=
  ⟨h.stable, h.countable, h.disjoint, fun S => by simpa only [part, GaussianFoundations.Hom.map_map, CoinSiteAssignment.map] using e.on (h.on_part S), fun e' _ _ => h.near (e'.comp e)⟩

theorem copy (σ : Equiv.Perm Site) : (T.map (perm σ).toHom).Correct (C.copy σ) w (σ '' Z) ε := by
  refine ⟨h.stable, h.countable.image _, ?_, fun S => ?_, fun {Ω'} _ _ _ e G S₀ g d => ?_⟩
  · simpa only [CoinSiteAssignment.all, CoinSiteAssignment.copy, Set.image_iUnion, Set.image_union] using (Set.disjoint_image_iff σ.injective).2 h.disjoint
  · simpa only [part, GaussianFoundations.Hom.map_map, CoinSiteAssignment.copy, Set.image_iUnion, Set.image_union] using On.image (h.on_part S) σ
  obtain ⟨G, rfl⟩ : ∃ E : Cx Ω' (Finset I), E.map (perm σ).toHom = G := ⟨G.map (perm σ⁻¹).toHom, by simp only [Cx.map, perm_perm_inv]⟩
  have c : ((C.copy σ).map e).drop T.coinsᶜ = ((C.map e).drop T.coinsᶜ).copy σ := by
    simp [CoinSiteAssignment.drop, CoinSiteAssignment.copy, CoinSiteAssignment.map, apply_ite (σ '' ·), apply_ite (perm σ ·), CoinSiteAssignment.still, e.map_perm]
  have k (C : CoinSiteAssignment Ω' I) : (C.copy σ).copy σ⁻¹ = C := by simp [CoinSiteAssignment.copy, Set.image_image]
  simp only [c, show (C.copy σ).unit = C.unit from rfl] at g ⊢
  replace g : G.In (((C.map e).drop T.coinsᶜ).within (On Zᶜ)) := fun n S =>
    ⟨by simpa only [k, perm_inv_perm] using CoinSiteAssignment.cls_copy (g n S).1 σ⁻¹, on_image_perm.1 (σ.image_compl Z ▸ (g n S).2)⟩
  have t : (T.map (perm σ).toHom).map e.toHom = (T.map e.toHom).map (perm σ).toHom := by simp only [Test.map, e.map_perm]
  refine le_trans (le_of_eq (finsum_congr fun n => ?_)) ((h.near e g d).trans_eq (by simp only [Cx.size_map]))
  rw [t, Nice.act_map, Cx.h_map, CoinSiteAssignment.rank_copy (h.stable.mul _ (.single _)) (g · · |>.1)]

theorem congr {C' : CoinSiteAssignment Ω I} (a : C.Agree C' T.coins) (d : Disjoint Z C'.all) : T.Correct C' w Z ε := by
  refine ⟨h.stable, h.countable, d, fun S => ?_, fun e G S₀ => ?_⟩
  · rw [← Set.iUnion₂_congr fun k m => (a.2 k (Finset.mem_sdiff.1 m).1).1]; exact h.on_part S
  · rw [← Nice.drop_eq (C := C.map e) (C' := C'.map e) ⟨a.1, fun k m => by simp [a.2 k m]⟩, show C'.unit = C.unit by unfold CoinSiteAssignment.unit; rw [a.1]]; exact h.near e

theorem relabel {C' : CoinSiteAssignment Ω I'} {u : Weight I'} (f : I ↪ I') (c : C'.comap f = C) (d : Disjoint Z C'.all) (s : u.IsStable)
    (e : ∀ S ⊆ T.coins, u (S.map f) = w S) : (T.relabel f).Correct C' u Z ε := by
  subst c
  refine ⟨s, h.countable, d, fun S => ?_, fun {Ω'} _ _ _ φ G S₀ g d => ?_⟩
  · by_cases! m : ∃ R : Finset I, R.map f = S
    · obtain ⟨R, rfl⟩ := m; simpa [part, ← Finset.map_sdiff, -Finset.mem_sdiff] using h.on_part R
    · rw [show (T.relabel f).part S = ⊥ from le_bot_iff.1 (Lin.Sub.map_le_iff.2 fun _ _ => by simp [m, funext_iff])]; in_class
  obtain ⟨i, k⟩ := Nice.rank_face (C := (C'.comap f).map φ) f (by simp) h.stable s e d g
  have x (n) : (((T.relabel f).map φ.toHom).act G).h n S₀ = ((T.map φ.toHom).act (Nice.faceOf G f T.coins S₀)).h n ∅ := by
    simp only [Cx.h, Cx.cycles, Cx.bounds, empty_sdiff, empty_union, inter_eq_left.2 (T.corner_subset _), show S₀ \ T.coins.map f = S₀ from d.sdiff_eq_left, union_comm S₀]; rfl
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (h.near φ i (disjoint_empty_left _)) (inv_pos.2 (C'.unit_pos S₀)).le).trans_eq ?_)
  · rw [finsum_mul]; refine finsum_congr fun n => ?_
    rw [x]; erw [k]; rw [show (C'.map φ).unit = C'.unit from rfl, ← sub_div, abs_div, abs_of_pos (C'.unit_pos _), show (C'.comap f).unit ∅ = 1 from rfl, div_one]; rfl
  · rw [mul_assoc, sum_mul, show (T.relabel f).coins.powerset = T.coins.powerset.map (mapEmbedding f).toEmbedding by ext; simp [subset_map_iff, eq_comm], sum_map]
    congr! 2 with S m
    rw [mem_powerset] at m
    change G.size (((S ∪ ∅) ∩ T.coins).map f ∪ S₀) / _ * _ = G.size (S.map f ∪ S₀) / C'.unit (S.map f ∪ S₀)
    rw [Nice.unit_face f d m, union_empty, inter_eq_left.2 m]; ring

theorem on_sub : On (Z ∪ ⋃ k ∈ T.coins, C.sites k) T.sub :=
  Nice.mem_of_part fun S => On.mono (h.on_part S) (Set.union_subset_union_right _ (Set.biUnion_subset_biUnion_left (coe_subset.2 sdiff_subset)))

theorem near_self (g : G.In ((C.drop T.coinsᶜ).within (On Zᶜ))) (d : Disjoint S₀ T.coins) :
    ∑ᶠ n : ℤ, |(T.act G).h n S₀ / C.unit S₀ - (C.drop T.coinsᶜ).rank (w.mul (single S₀) T.coins) (n * π - π / 2) G| ≤
      ε * ∑ S ∈ T.coins.powerset, G.size (S ∪ S₀) / C.unit (S ∪ S₀) := h.near (.id Ω) g d

theorem nonneg : 0 ≤ ε := by
  refine nonneg_of_mul_nonneg_left ((finsum_nonneg fun _ => abs_nonneg _).trans (h.near_self .one (disjoint_empty_left _)))
    (sum_pos (fun S _ => div_pos (lt_of_lt_of_le ?_ (Cx.h_le_size (n := 0))) (C.unit_pos _)) (powerset_nonempty _))
  simp [Cx.h, Cx.cycles, Cx.bounds, show (Lin.Sub.ker (0 : Mat Unit Unit) : Ω.Sub Unit) = ⊤ by ext; simp]

theorem isIn (g : G.In C.cls) : (T.act G).In (C.drop T.coins).cls :=
  (Nice.isIn_act (U := ∅) h.on_sub rfl h.disjoint (by simp) (by simp) (fun n S => ⟨g n S, by simp⟩) · · |>.1)

theorem h_act (g : G.In (C.within (On Zᶜ))) (d : Disjoint S₀ T.coins) :
    ∑ᶠ n : ℤ, |(T.act G).h n S₀ / C.unit S₀ - C.rank (w.mul (single S₀) T.coins) (n * π - π / 2) G| ≤ ε * C.size G := by
  have i : G.In ((C.drop T.coinsᶜ).within (On Zᶜ)) := fun n S => ⟨C.cls_le_drop _ _ (g n S).1, (g n S).2⟩
  simp only [C.rank_agree (C' := C.drop T.coinsᶜ) (J := T.coins) (S₀ := S₀) (h.stable.mul T.coins (.single S₀)) ⟨rfl, by simp +contextual⟩
    (by simp +contextual [Weight.mul, single]) (g · · |>.1) (i · · |>.1)]
  exact (h.near_self i d).trans (mul_le_mul_of_nonneg_left (Nice.face_le d) h.nonneg)

variable (g : G.In (C.within (On Zᶜ))) (s : w'.IsStable) (z : ∀ S, ¬Disjoint S T.coins → (w' S).1 = 0)
include g s z

theorem rank_act (θ : ℝ) : ∑ᶠ n : ℤ, |(C.drop T.coins).rank w' (θ + n * π) (T.act G) - C.rank (w.real.mul w' T.coins) (θ + n * π) G| ≤
    ε * (∑ S, (w' S).1) * C.size G := Nice.finsum_le fun F => by
  have u := C.unit_pos
  have s₀ := h.stable.mul T.coins (.single ∅)
  let E (S : Finset I) := G.comap (S ∩ T.coins ∪ · \ T.coins) fun _ _ l => union_subset_union_right (sdiff_subset_sdiff l le_rfl)
  have e (S) : (E S).In (C.drop T.coins).cls := fun n R => C.cls_drop.2 fun k m => (C.cls_iff.1 (g n _).1 k).imp_right fun h r => h (by simp [m, r])
  let B (δ : ℝ) (S) := (∑ R, (w' R).1 * ((E S).size R / C.unit R) + δ * C.size (E S)) / C.unit S
  let f (δ : ℝ) := δ * C.size (T.act G) + ε * ∑ S ∈ T.coins.powerset, B δ S + δ * ∑ S, B δ S + δ * C.size G
  refine le_trans (ge_of_tendsto (x := 𝓝[>] 0) ((Continuous.tendsto (f := f) (by fun_prop) 0).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun δ p => ?_)) ?_
  swap
  · simp only [f, B, zero_mul, zero_add, add_zero, mul_assoc, sum_div]
    rw [sum_comm, sum_mul]; refine mul_le_mul_of_nonneg_left (sum_le_sum fun R _ => ?_) h.nonneg
    by_cases d : Disjoint R T.coins
    swap; · simp [z R d]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Nice.face_le d) (Nice.weight_nonneg s R))
    rw [mul_sum]; refine sum_congr rfl fun S m => ?_
    rw [mem_powerset] at m
    change _ * (G.size (S ∩ T.coins ∪ R \ T.coins) / _) / _ = _
    rw [inter_eq_left.2 m, d.sdiff_eq_left, show C.unit (_ ∪ _) = C.unit S * C.unit R from prod_union (d.symm.mono_left m)]; ring
  obtain ⟨R, r, o⟩ := Nice.exists_sites G
  obtain ⟨m, U⟩ := (Nice.uniform C.μ ((Nice.stable_real h.stable).mul T.coins s) (disjoint_empty_left univ) p).exists
  obtain ⟨N, U₀, U', V⟩ := ((Nice.uniform C.μ s₀ (disjoint_empty_left T.coins) p).and ((Nice.uniform C.μ s (disjoint_empty_left T.coinsᶜ) p).and
    (Nice.nice_pair C h.stable s T.coins θ m))).exists
  obtain ⟨v, a, b⟩ := ((eventually_nice C s₀ (-(π / 2)) (disjoint_empty_left T.coins) (by simp +contextual [Weight.mul, single]) N).and
    (eventually_nice C s θ (disjoint_empty_left T.coinsᶜ) (by simpa [disjoint_iff_inter_eq_empty] using z) N)).exists
  obtain ⟨D', n', d', v'⟩ := b _ ((r.union C.countable_all).union h.countable)
  obtain ⟨D, n, d, v⟩ := a _ ((r.union C.countable_all).union n'.sound.countable)
  simp only [Set.disjoint_union_right] at d d'
  replace U' := U' Ω (C.drop T.coins) θ D' rfl (n'.congr ⟨rfl, by simp +contextual⟩)
  replace U := U Ω C θ _ rfl (V D D' n n' (v.trans v'.symm) d.2 (d.1.2.union_left d'.1.2)) G (Nice.isIn_off (g · · |>.1) o (d.1.1.union_left d'.1.1)) F
  simp only [Nice.h_pair n.sound n'.sound n.only n'.only] at U
  have c : ((D'.test T.coinsᶜ).twist 0).coins = T.coinsᶜ := by simp [Datum.test, n'.sound.coins]
  have on := Nice.on_test n'.sound 0
  simp only [Datum.h, h_value] at U'
  generalize (D'.test T.coinsᶜ).twist 0 = T' at U U' c on
  have i := Nice.isIn_act on c d'.1.2 d'.2 h.disjoint g
  have k (S) : (T'.act G).size S / C.unit S ≤ B δ S := div_le_div_of_nonneg_right (Nice.finsum_le fun F => by
    refine le_trans ?_ (add_le_add (CoinSiteAssignment.sum_rank_le s (e S) θ F) (U' _ (Nice.isIn_off (e S) (fun _ _ => o _ _) d'.1.1) F))
    rw [← sum_add_distrib]; refine sum_le_sum fun n _ => ?_
    have : ∀ n, (T'.act (E S)).h n ∅ = (T'.act G).h n S :=
      Nice.h_act_comap T' _ fun R m => by rw [c] at m ⊢; simp [(le_compl_iff_disjoint_right.1 m).sdiff_eq_left]
    rw [this]; exact sub_le_iff_le_add'.1 (le_abs_self _)) (u S).le
  have x₁ := U' _ (Nice.isIn_act h.on_sub rfl h.disjoint d'.2.symm d'.1.2 (Nice.isIn_off (g · · |>.1) o d'.1.1)) F
  rw [(T.commIso T' (c ▸ disjoint_compl_right) G).isQuasi.h_eq] at x₁
  have x₂ := h.near_self i (disjoint_empty_left _)
  simp only [show C.unit ∅ = 1 from rfl, div_one, union_empty, ← neg_add_eq_sub (π / 2)] at x₂
  replace x₂ := ((Nice.sum_le_finsum (Cx.finite_h _ _) (CoinSiteAssignment.finite_rank s₀ (i · · |>.1) _) F).trans x₂).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun S _ => k S) h.nonneg)
  have x₃ := (U₀ Ω (C.drop T.coinsᶜ) _ D rfl (n.congr ⟨rfl, by simp +contextual⟩) _ (Nice.isIn_act on c d'.1.2 d.2.symm d.1.2 (Nice.isIn_off (g · · |>.1) o d.1.1)) F).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun S _ => k S) (le_of_lt p))
  refine le_trans ?_ (add_le_add (add_le_add_three x₁ x₂ x₃) U)
  simp only [← sum_add_distrib]
  have k (a b c d e : ℝ) : |a - e| ≤ |b - a| + |b - c| + |d - c| + |d - e| := by clear * -; grind
  exact sum_le_sum fun _ _ => k _ _ _ _ _

theorem integral_act : ∫ θ, |(C.drop T.coins).rank w' θ (T.act G) - C.rank (w.real.mul w' T.coins) θ G| ≤ π * (ε * (∑ S, (w' S).1) * C.size G) :=
  Bump.integral_le ((Nice.integrable s (h.isIn (g · · |>.1))).sub (Nice.integrable ((Nice.stable_real h.stable).mul _ s) (g · · |>.1))).abs fun θ F =>
    (Nice.sum_le_finsum (CoinSiteAssignment.finite_rank s (h.isIn (g · · |>.1)) θ) (CoinSiteAssignment.finite_rank ((Nice.stable_real h.stable).mul _ s) (g · · |>.1) θ) F).trans (h.rank_act g s z θ)

end Correct
end Test
end SteinbergForms.Descent
