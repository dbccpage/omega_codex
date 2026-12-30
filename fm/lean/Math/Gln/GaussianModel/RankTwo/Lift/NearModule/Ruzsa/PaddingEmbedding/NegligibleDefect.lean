import Gln.GaussianModel.RankTwo.Heights.Defs
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

noncomputable section
namespace RankTwoForms.Lift.Near.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Heights ValuedField Lin.Sub

variable {ι κ : Type} [Finite ι] [Finite κ] {θ η : ℝ}

section
variable {K : Lin} [Tensor K] [ValuedField K] (p : 0 < θ)
include p

theorem excMod_spectator {X J P : K.Sub Unit} (x : Indep X P) (i : Indep J P) : excMod θ (X ⊓ P) J = rk P * excMod θ X J := by
  have h := len_mul_left (lat X) (sub J ⊔ ball θ) (lat P)
  rw [lat_mul_lat .., mul_lat, len_inf_of_le (inf_le_left.trans (by simp)), fibreRank_lat, ← mul_excMod .., ← mul_excMod ..] at h
  exact mul_left_cancel₀ p.ne' (by linarith)

theorem excMod_relPreimage (G : K.Sub (ι ⊕ κ)) (X J : K.Sub κ) : excMod θ (G.relPreimage X) (G.relPreimage J) ≤
    excMod θ X J + (exc G (J.comap .snd) - excMod θ G (J.comap .snd)) + (rk G - test θ .fst G) := by
  set H := G ⊓ X.comap .snd
  have a := excMod_map_le (θ := θ) .fst H (G ⊓ J.comap .snd)
  have b := excMod_inf_le (θ := θ) H G (J.comap .snd)
  have c : excMod θ H (J.comap .snd) ≤ excMod θ X J := (excMod_le_excMod p le_rfl inf_le_right le_rfl).trans <| by
    have e (X : K.Sub κ) : X.comap .snd = (⊤ : K.Sub ι).prod X := by ext; simp
    simp [e, excMod_eq_excess _ _ p, excess_prod₂]
  have k (X : K.Sub (ι ⊕ κ)) : rk X - test θ .fst X = rk (redMod θ X ⊓ ker .fst) := by
    rw [test_eq_rk .., ← (redMod θ).rk_eq X]; linarith [rk_exact .fst (redMod θ X)]
  have l := rk_mono (inf_le_inf_right (ker .fst) ((redMod θ).mono (inf_le_left : H ≤ G)))
  rw [excMod_of_le (inf_le_left : H ≤ G)] at b
  simp only [relPreimage, inf_comm _ G]
  linarith [k H, k G, rk_map_le .fst H]

end

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)

abbrev deep : Filter (ℝ × MainLog) := atTop ×ˢ 𝓝ˢ (legBox 0 1)

theorem deep_pos : ∀ᶠ x in deep, 0 < x.1 := (eventually_gt_atTop 0).prod_inl _

def excessAt (x : ℝ × MainLog) (X J : E.Sub ι) : ℝ := excMod x.1 (𝓛.emb x.2 X) (𝓛.emb x.2 J)

theorem excessAt_spectator {x} {X J P : E.Sub Unit} (p : 0 < x.1) (a : Indep X P) (b : Indep J P) : excessAt 𝓛 x (X ⊓ P) J = rk P * excessAt 𝓛 x X J := by
  have i {X : E.Sub Unit} (h : Indep X P) : Indep (𝓛.emb x.2 X) (𝓛.emb x.2 P) := h.imp fun _ h => ⟨SitedFieldEmbedding.on _ h.1, SitedFieldEmbedding.on _ h.2⟩
  simpa [excessAt] using excMod_spectator p (i a) (i b)

variable (e : 0 < η)
include e

theorem deep_test (f : Mat ι κ) (X : E.Sub ι) : ∀ᶠ x in deep, rk (X.map f) - η ≤ test x.1 f (𝓛.emb x.2 X) :=
  (isCompact_legBox 0 1).mem_prod_nhdsSet_of_forall fun u _ => by
    obtain ⟨θ, p, h⟩ := ((eventually_gt_atTop 0).and ((tendsto_test_atTop f (𝓛.emb u X)).eventually_const_lt (u := rk (X.map f) - η)
      (by rw [← Hom.map_map, Emb.rk_eq]; linarith))).exists
    exact ((eventually_ge_atTop θ).prod_mk (((continuous_test f p (𝓛.continuous_emb X)).tendsto u).eventually_const_le h)).mono
      fun _ h => h.2.trans (test_mono _ _ h.1)

theorem deep_relPreimage {G : E.Sub (ι ⊕ κ)} (g : ∀ y, G.Rel 0 y → y = 0) (J) :
    ∀ᶠ x in deep, ∀ {X X' J'}, X' ≤ G.relPreimage X → G.relPreimage J ≤ J' → excessAt 𝓛 x X' J' ≤ excessAt 𝓛 x X J + η := by
  filter_upwards [deep_pos, deep_test 𝓛 (half_pos e) .fst G, deep_test 𝓛 (half_pos e) (.fst + .snd) (G.prod (J.comap .snd))] with x p a b X X' J' l m
  have h := excMod_relPreimage p (𝓛.emb x.2 G) (𝓛.emb x.2 X) (𝓛.emb x.2 J)
  have k := excMod_le_excMod p le_rfl ((𝓛.emb x.2).mono l) ((𝓛.emb x.2).mono m)
  have r : rk (G.map .fst) = rk G := rk_map_eq fun v m z =>
    have z : (fun i => v (.inl i)) = 0 := by simpa using z
    funext (Sum.rec (congrFun z) (congrFun (g _ (z ▸ mem_iff_rel.1 m))))
  simp only [Hom.map_relPreimage] at k
  rw [← Hom.map_comap, Emb.excess_hom_eq, excMod_eq_test (𝓛.emb x.2 G) _, Emb.rk_eq, Emb.rk_eq, ← Lax.map_prod] at h
  rw [← Lin.Sub.sup_eq_map] at b
  unfold excessAt
  linarith [show exc G (J.comap .snd) = rk (G ⊔ J.comap .snd) - rk (J.comap (.snd : Mat (ι ⊕ κ) κ)) from rfl]

theorem deep_turn {Θ : E.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) (D J : E.Sub Unit) :
    ∀ᶠ x in deep, ∀ {X X'}, X' ≤ D ⊓ turn Θ X → excessAt 𝓛 x X' (D ⊓ turn Θ J) ≤ excessAt 𝓛 x X J + η := by
  let G : E.Sub (Unit ⊕ Unit) := D.comap .fst ⊓ Θ.relSymm
  have r (v y) : G.Rel v y ↔ v ∈ D ∧ Θ.Rel y v := by simp [G, Lin.Sub.Rel, relSymm]
  have h (X) : G.relPreimage X = D ⊓ turn Θ X := by
    ext v
    have t : v ∈ turn Θ X ↔ ∃ y ∈ X, Θ.Rel y v := mem_turn.trans (exists_congr fun _ => and_congr_right' Unique.forall_iff)
    simp [t, r]; tauto
  refine (deep_relPreimage 𝓛 e (G := G) (fun y m => ?_) J).mono fun x k X X' l => k (h X ▸ l) (h J).le
  simpa [funext_iff] using p.injective.le (show Sum.elim y 0 ∈ Θ ⊓ ker .snd from ⟨((r _ _).1 m).2, by simp [funext_iff]⟩)

theorem deep_down {V Q} (c : Cancel V (⊥ : E.Sub Unit) Q) {J : E.Sub Unit} (o : On c.newᶜ J) :
    ∀ᶠ x in deep, ∀ {X}, On (V ∪ c.new)ᶜ X → excessAt 𝓛 x X (c.down J) ≤ excessAt 𝓛 x (X ⊓ Q) J / rk Q + η := by
  filter_upwards [deep_pos, deep_relPreimage 𝓛 e (G := c.ψ.graph) (by simp) (J.pow _)] with x p h X y
  refine (h (X := (X ⊓ Q ⊓ c.Q).pow _) (fun v m => ?_) fun v m => ?_).trans_eq (congrArg (· + η) ?_)
  · have a := c.mem_down.1 ((c.down_off y).ge m)
    have b := (le_sup_left.trans c.range.le) (show c.ψ v ∈ c.ψ.range by simp)
    simp at a b ⊢
    exact fun i => ⟨⟨a i, (b i).1⟩, (b i).2⟩
  · simpa [c.mem_down] using m
  have s := c.scale
  have q := c.pos
  rw [rk_bot, sub_zero] at s q
  have k := excessAt_spectator 𝓛 (X := X ⊓ Q) (J := J) (P := c.Q) p (by sites [c.on_Q]) (by sites [c.on_Q])
  simp only [excessAt, excMod_eq_excess _ _ p, Lax.map_pow, excess_pow, Nat.card_fin] at k ⊢
  rw [k, eq_div_iff q.ne']
  linear_combination exc (redMod x.1 (𝓛.emb x.2 (X ⊓ Q))) (redMod x.1 (𝓛.emb x.2 J)) * s

end RankTwoForms.Lift.Near.Pads
