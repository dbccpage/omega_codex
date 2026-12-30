import Gln.GaussianModel.Varieties.Pascal.OrdinaryPrimes

noncomputable section
namespace AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField MeasureTheory Filter Topology
open GaussianFoundations.Integers (Cover Realisation placesOver)
open GaussianVarieties.Pascal Maass

section
open GaussianFoundations.Lin.Sub
variable {Ω : Lin} [Ranked Ω] {ι κ : Type} [Finite ι] [Finite κ]

private theorem rk_sup_sub_le {a A : Ω.Sub κ} (l : a ≤ A) (Z : Ω.Sub κ) : rk (A ⊔ Z) ≤ rk (a ⊔ Z) + (rk A - rk a) := by
  linarith [rk_sup_add_inf A Z, rk_sup_add_inf a Z, rk_mono (inf_le_inf_right Z l)]

private theorem rk_sup_near (f : Mat ι κ) {G T T' : Ω.Sub ι} {A B : Ω.Sub κ} {k : ℝ} (small : rk G - rk (G.map f) ≤ k) (t : T ≤ G) (t' : T' ≤ G)
    (a : T.map f ≤ A) (b : T'.map f ≤ B) (e : rk A = rk T) (e' : rk B = rk T') :
    rk (T ⊔ T') - k ≤ rk (A ⊔ B) ∧ rk (A ⊔ B) ≤ rk (T ⊔ T') + 2 * k := by
  have key {S : Ω.Sub ι} (s : S ≤ G) : rk S - k ≤ rk (S.map f) := by
    linarith [rk_exact f S, rk_exact f G, rk_mono (inf_le_inf_right (ker f) s)]
  have sup := key (sup_le t t')
  have le := rk_map_le f (T ⊔ T')
  rw [Lin.Sub.map_sup] at sup le
  refine ⟨sup.trans (rk_mono (sup_le_sup a b)), ?_⟩
  have h := rk_sup_sub_le a B
  have h' := rk_sup_sub_le b (T.map f)
  rw [sup_comm B, sup_comm (T'.map f)] at h'
  linarith [key t, key t']

omit [Ranked Ω] in
private theorem graph_inf_fst (u : Ω.Map ι κ) (X : Ω.Sub ι) : (u.graph ⊓ X.comap .fst).map .fst = X := by
  ext x
  constructor
  · rintro ⟨v, ⟨-, m⟩, rfl⟩; exact m
  · intro m
    obtain ⟨v, g, rfl⟩ : x ∈ u.graph.map .fst := by rw [Lin.Map.graph_total]; trivial
    exact ⟨v, ⟨g, m⟩, rfl⟩

omit [Ranked Ω] in
private theorem graph_inf_snd (u : Ω.Map ι κ) (X : Ω.Sub ι) : (u.graph ⊓ X.comap .fst).map .snd ≤ u.image X := by
  rintro _ ⟨v, ⟨g, m⟩, rfl⟩
  replace g := Lin.Map.mem_graph.1 g
  replace m := mem_comap.1 m
  exact Lin.Map.mem_image.2 ⟨_, m, by simpa using g⟩

omit [Ranked Ω] in
private theorem graph_snd {u : Ω.Map ι κ} (s : Function.Surjective u) : u.graph.map .snd = ⊤ := by
  refine top_unique fun y _ => ?_
  obtain ⟨x, rfl⟩ := s y
  exact mem_map.2 ⟨Sum.elim x (u x), Lin.Map.mem_graph.2 rfl, by simp⟩

private theorem rk_graph_inf_comap (u : Ω.Map ι κ) (X : Ω.Sub ι) : rk (u.graph ⊓ X.comap .fst) = rk X := by
  rw [← rk_map_fst_add, graph_inf_fst, Lin.Sub.comap_inf, Lin.Map.graph_functional, bot_inf_eq, rk_bot, add_zero]

end

variable {L : Lin} [World L]

private theorem rk_red_sub_le {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {G : L.Sub ι} (g : Bdl G) (e : rk (G.map f) = rk G) {h : ℝ} (l : ht G ≤ h)
    {U : L.Div} (p : PosDiv U) : rk (red U G) - rk ((red U G).map f) ≤ h / ddeg U := by
  have a := lenAt_liouville f U g
  have b := ht_nonneg (X := G ⊓ Lin.Sub.ker f) (by in_class)
  have c := ht_nonneg (X := G.map f) (by in_class)
  rw [rk_map_red p, Spec.rk_eq, sub_le_iff_le_add, ← add_div, le_div_iff₀ p.pos]
  rw [e] at a
  linarith

theorem abs_distAt_image_sub_le {u : L.Map Unit Unit} (b : Function.Bijective u) (g : Bdl u.graph) {h : ℝ} (l : ht u.graph ≤ h) {U : L.Div} (p : PosDiv U)
    (X Y : L.Sub Unit) : |distAt U (u.image X) (u.image Y) - distAt U X Y| ≤ 6 * h / ddeg U := by
  have t (Z : L.Sub Unit) : red U (u.graph ⊓ Z.comap .fst) ≤ red U u.graph := (red U).mono inf_le_left
  have r (Z : L.Sub Unit) : rk (red U Z) = rk (red U (u.graph ⊓ Z.comap .fst)) := by rw [Spec.rk_eq, Spec.rk_eq, rk_graph_inf_comap]
  have r' (Z : L.Sub Unit) : rk (red U (u.image Z)) = rk (red U Z) := by rw [Spec.rk_eq, Spec.rk_eq, u.rk_image_eq _ b.1]
  have m (Z : L.Sub Unit) : (red U (u.graph ⊓ Z.comap .fst)).map .fst ≤ red U Z := (Lax.map_le ..).trans ((red U).mono (graph_inf_fst u Z).le)
  have m' (Z : L.Sub Unit) : (red U (u.graph ⊓ Z.comap .fst)).map .snd ≤ red U (u.image Z) := (Lax.map_le ..).trans ((red U).mono (graph_inf_snd u Z))
  have first := rk_sup_near .fst (rk_red_sub_le .fst g (by simp) l p) (t X) (t Y) (m X) (m Y) (r X) (r Y)
  have second := rk_sup_near .snd (rk_red_sub_le .snd g (by simp [graph_snd b.2]) l p) (t X) (t Y) (m' X) (m' Y) ((r' X).trans (r X)) ((r' Y).trans (r Y))
  have d := rk_sup_eq_dist (red U X) (red U Y)
  have d' := rk_sup_eq_dist (red U (u.image X)) (red U (u.image Y))
  rw [distAt_eq p, distAt_eq p, mul_div_assoc, abs_le]
  constructor <;> linarith [first.1, first.2, second.1, second.2, r' X, r' Y]

variable {τ : Scale} {W : AllFields τ L} {p : Nat.Primes} {V : L.Div} {O : Subring Qbar}

theorem distAt_line_le (h : Part W p V O) {a} (m : a ∈ O) {θ : ℝ} (pos : 0 < θ) :
    distAt ((θ * Real.log p) • V) (line W 0 (some 0, 1 / 2)) (line W 0 (some (p.1 * a), 1 / 2)) ≤ 2 * θ := by
  have r : Raises O p 0 0 (p.1 * a) := ⟨mul_mem (natCast_mem ..) m, a, m, by simp⟩
  have := h.distAt_le (some 0) (some (p.1 * a)) (.some r) pos 0 (1 / 2)
  rwa [Real.exp_zero, mul_one, Nat.cast_zero, zero_mul, add_zero] at this

open RankTwoForms.Planes in
theorem distAt_line_unit (h : Part W p V O) {ρ} (ne : ρ ≠ 0) (m : ρ ∈ O) (m' : ρ⁻¹ ∈ O) {t : ℝ} (pos : 0 < t) (ξ : ℝ) :
    distAt (t • V) (line W ξ (some 0, 1 / 2)) (line W ξ (some ρ, 1 / 2)) = 1 := by
  have le : t • V ≤ t • W.splitting.div p := fun z => mul_le_mul_of_nonneg_left (h.le z) pos.le
  have div := h.smul pos
  have := fact_infty div.1 le
  have int x (m : x ∈ O) : Powers (W.Integral (t • V)) x := fun _ s => (h.integral (.pow x s) (.of_forall fun _ => pow_mem m _)).of_le_smul div.1 le_rfl
  have rank (c : Qbar) : rk (red (t • V) (line W ξ (some c, 1 / 2))) = 1 / 2 := by
    rw [Spec.rk_eq, line, rk_step]; norm_num [clamp]
  have kernel (c : Qbar) (m : c ∈ O) : red (t • V) (line W ξ (some c, 1 / 2)) = (((levels W).frame (Real.exp ξ)).mod (t • V)).kernel Unit 1 c (1 / 2) :=
    Frame.red_kernel _ (int _ m) (by norm_num) (by norm_num) (by simp)
  have meet : red (t • V) (line W ξ (some 0, 1 / 2)) ⊓ red (t • V) (line W ξ (some ρ, 1 / 2)) = ⊥ := by
    rw [kernel _ (zero_mem _), kernel _ m]
    refine bot_unique fun x ⟨⟨a, b⟩, _, c⟩ => ?_
    refine Acts.eq_zero_of_jets (𝒜 := ((levels W).frame (Real.exp ξ)).mod (t • V)) (s := Finset.univ) (c := fun j : Bool => cond j 0 ρ) (ε := fun _ => 1 / 2)
      ?_ (fun _ _ => by norm_num) ?_ ?_ ?_
    · rintro (_ | _) _
      exacts [int _ m, int _ (zero_mem _)]
    · rintro (_ | _) _ (_ | _) _ n
      · exact absurd rfl n
      · exact ⟨ne, int _ (by simpa using m')⟩
      · exact ⟨ne.symm, int _ (by simpa using m')⟩
      · exact absurd rfl n
    · rwa [show ∑ _j : Bool, (1 / 2 : ℝ) = 1 by norm_num]
    · rintro (_ | _) _
      exacts [Lin.Map.mem_preimage.1 c, Lin.Map.mem_preimage.1 b]
  have e := rk_inf_eq_dist (red (t • V) (line W ξ (some 0, 1 / 2))) (red (t • V) (line W ξ (some ρ, 1 / 2)))
  rw [meet, rk_bot, rank, rank] at e
  rw [distAt_eq div]; linarith

end AbelianMotives.BaseExistence₄
