import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Jets.RelationRow
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.TargetRank
import Gln.GaussianModel.AllRanks.Units.CrossRatios
import Gln.GaussianModel.AllRanks.Theta.ApproximateTheta
namespace FormsAsCovers.Blur.Thin
open Grand Grand.Base GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Curves Function

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [World L] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {κ : Type} [Fintype κ] {x : P} {ψ ψ' : κ → Profile G} {F : κ → Auto Ω} {B : κ → Ω.Sub (Unit ⊕ Unit)} {η w c s ε Λ : ℝ}

variable (v) in
theorem exists_spec (E : Divisor G P) : ∃ (K : Lin) (_ : Ranked K) (φ : PSpec v.field.toClass K), ∀ (ι : Type) [Finite ι] (A B : Ω.Sub ι),
    v.excMod E A B = E.mass * exc (φ A) (φ B) :=
  let K := Grand.Reduce.pack v
  ⟨_, inferInstance, ⟨fun A => red (K.F.world.div (K.push E)) (K.ρ.emb A), fun a => by simp [a],
    fun a b l => (red _).le_comap (K.ρ.emb.toPPoint.le_comap a b l)⟩, fun _ _ => v.excMod_eq E⟩

theorem excMod_row (E : Divisor G P) (b : ∀ j, v.field (B j)) (j) : v.excMod E (ker .fst) (row B) ≤ v.excMod E (ker .fst) (B j) := by
  obtain ⟨K, _, φ, e⟩ := exists_spec v E
  rw [e, e, φ.map_comap_fst (Class.bot _), φ.map_comap_fst (Class.bot _), φ.map_bot, φ.map_bot]
  exact mul_le_mul_of_nonneg_left ((excess_mono₃ (ker_le_entry j) (map_le_iff.2 (φ.le_comap (b j) (row_mem b) (le_row B j)))).trans (excess_map_le₃ ..)) E.mass_nonneg

theorem ht_row (b : ∀ j, v.Subbundle₃ (B j)) : v.ht (row B) ≤ ∑ j, v.ht (B j) := by
  obtain ⟨W⟩ := Theta.nonempty_bridge v.rational_base
  choose X e using fun j => W.field_iff.1 (b j).1
  obtain rfl := funext e
  have b j := W.bdl_iff.1 (b j)
  rw [show (row fun j => W.j (X j)) = W.j (row X) by simp [row]]
  simp only [W.ht_eq]
  exact (hasSize_zero.1 ((HasSize.of_height_le₂ (Class.pi _ b) (ht_pi b).le).map _)).2

section
variable (h : ∀ j, IsEquation v x (ψ' j) (ψ j) (F j) (B j) η) (d : Pairwise (Disjoint on fun j => (ψ j).about x)) (wide : 2 * ∑ j, (ψ j).mass ≤ w)

omit [Tensor Ω] [Complete Ω] [IsRich Ω] in
include wide in
theorem mass_le (j) : (ψ j).mass ≤ w := by
  linarith [Finset.single_le_sum (fun j _ => (ψ j).mass_nonneg) (Finset.mem_univ j), (ψ j).mass_nonneg]

omit [IsRich Ω] in
include h in
theorem dist_row_le : dist (row B) (row fun j => (F j).1.graph) ≤ Fintype.card κ * η :=
  (dist_row ..).trans ((Finset.sum_le_sum fun j _ => (h j).dist_le).trans (by simp))

include h d wide

theorem le_ht_row {X} (b : v.Subbundle₃ X) : ∑ j, (ψ j).mass ≤ v.ht X + w / 2 * dist X (row B) + 2 * (1 + w) * (Fintype.card κ * η) := by
  classical
  have f j := (h j).bdl.1
  have poles (s : Finset κ) : v.excMod (∑ j ∈ s, (ψ j).about x) (ker .fst) (row B) ≤ s.card * ((2 + w) * η) := by
    induction s using Finset.induction with
    | empty => simp [v.excMod_eq]
    | insert j s n ih =>
      rw [Finset.sum_insert n, v.excMod_add (Divisor.disjoint_sum_right.2 fun i m => d (ne_of_mem_of_not_mem m n).symm), Finset.card_insert_of_notMem n, Nat.cast_succ]
      have := (h j).nonneg
      linear_combination ih + (excMod_row _ f j).trans (Grand.Jets.excMod_poles (h j)) + η * mass_le wide j
  obtain ⟨K, _, φ, e⟩ := exists_spec v (∑ j, (ψ j).about x)
  have n := v.const_iff.1 (show v.const (ker .fst : Ω.Sub ((κ × Unit) ⊕ Unit)) by in_class)
  have liouville := v.le_excMod (∑ j, (ψ j).about x) n.1 b
  specialize poles .univ
  rw [e, Divisor.mass_sum] at liouville poles
  simp only [Divisor.mass_about, n.2, Finset.card_univ] at liouville poles
  have one : exc (ker .fst) (row fun j => (F j).1.graph) = 1 := by
    rw [exc, sup_comm, ← Lin.Sub.comap_map, row_graph]; simp
  have M : 0 ≤ ∑ j, (ψ j).mass := Finset.sum_nonneg fun j _ => (ψ j).mass_nonneg
  have near := dist_row_le h
  have e0 := dist_nonneg.trans near
  have key : 1 + exc (φ (ker .fst)) (φ X) ≤ exc (ker .fst) X + exc (φ (ker .fst)) (φ (row B)) + dist X (row B) + Fintype.card κ * η := by
    linarith [excess_triangle₄ (φ (ker .fst)) (φ (row B)) (φ X), φ.exc_value_le₂ (row_mem f) b.1, excess_triangle₄ (ker .fst) X (row B), dist_eq_excess_add_excess X (row B),
      excess_triangle₄ (ker .fst) (row B) (row fun j => (F j).1.graph), excess_le_dist₂ (row B) (row fun j => (F j).1.graph)]
  linarith [mul_le_mul_of_nonneg_left key M, mul_le_mul_of_nonneg_left wide (dist_nonneg (x := X) (y := row B)), mul_le_mul_of_nonneg_left wide e0, mul_nonneg M e0]

theorem exists_target_row (p : 0 < w) : ∃ Y, TargetLe v Y w ∧ (∀ S, (∀ j, On S (F j).1.graph) → On S Y) ∧
    dist Y (row fun j => (F j).1.graph) ≤ 40 * (1 + w) * (Fintype.card κ * η) / w ∧ ∀ T, Whole v w T → (∀ j, On T.sitesᶜ (F j).1.graph) →
      dist ((v.Γ T Y).map .fst) (.pi fun j => T.K ((ψ j).about x)) ≤ 40 * (1 + w) * (Fintype.card κ * η) / w := by
  have b : v.Subbundle₃ (row B) := row_mem fun j => (h j).bdl
  obtain ⟨Y, y, sites, least⟩ := Grand.Jets.exists_target b.1 p.le
  have near := dist_row_le h
  have e0 := dist_nonneg.trans near
  have we := mul_nonneg p.le e0
  have high : v.ht (row B) ≤ ∑ j, ((ψ j).mass + (1 + w) * η) := (ht_row fun j => (h j).bdl).trans (Finset.sum_le_sum fun j _ => by
    have a := (abs_le.1 (h j).ht_near).2; have := (h j).nonneg; have := (ψ j).mass_nonneg
    rw [(h j).mass_eq] at a
    linear_combination a + (ψ j).mass * (abs_le.1 (h j).rk_near).2 + η * mass_le wide j)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at high
  specialize least _ b
  rw [dist_self] at least
  have low := le_ht_row h d wide y.1
  refine ⟨Y, y, fun S o => sites S (row_mem fun j => (h j).on (o j)), (le_div_iff₀' p).2 ?_, fun T t o => (le_div_iff₀' p).2 ?_⟩
  · grw [dist_triangle _ (row B), near]; linarith
  have oB : On T.sitesᶜ (row B) := row_mem fun j => (h j).on (o j)
  have z : v.Subbundle₃ (Y ⊔ row B) := Class.sup _ y.1 b
  have rank {X : Ω.Sub ((κ × Unit) ⊕ Unit)} (a : v.dom T X) : w * rk (v.Γ T X) = v.h0 X w := by rw [v.rk_Γ t.mem a, t.unit, t.width]; field_simp
  have rY := rank ⟨y.1.1, sites _ oB⟩
  have rZ := (rank ⟨z.1, Class.sup _ (sites _ oB) oB⟩).trans (v.h0_eq_step z.1 w)
  have step := le_ht_row h d wide (v.subbundle_step z.1 w)
  have dZ : dist (Y ⊔ row B) (row B) ≤ dist Y (row B) := by simpa using dist_sup_sup Y (row B) (row B) (row B)
  have rS : rk (v.step (Y ⊔ row B) w) + dist (v.step (Y ⊔ row B) w) (row B) / 2 ≤ rk (row B) + 2 * dist Y (row B) := by
    linarith [dist_of_le (v.step_le z.1 w), dist_triangle (v.step (Y ⊔ row B) w) (Y ⊔ row B) (row B), (abs_le.1 (abs_rk_sub_le (Y ⊔ row B) (row B))).2,
      dist_nonneg (x := v.step (Y ⊔ row B) w) (y := row B)]
  have rB : rk (row B) ≤ Fintype.card κ + Fintype.card κ * η := by
    have := (abs_le.1 ((abs_rk_sub_le _ _).trans near)).2
    simpa [row_graph, add_comm] using this
  have le : (Lin.Sub.pi fun j => (v.Γ T (B j)).map .fst) ≤ (v.Γ T (Y ⊔ row B)).map .fst := by
    rw [← row_fst, row, ← v.Γ_pi t.mem fun j => ⟨(h j).bdl.1, (h j).on (o j)⟩]
    exact Lin.Sub.map_mono _ ((v.map_Γ_le ..).trans (v.Γ_mono _ le_sup_right))
  have dK : w * dist (Lin.Sub.pi fun j => (v.Γ T (B j)).map .fst) (.pi fun j => T.K ((ψ j).about x)) ≤ (3 + 2 * w) * (Fintype.card κ * η) := by
    grw [dist_pi, Finset.sum_le_sum fun j _ => ((h j).dist_Γ_le t.mem (o j) (by rw [(h j).mass_eq, t.width]; exact mass_le wide j)).1]
    simp only [t.unit, t.width, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; exact le_of_eq (by field_simp)
  have rK : w * rk (Lin.Sub.pi fun j => T.K ((ψ j).about x)) = w * Fintype.card κ - ∑ j, (ψ j).mass := by
    have r j : w * rk (T.K ((ψ j).about x)) = w - (ψ j).mass := by
      rw [T.rk_K_of_le (by simpa [t.width] using mass_le wide j), t.unit, t.width, Divisor.mass_about]; field_simp
    simp [Finset.mul_sum, r, mul_comm _ w]
  have d₁ := (dist_map_le .fst _ _).trans (dist_of_le (v.Γ_mono T (le_sup_left (a := Y) (b := row B)))).le
  have d₂ := (dist_of_le le).trans_le (sub_le_sub_right (rk_map_le ..) _)
  rw [dist_comm] at d₂
  have d₃ := (abs_le.1 (abs_rk_sub_le (Lin.Sub.pi fun j => (v.Γ T (B j)).map .fst) (.pi fun j => T.K ((ψ j).about x)))).1
  have m {a b : ℝ} (l : a ≤ b) := mul_le_mul_of_nonneg_left l p.le
  linarith [m d₁, m d₂, m d₃, m rS, m rB, v.le_ht y.1 w, m (abs_le.1 (abs_rk_sub_le Y (row B))).1,
    m (dist_triangle4 ((v.Γ T Y).map .fst) ((v.Γ T (Y ⊔ row B)).map .fst) (.pi fun j => (v.Γ T (B j)).map .fst) (.pi fun j => T.K ((ψ j).about x)))]

end

variable {H : General v L}

variable (H x ψ s) in
def HasPoles : Prop := ∃ ψ' : κ → Profile G, (∀ j, Disjoint ((ψ' j).about x) ((ψ j).about x)) ∧ ∀ ε > 0, ∃ F : κ → Auto Ω,
  (∀ j, v.field (F j).1.graph ∧ HasDiv v x (⇑(ψ' j) - ⇑(ψ j)) (F j).1.graph ε ε) ∧ H.Size (row fun j => (F j).1.graph) (s + ε) ε

theorem HasPoles.sum_le {I : Type*} {l : Filter I} {T : I → Frame Ω G P} (h : HasPoles x ψ s H) (sharp : IsSharp H c w l T) (base : IsBase H c w l T)
    (d : Pairwise (Disjoint on fun j => (ψ j).about x)) (wide : 2 * ∑ j, (ψ j).mass ≤ w) (q : 0 < Λ) (p : 0 < ε) :
    ∀ᶠ i in l, ∑ j, tiltHt Λ (H.emb ((T i).K ((ψ j).about x))) ≤ c * (s + w) + ε := by
  obtain ⟨ψ', apart, h⟩ := h
  have w0 := base.pos
  have c0 := zero_le_one.trans base.one_le
  obtain ⟨η, (η0 : 0 < η), small⟩ := (eventually_mem_nhdsWithin.and <| Grand.Jets.small (fun η =>
    (c * (Λ + w) + Λ) * (40 * (1 + w) * (Fintype.card κ * η) / w) + (c * (1 + Λ) + 1) * η) 0 p).exists
  obtain ⟨θ, θ0, lt, acc⟩ := ((eventually_le_nhds η0).and (eventually_all.2 fun j => eventually_le_nhds (Theta.accuracy_pos (ψ' j).mass_nonneg η0))).exists_gt
  obtain ⟨F, div, size⟩ := h θ θ0
  choose B b using fun j => ((div j).2.mono (acc j) (acc j)).exists_isEquation η0 (apart j) (div j).1
  obtain ⟨Y, y, sites, near, sections⟩ := exists_target_row b d wide w0
  generalize 40 * (1 + w) * (Fintype.card κ * η) / w = δ at *
  obtain ⟨S, cS, o⟩ := Site.exists_large (eventually_all.2 fun j => eventually_on (F j).1.graph)
  filter_upwards [base.frame, sharp (.shifts y.1) le_rfl q η0] with i t k
  obtain ⟨g, off⟩ := Site.exists_disjoint cS (T i).countable
  replace k := k (perm g Y) ⟨.ofLe (.refl _) rfl, g, rfl⟩ _ (On.compl (On.image (sites S o) g) off) (by simpa using y.perm g)
    ((((size.mono (add_le_add le_rfl lt) lt).move y.1.1 ((dist_comm ..).trans_le near)).perm g).le Λ q.le)
  have dist := sections ((T i).move g⁻¹) (Whole.move ⟨t.1, t.2.1, t.2.2⟩ _) fun j => On.compl (o j) <|
    Set.disjoint_left.2 fun a ⟨b, m, e⟩ s => Set.disjoint_left.1 off m ⟨a, s, by simp [← e]⟩
  rw [← perm_inv_perm g Y, v.Γ_move, ← (perm g).dist_eq] at dist
  simp only [Frame.move_K, Hom.map_map, Lax.map_pi, perm_perm_inv] at dist
  have cK j := v.const_K t.1 ((b j).rational.div (ψ j))
  rw [← H.emb.dist_eq (v.const.map (v.const_Γ ..)) (v.const.pi cK), H.emb.map_map _ (v.const_Γ ..), H.emb.map_pi cK, dist_comm] at dist
  have rank : Nat.card ((κ × Unit) ⊕ Unit) - rk (perm g Y) ≤ 1 + δ := by
    have := (abs_le.1 ((abs_rk_sub_le _ _).trans near)).1
    simp [row_graph] at this ⊢; linarith
  grw [sum_tiltHt_le q.le, tiltHt_le_add q.le _ ((H.emb (v.Γ (T i) (perm g Y))).map .fst), dist, Theta.tiltHt_le_of_size q.le (·.map .fst), k, rank]
  linarith

theorem size_row {σ : κ → G → ℝ} {ρ : κ → P → InvertibleMatrixClass L} {f : P → ℝ} (h : ∀ j, H.NearTheta (σ j) (ρ j) ∅ ε (F j)) (mean : H.Le f s)
    (size : ∀ᶠ y in H.filter, ∃ a : κ → Auto L, (∀ j, On ∅ (a j).1.graph ∧ ρ j y = matrixClass (a j)) ∧ HasSize (row fun j => (a j).1.graph) (f y) 0) :
    H.Size (row fun j => (F j).1.graph) (s + 2 * Fintype.card κ * ε) (2 * Fintype.card κ * ε) := by
  refine ⟨row_mem fun j => (h j).field, fun Λ (p : 0 ≤ Λ) => ((mean.add (Mean.Le.sum (A := .univ) fun j _ => (h j).mean.mul (c := 2 * (1 + Λ)) (by positivity))).trans
    (le_of_eq (by simp; ring))).mono ?_⟩
  filter_upwards [size, H.rational] with y ⟨a, e, size⟩ r
  refine le_of_forall_pos_le_add fun θ q => ?_
  obtain ⟨θ, q, lt⟩ := exists_pos_mul_lt q (Fintype.card κ * (2 * (1 + Λ)))
  choose b gap using fun j => exists_relDisc_lt (lt_add_of_pos_right (H.gap (F j) (ρ j) y) q)
  have k j : HasSize ((a j)⁻¹ * b j).1.graph (disc (matrixClass (b j)) (ρ j y)) (disc (matrixClass (b j)) (ρ j y)) := by
    have := (size_of_disc (disc_comm (ρ j y) (matrixClass (b j))).le).inv
    rwa [(e j).2, div_eq_mul_inv, ← matrixClass_inv, ← matrixClass_mul_of_scalar (e j).1, ← matrixClass_inv, (Auto.commute_of_scalar (e j).1 _).eq, mul_inv_rev, inv_inv, InvertibleMatrixClass.size_matrixClass, ← (e j).2] at this
  have z := (hasSize_row_comp size k).tiltHt_le p
  have eq j : Lin.Map.comp (a j).1 ((a j)⁻¹ * b j).1 = (b j).1 := congrArg Units.val (mul_inv_cancel_left (a j) (b j))
  simp only [eq] at z
  have near := dist_spec_row (H.point r).toPSpec (fun j => (h j).field) fun j => (b j).1
  have total := Finset.sum_le_sum (s := .univ) fun j _ => (gap j).le
  rw [dist_comm] at near
  refine (tiltHt_le_add p _ _).trans ((add_le_add z (mul_le_mul_of_nonneg_left near p)).trans ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Finset.mul_sum, ← H.point_apply r] at total ⊢
  have d₁ : 0 ≤ ∑ j, disc (matrixClass (b j)) (ρ j y) := Finset.sum_nonneg fun _ _ => disc_nonneg ..
  have d₂ : 0 ≤ ∑ j, dist (b j).1.graph (H.point r (F j).1.graph) := by positivity
  linear_combination 2 * (1 + Λ) * total + lt.le + (1 + Λ) * d₁ + 2 * d₂

end FormsAsCovers.Blur.Thin
