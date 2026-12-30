import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.ToricCube
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Product

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
open Grand.Toric (points seg)
variable {K F₁ F E : Type} [OpField K] [OpField F₁] [OpField F] [Consts K F₁] [Consts K F] [Consts F₁ F] [Serves K F₁] [Serves K F] [AddCommGroup E] [Module ℚ E] {d : ℕ} [NeZero d]
  {y : F₁ →ₒ F} {X : Tower K F₁ late Unit d} {u : AddChar E F₁}

set_option maxHeartbeats 600000 in
theorem IsSquare.exists_cube (h : IsSquare K y) {ψ v} (k : Long.HasCube X u ψ v) : ∃ (w : AddChar (E × E) F) (χ : _), Long.HasCube (h.prod X tendsto_id tendsto_id) w χ (v * v) := by
  have mul {c' : F₁} (b : IsScalar c') (c s s') : y c * emb F₁ F c' * (y s * emb F₁ F s') = y (c * s) * emb F₁ F (c' * s') := by
    simp only [map_mul]; exact ((b.map (emb F₁ F)).commute _).mul_mul_mul_comm ..
  let w : AddChar (E × E) F := ⟨fun p => y (u p.1) * emb F₁ F (u p.2), by simp, fun p q => by rw [mul (k.scalar _)]; simp only [Prod.fst_add, Prod.snd_add, u.map_add_eq_mul]⟩
  obtain ⟨e⟩ : Nonempty (Fin (d * Fintype.card (Fin 2)) ≃ Fin (d * Fintype.card Unit) ⊕ Fin (d * Fintype.card Unit)) := Fintype.card_eq.1 (by simp [mul_two])
  let χ : _ ⊕ _ → E × E := Sum.elim (fun i => (ψ i, 0)) fun i => (0, ψ i)
  have pts (j : ℕ) : points (j • ∑ i, seg (χ (e i))) = points (j • ∑ i, seg (ψ i)) ×ˢ points (j • ∑ i, seg (ψ i)) := by
    have val (G : Val (E × E)) : (j • ∑ i, seg (χ (e i))) G = (j • ∑ i, seg (ψ i)) (G.comp (.inl E E)) + (j • ∑ i, seg (ψ i)) (G.comp (.inr E E)) := by
      rw [e.sum_comp fun i => seg (χ i), Fintype.sum_sum_type]; simp [χ, seg, mul_add]
    have zero : (j • ∑ i, seg (ψ i)) 0 = 0 := by simp [seg]
    refine ext fun p => ⟨fun m => ⟨fun G => (m (G.comp (.fst E E))).trans_eq ?_, fun G => (m (G.comp (.snd E E))).trans_eq ?_⟩, fun m G =>
      le_of_eq_of_le ((congrArg G p.fst_add_snd.symm).trans (map_add ..)) ((add_le_add (m.1 (G.comp (.inl E E))) (m.2 (G.comp (.inr E E)))).trans (val G).ge)⟩
    all_goals simp only [val, AddMonoidHom.comp_assoc, AddMonoidHom.fst_comp_inl, AddMonoidHom.fst_comp_inr, AddMonoidHom.snd_comp_inl, AddMonoidHom.snd_comp_inr, AddMonoidHom.comp_zero,
      AddMonoidHom.comp_id, zero, zero_add, add_zero]
  have pads (S T : Set E) (a : ℚ) (i) : w '' S ×ˢ T * (h.prod X tendsto_id tendsto_id).pad (fun _ => a) i =
      tens (y '' (u '' S * X.pad (fun _ => a) i)) (emb F₁ F '' (u '' T * X.pad (fun _ => a) i)) := by
    have eq (p : E × E) (s s') : w p * (ev (y s) * od (emb F₁ F s')) = ev (y (u p.1 * s)) * od (emb F₁ F (u p.2 * s')) := by
      simp only [map_mul, ((k.scalar _).map y).ev_eq, ((k.scalar _).map (emb F₁ F)).odd_eq_self]; exact (((k.scalar _).map (emb F₁ F)).commute _).mul_mul_mul_comm ..
    refine subset_antisymm ?_ (tens_subset.2 ?_)
    · rintro _ ⟨_, ⟨p, m, rfl⟩, _, j, rfl⟩
      obtain ⟨_, ⟨s, a, rfl⟩, _, ⟨s', b, rfl⟩, rfl⟩ := mem_tens.1 j
      exact mem_of_eq_of_mem (eq ..) (mul_mem_tens ⟨_, ⟨_, ⟨_, m.1, rfl⟩, s, a, rfl⟩, rfl⟩ ⟨_, ⟨_, ⟨_, m.2, rfl⟩, s', b, rfl⟩, rfl⟩)
    · rintro _ ⟨_, ⟨_, ⟨p, m, rfl⟩, s, a, rfl⟩, rfl⟩ _ ⟨_, ⟨_, ⟨q, n, rfl⟩, s', b, rfl⟩, rfl⟩
      exact ⟨_, ⟨(p, q), ⟨m, n⟩, rfl⟩, _, mul_mem_tens ⟨s, a, rfl⟩ ⟨s', b, rfl⟩, eq ..⟩
  have pow (j : ℕ) : (j : ℝ) ^ (d * Fintype.card (Fin 2)) = j ^ (d * Fintype.card Unit) * j ^ (d * Fintype.card Unit) := by simp [mul_two, pow_add]
  have v0 := k.pos
  refine ⟨w, (χ <| e ·), fun p => ((k.scalar _).map y).mul ((k.scalar _).map _), by positivity, fun p => ?_, fun {ε} p => ?_, fun {j a b} p q l => ?_⟩
  · obtain ⟨δ, z, c, m⟩ := k.narrow p
    refine ⟨δ, z, y c * emb F₁ F c, fun i q l => ?_⟩
    obtain i | i := e i
    all_goals
      have o := m i 0 ⟨le_rfl, z.le⟩
      rw [zero_smul] at o
      refine mem_of_eq_of_mem (mul (X.scalar (by simpa using o)) ..) (mem_image2_of_mem (f := fun c c' => y c * emb F₁ F c') ?_ ?_) <;>
        first | exact m i q l | simpa only [χ, Sum.elim_inl, Sum.elim_inr, Prod.smul_mk, smul_zero] using o
  · obtain ⟨η, z, l⟩ : ∃ η > 0, (v + η) * (v + η) < v * v + ε := ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa)).exists_gt
    refine (k.upper z).imp fun δ => .imp_right fun up j j0 S sub f => .of_near (by positivity) fun θ q => ?_
    rw [pts] at sub
    obtain ⟨r, r0, half, small⟩ : ∃ r > 0, r < θ / 2 ∧ ((v + η) * j ^ (d * Fintype.card Unit) + r) ^ 2 < (v * v + ε) * j ^ (d * Fintype.card (Fin 2)) + θ :=
      ((eventually_lt_nhds (half_pos q)).and ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by grw [← l.le, pow]; linarith))).exists_gt
    filter_upwards [(up j j0 (Prod.fst '' S) (image_subset_iff.2 fun _ m => (sub m).1) (f.image _)).near r0,
      (up j j0 (Prod.snd '' S) (image_subset_iff.2 fun _ m => (sub m).2) (f.image _)).near r0] with i a b
    have z : 0 ≤ X.κ i * ((v + η) * j ^ (d * Fintype.card Unit) + r) := by positivity
    replace b := Close.hom ⟨z, b⟩ _ h.x_emb
    rw [image_empty] at b
    have := ((Close.hom ⟨z, a⟩ y h.y_emb).tens b).subset
      ((mul_subset_mul_right (image_mono subset_prod)).trans (pads (Prod.fst '' S) (Prod.snd '' S) (j * δ) i).le) (B' := ∅) (by simp)
    exact (this.weaken (δ' := θ) (r' := (X.κ i * X.κ i : ℕ) * ((v * v + ε) * j ^ (d * Fintype.card (Fin 2)) + θ)) (by linarith) (by grw [← small]; push_cast; linarith)).2
  obtain ⟨S, sub, f, low⟩ := k.lower (j := j) (u := √((b + v * v * j ^ (d * Fintype.card (Fin 2))) / 2)) p (by positivity)
    ((Real.sqrt_lt (by positivity) (by positivity)).2 (by rw [pow] at l ⊢; linarith))
  refine ⟨S ×ˢ S, (prod_mono sub sub).trans (pts j).ge, f.prod f, ?_⟩
  simp only [pads]
  exact h.lower (fun _ => (f.image _).mul (X.finite ..)) (fun _ => (f.image _).mul (X.finite ..)) X.κ_pos X.κ_pos (by positivity) (by positivity)
    ⟨q, by rw [Real.mul_self_sqrt (by positivity)]; linarith⟩ low low

end FormsAsCovers.Blur.True
