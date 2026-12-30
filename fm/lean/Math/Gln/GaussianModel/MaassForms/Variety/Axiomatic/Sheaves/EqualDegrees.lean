import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Sheaves.ClassRelations
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Sheaves.Slopes

namespace Maass.Varieties.Printed.Sheaves
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Counting
noncomputable section
set_option linter.unusedSectionVars false

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {W W' Y Y' Z Z' : ∀ n, (Ω n).Sub Unit} {u u' : I → ℝ} {y z s s' : ℝ} {ξ ξ' η η' α β γ δ : 𝓕.Cl} {S : I → Set Site} {i : ι}
  {B : ℝ → ∀ n, ((𝓕.term n).height i).L.Sub Unit}

variable (𝓕) in
def steep : Filter (ℝ × I) := atTop.curry 𝓕.𝒰

instance : (steep 𝓕).NeBot := frequently_true_iff_neBot _ |>.1 <| (frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial)

theorem steep_of_pos {p : ℝ × I → Prop} (h : ∀ t n, 0 < t → 0 < 𝓕.unit n → p (t, n)) : ∀ᶠ x in steep 𝓕, p x :=
  eventually_curry_iff.2 <| (eventually_gt_atTop 0).mono fun t p => .of_forall fun n => h t n p (𝓕.unit_pos n)

variable (𝓕 i) in
abbrev moves (Y : ∀ n, (Ω n).Sub Unit) (t : ℝ) (n : I) := move (t * 𝓕.unit n) (((𝓕.term n).height i).emb (Y n))

structure Approx (u : I → ℝ) (Y : ∀ n, (Ω n).Sub Unit) (B : ℝ → ∀ n, ((𝓕.term n).height i).L.Sub Unit) (s : ℝ) : Prop where
  pos (n) : 0 < u n
  short : Tendsto (fun p => p.1 * (dist (B p.1 p.2) (((𝓕.term p.2).height i).emb (Y p.2)) / u p.2)) (steep 𝓕) (𝓝 0)
  height : Tendsto (fun p => ht (B p.1 p.2) / 𝓕.unit p.2 / u p.2) (steep 𝓕) (𝓝 s)

theorem Approx.rank (h : Approx u Y B s) (f : ∀ n, 𝓕.field n (Y n)) (r : Tendsto (fun n => rk (Y n) / u n) 𝓕.𝒰 (𝓝 y)) :
    Tendsto (fun p => rk (B p.1 p.2) / u p.2) (steep 𝓕) (𝓝 y) := by
  refine (r.comp fun _ h => eventually_curry_iff.2 (.of_forall fun _ => h) : Tendsto (_ ∘ Prod.snd) (steep 𝓕) _).congr_dist <|
    squeeze_zero' (.of_forall fun _ => dist_nonneg) (eventually_curry_iff.2 <| (eventually_ge_atTop 1).mono fun t l => .of_forall fun n => ?_) h.short
  have := h.pos n
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) l)
  rw [dist_comm, Real.dist_eq, Function.comp, ← sub_div, abs_div, abs_of_pos this, ← ((𝓕.term n).height i).emb.rk_eq (f n)]
  gcongr; exact abs_rk_sub_le ..

variable [Nonempty ι]

theorem HasClass.approx (h : HasClass 𝓕 u W Y ξ) (l : Y ≤ W) (i) : Approx u Y (moves 𝓕 i Y) (𝓕.degree i ξ) := by
  have e (t t' : ℝ) (n) : ht (moves 𝓕 i Y t n) / 𝓕.unit n / u n + t' * (dist (moves 𝓕 i Y t n) (((𝓕.term n).height i).emb (Y n)) / u n) =
      (ht (moves 𝓕 i Y t n) + t' * 𝓕.unit n * dist (moves 𝓕 i Y t n) (((𝓕.term n).height i).emb (Y n))) / 𝓕.unit n / u n := by
    have := 𝓕.unit_pos n; field_simp
  have key (ε : ℝ) := eventually_short (l := (𝓕.𝒰 : Filter I)) (ε := ε) (s := 𝓕.degree i ξ) (h := fun t n => ht (moves 𝓕 i Y t n) / 𝓕.unit n / u n)
    (d := fun t n => dist (moves 𝓕 i Y t n) (((𝓕.term n).height i).emb (Y n)) / u n) (f := fun t => corank 𝓕 u W Y * 𝓕.tilt (system W Y) i t)
    (.of_forall fun n t => ⟨div_nonneg (div_nonneg (ht_nonneg (bdl_move_slope ..)) (𝓕.unit_pos n).le) (h.pos n).le, div_nonneg dist_nonneg (h.pos n).le⟩)
    (.of_forall fun n t t' p => by
      have := h.pos n; have := 𝓕.unit_pos n
      rw [e, e, move_eq (by positivity)]
      gcongr; exact tiltHt_le (by positivity) (bdl_move_slope ..) _)
    (fun t p => (h.tendsto_tiltHt i p).congr fun n => by rw [e, move_eq (mul_unit_nonneg_for_price 𝓕 p n), inf_of_le_right (l n)]) (by
      rw [← h.eq, map_smul]
      obtain z | p := h.nonneg.eq_or_lt'
      exacts [by simp [z], degree_cls (h.rational p) i ▸ ((h.rational p).tendsto_deg i).const_mul _])
  refine ⟨h.pos, Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_, Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p =>
    eventually_curry_iff.2 ((key ε p).mono fun _ h => h.mono fun _ h => h.2)⟩
  refine eventually_curry_iff.2 (((key ε p).and (eventually_ge_atTop 0)).mono fun t ⟨a, _⟩ => a.mono fun n a => ?_)
  have := h.pos n
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (by positivity)]; exact a.1

theorem Approx.degree_eq (a : Approx u Y B s) (h : HasClass 𝓕 u W Y ξ) (l : Y ≤ W) (g : ∀ t n, 0 ≤ t * 𝓕.unit n → Gentle (2 * (t * 𝓕.unit n)) (B t n)) :
    𝓕.degree i ξ = s := by
  have b := h.approx l i
  refine tendsto_nhds_unique b.height <| a.height.congr_dist <| squeeze_zero' (.of_forall fun _ => dist_nonneg) (steep_of_pos fun t n p q => ?_)
    (by simpa only [add_zero, mul_zero] using (a.short.add b.short).const_mul 2)
  have := h.pos n
  have z := (mul_pos p q).le
  rw [Real.dist_eq, ← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos this, abs_of_pos q]
  grw [(g t n z).abs_ht_sub ((gentle_move z _).double z), dist_triangle_right (B t n) (move _ _) (((𝓕.term n).height i).emb (Y n))]
  exact le_of_eq (by simp only [moves]; field_simp)

namespace HasClass
variable (h : HasClass 𝓕 u W Y ξ) (h' : HasClass 𝓕 u' W' Z η) (l : Y ≤ W) (l' : Z ≤ W') (o : Lies S W Y) (o' : Lies Sᶜ W' Z)
  (r : Tendsto (fun n => rk (Y n) / u n) 𝓕.𝒰 (𝓝 y)) (r' : Tendsto (fun n => rk (Z n) / u' n) 𝓕.𝒰 (𝓝 z))

include h o in
theorem on_moves (i t n) : On (S n) (moves 𝓕 i Y t n) := on_move (Height.on _ (h.field n) (o n).2) _

include h h' l l' o o' r r'

theorem approx_tensor (i) : Approx (u * u') (Y ⊓ Z) (fun t n => moves 𝓕 i Y t n ⊓ moves 𝓕 i Z t n) (𝓕.degree i (y • η + z • ξ)) := by
  have a := h.approx l i
  have b := h'.approx l' i
  have last : Tendsto Prod.snd (steep 𝓕) 𝓕.𝒰 := fun _ h => eventually_curry_iff.2 (.of_forall fun _ => h)
  have pos (n) : 0 < (u * u') n := mul_pos (h.pos n) (h'.pos n)
  refine ⟨pos, squeeze_zero' (steep_of_pos fun t n _ _ => by have := pos n; positivity) (steep_of_pos fun t n _ _ => ?_)
    (by simpa only [zero_mul, add_zero] using (a.short.mul (b.rank h'.field r')).add (b.short.mul (r.comp last))), ?_⟩
  · have := pos n
    dsimp only [Pi.inf_apply]
    rw [((𝓕.term n).height i).emb.map_inf (h.field n) (h'.field n)]
    grw [dist_tensor (h.on_moves o i t n) (Height.on _ (h.field n) (o n).2) (h'.on_moves o' i t n) (Height.on _ (h'.field n) (o' n).2)]
    exact le_of_eq (by simp only [Function.comp, Pi.mul_apply, ((𝓕.term n).height i).emb.rk_eq (h.field n)]; ring)
  rw [map_add, map_smul, map_smul]
  refine (((a.rank h.field r).mul b.height).add ((b.rank h'.field r').mul a.height)).congr fun ⟨t, n⟩ => ?_
  rw [(On.indep_compl (h.on_moves o i t n) (h'.on_moves o' i t n)).ht_inf (bdl_move_slope ..) (bdl_move_slope ..), Pi.mul_apply]; ring

theorem tensor_degree : ∃ α, HasClass 𝓕 (u * u') (W ⊓ W') (Y ⊓ Z) α ∧ α ≤ y • η + z • ξ ∧ ∀ i, 𝓕.degree i α = 𝓕.degree i (y • η + z • ξ) := by
  obtain ⟨α, a, le⟩ := h.tensor h' l l' o o' r r'
  exact ⟨α, a, le, fun i => (h.approx_tensor h' l l' o o' r r' i).degree_eq a (inf_le_inf l l') fun t n p =>
    (gentle_move p _).tensor (gentle_move p _) p (On.indep_compl (h.on_moves o i t n) (h'.on_moves o' i t n))⟩

theorem sum_degree (g : HasClass 𝓕 u W Y' ξ') (g' : HasClass 𝓕 u' W' Z' η') (m : Y' ≤ Y) (m' : Z' ≤ Z) (p : Lies S W Y') (p' : Lies Sᶜ W' Z') :
    letI P := HasClass 𝓕 (u * u') (W ⊓ W')
    ∃ α β γ δ, P (Y' ⊓ Z') α ∧ P (Y' ⊓ Z ⊔ Y ⊓ Z') β ∧ P (Y' ⊓ Z) γ ∧ P (Y ⊓ Z') δ ∧ α + β ≤ γ + δ ∧ ∀ i, 𝓕.degree i (α + β) = 𝓕.degree i (γ + δ) := by
  have k := m.trans l
  have k' := m'.trans l'
  have q : Tendsto (fun n => rk (Y' n) / u n) _ _ := ((r.add h.tendsto).sub g.tendsto).congr fun n => by rw [excess_of_ge₂ (l n), excess_of_ge₂ (k n)]; ring
  have q' : Tendsto (fun n => rk (Z' n) / u' n) _ _ := ((r'.add h'.tendsto).sub g'.tendsto).congr fun n => by rw [excess_of_ge₂ (l' n), excess_of_ge₂ (k' n)]; ring
  obtain ⟨_, e, -, e₀⟩ := g.tensor_degree g' k k' p p' q q'
  obtain ⟨γ, c, -, e₁⟩ := g.tensor_degree h' k l' p o' q r'
  obtain ⟨δ, d, -, e₂⟩ := h.tensor_degree g' l k' o p' r q'
  obtain ⟨α, β, a, b, le⟩ := c.submodular d (inf_le_inf k l') (inf_le_inf l k')
  rw [show Y' ⊓ Z ⊓ (Y ⊓ Z') = Y' ⊓ Z' by order] at a
  refine ⟨α, β, γ, δ, a, b, c, d, le, fun i => ?_⟩
  have x := e₁ i ▸ g.approx_tensor h' k l' p o' q r' i
  have y := e₂ i ▸ h.approx_tensor g' l k' o p' r q' i
  have z := e.unique a ▸ e₀ i ▸ g.approx_tensor g' k k' p p' q q' i
  have key (t n) (z : 0 ≤ t * 𝓕.unit n) := (gentle_move z _).sum (gentle_move z _) (gentle_move z _) (gentle_move z _) z
    (move_mono z (((𝓕.term n).height i).emb.mono (g.field n) (h.field n) (m n))) (move_mono z (((𝓕.term n).height i).emb.mono (g'.field n) (h'.field n) (m' n)))
    (h.on_moves o i t n) (g.on_moves p i t n) (h'.on_moves o' i t n) (g'.on_moves p' i t n)
  rw [map_add, map_add, ← eq_sub_iff_add_eq']
  refine Approx.degree_eq ⟨b.pos, ?_, ((x.height.add y.height).sub z.height).congr' (steep_of_pos fun t n _ _ => ?_)⟩ b (by order) fun t n z => (key t n z).1
  · refine squeeze_zero' (steep_of_pos fun t n _ _ => by have := b.pos n; positivity) (steep_of_pos fun t n _ _ => ?_)
      (by simpa only [add_zero] using x.short.add y.short)
    have := b.pos n
    dsimp only [Pi.sup_apply]
    rw [((𝓕.term n).height i).emb.map_sup (c.field n) (d.field n), ← mul_add, ← add_div]
    gcongr; exact dist_sup_sup ..
  · dsimp only
    rw [(key t n (by positivity)).2]; ring

end HasClass
end
end Maass.Varieties.Printed.Sheaves
