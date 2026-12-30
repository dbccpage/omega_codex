import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.NarrowDenominator
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.NullSequences
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.AmbientModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.LimitRing

noncomputable section
namespace FormsAsCovers.Summit.Free
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over
open Submodule (span)
local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {r : ℝ} {pos : 0 < r} {D U V : P → ℝ} {Q R : ∀ n, Val (X.E n) → ℝ}

theorem exists_cleared_seq {ℓ : Filter Y.Fn} [ℓ.IsCountablyGenerated] {N : I → Set Y.Fn}
    (h : ∀ W ∈ ℓ, ∀ ε > 0, ∀ᶠ q in tripleUltrafilter, ∃ σ ∈ W, ∃ y : Y.Fn, 1 - ε ≤ ‖σ‖ ∧ ‖y‖ ≤ ε ∧ ∀ a ∈ N q, σ * a ∈ Y.secs V ⊔ ideal Y.C y) :
    ∃ σ y : I → Y.Fn, Tendsto σ tripleUltrafilter ℓ ∧ IsUnit (mk₃ σ) ∧ Tendsto (‖y ·‖) tripleUltrafilter (𝓝 0) ∧ ∀ q, ∀ a ∈ N q, ∃ β ∈ Y.all.sec V, y q ∣ σ q * a - Y.fn β := by
  let S (q) := {x : Y.Fn × Y.Fn // ∀ a ∈ N q, x.1 * a ∈ Y.secs V ⊔ ideal Y.C x.2}
  have _ (q) : Nonempty (S q) := ⟨0, by simp⟩
  obtain ⟨x, t⟩ := exists_tendsto (l := tripleUltrafilter.1) (ℓ := ℓ ×ˢ 𝓝 1 ×ˢ 𝓝 0) (fun q (x : S q) => (x.1.1, ‖x.1.1‖, ‖x.1.2‖)) fun W m => by
    obtain ⟨⟨W, ε, δ⟩, ⟨m, p, z⟩, sub⟩ := ((basis_sets _).prod ((nhds_basis_Icc_pos _).prod (nhds_basis_Icc_pos _))).mem_iff.1 m
    filter_upwards [h W m _ (lt_min p z)] with q ⟨σ, m, y, a, b, c⟩
    exact ⟨⟨(σ, y), c⟩, sub ⟨m, ⟨(sub_le_sub_left (min_le_left ..) 1).trans a, (Laurent.rank_le_one σ).trans (le_add_of_nonneg_right p.le)⟩, (sub_le_self _ z.le).trans (norm_nonneg y), b.trans (by simp)⟩⟩
  refine ⟨_, _, t.fst, isUnit_iff_rank.2 (tendsto_nhds_unique (tendsto_mk₃ _) t.snd.fst), t.snd.snd, fun q a m => ?_⟩
  obtain ⟨_, ⟨β, m, rfl⟩, w, k, e⟩ := Submodule.mem_sup.1 ((x q).2 a m)
  exact ⟨β, m, Dvd.dvd.trans k (dvd_of_eq (eq_sub_of_add_eq' e))⟩

theorem seq_mem {H : (convex P).Convex} {g : Deg H} {s : I → Y.Ring} (m : ∀ q, s q ∈ Y.all.sec g) (c : IsConvex g.1) : Y.seq s ∈ Y.wideSec g :=
  (mem_wideSec c).2 ⟨_, rfl, nearby_sec (.of_forall m)⟩

theorem exists_left (u : IsConvex U) (big : 0 < X.vol U) {t} (m : t ∈ Y.wideSec D) :
    ∃ ρ β : I → Y.Ring, (∀ q, ρ q ∈ Y.all.sec U) ∧ (∀ q, β q ∈ Y.all.sec (D + U)) ∧ IsUnit (Y.seq ρ) ∧ Y.seq ρ * t = Y.seq β := by
  obtain rfl | ⟨V, c, l, a, rfl, lim⟩ := m
  · obtain ⟨z, m, i, -⟩ := exists_scalar Y u
    exact ⟨fun _ => z, 0, fun _ => m, fun _ => zero_mem _, (Pi.isUnit_iff.2 fun _ => i).map _, by rw [mul_zero, map_zero]⟩
  obtain ⟨σ, y, mem, unit, null, h⟩ := exists_cleared_seq (ℓ := 𝓟 (Y.secs U)) (N := ({a ·})) fun W sub ε p => (lim.eventually (nearby_cleared c u big p)).mono fun q h =>
    let ⟨σ, m, _, h⟩ := h.fresh (Set.countable_singleton _) Set.countable_empty; ⟨σ, sub m, h⟩
  choose β m w e using fun q => h q _ rfl
  obtain ⟨ρ, k⟩ := ((tendsto_principal.1 mem).mono fun q ⟨s, m, e⟩ => show ∃ s : Y.all.sec U, Y.fn s = σ q from ⟨⟨s, m⟩, e⟩).choice
  have same : Y.seq (ρ ·) = mk₃ σ := (mk₃_eq_iff (a := (Y.fn <| ρ ·))).2 (tendsto_const_nhds.congr' (k.mono fun q e => by simp only [e, sub_self, norm_zero]))
  refine ⟨(ρ ·), β, fun q => (ρ q).2, fun q => Y.sec_le (add_le_add l le_rfl) (m q), same ▸ unit, ?_⟩
  rw [same, ← map_mul]
  exact (mk₃_eq_iff (b := (Y.fn <| β ·))).2 (squeeze_zero (fun _ => norm_nonneg _) (fun q => (congrArg norm (e q)).trans_le (rank_mul_le_left ..)) null)

variable (Y) in
structure Clears (U : P → ℝ) (N : I → Set Y.Fn) (σ : I → Y.Fn) : Prop where
  narrow : Tendsto σ tripleUltrafilter (Y.nearby 0)
  unit : IsUnit (mk₃ σ)
  mem : ∃ y : I → Y.Fn, Tendsto (‖y ·‖) tripleUltrafilter (𝓝 0) ∧ ∀ q, ∀ a ∈ N q, ∃ β ∈ Y.all.sec U, y q ∣ σ q * a - Y.fn β

instance (D) : (Y.nearby D).IsCountablyGenerated := ((hasBasis_nearby D).to_hasBasis (p' := fun _ : ℕ => True) (s' := fun n => {a | Y.IsNearly (1 / (n + 1)) D a})
  (fun _ p => (exists_nat_one_div_lt p).imp fun _ l => ⟨trivial, fun _ => .mono l.le le_rfl⟩) fun _ _ => ⟨_, by positivity, le_rfl⟩).isCountablyGenerated

variable (Y) in
theorem exists_clears (u : IsConvex U) (big : 0 < X.vol U) : ∃ Q σ, X.Near U Q ∧ Clears Y U (od '' pad Y Q ·) σ := by
  obtain ⟨M, z, bound⟩ := X.exists_le_weak u
  obtain ⟨J, top, h⟩ := Tests.Tower.exists_slow (F := fun n j => ∃ Q, IsPolytope Q ∧ (0 < j → (∀ p, |Q (X.val n p) - U p| ≤ (j : ℝ)⁻¹ * (1 + M) * X.weak p) ∧
      ∀ᶠ i in late, Y.IsCleared (j : ℝ)⁻¹ ((j : ℝ)⁻¹ • U) U (od '' (Y.embed '' (Y.variety n).pad Q i)))) (fun _ => ⟨0, .zero, nofun⟩) fun j => by
    obtain rfl | p := j.eq_zero_or_pos
    · exact .of_forall fun _ => ⟨0, .zero, nofun⟩
    have t0 : 0 < (j : ℝ)⁻¹ := by positivity
    have c := Divisors.smul_mem (sub_nonneg.2 (j.cast_inv_le_one (α := ℝ))) u
    generalize (j : ℝ)⁻¹ = t at *
    obtain ⟨δ, q, h⟩ := terms_cleared Y c (Divisors.smul_mem t0.le u) (by rw [X.vol_smul u t0.le]; positivity) t0
    obtain ⟨Q, near⟩ := X.exists_near c
    rw [← add_smul, sub_add_cancel, one_smul] at h
    filter_upwards [near.3 δ q, near.3 t t0] with n a b
    refine ⟨_, near.2 n, fun _ => ⟨fun p => ?_, (((Y.variety n).tendsto_pad _).eventually
      (eventually_copy (h n _ (near.2 n) fun p => sub_le_iff_le_add'.1 (le_of_abs_le (a p))))).mono fun i h => ?_⟩⟩
    · have k := abs_le.1 (b p)
      dsimp at k
      exact abs_le.2 ⟨by nlinarith [le_of_abs_le (bound p)], by nlinarith [neg_le_of_abs_le (bound p)]⟩
    obtain ⟨g, e⟩ := exists_move_on TestsBoundedBy.odd ((Y.variety n).finite_pad (Q n) i).countable
    simpa only [← Set.image_congr (f := od) e, Set.image_image, map_oddEmbedding, Set.mem_ofPred_eq] using h g
  choose Q q h using h
  have inv := (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp top
  replace h := (top.eventually_gt_atTop 0).mono h
  obtain ⟨σ, y, a, b, c⟩ := exists_cleared_seq (ℓ := Y.nearby 0) (N := (od '' pad Y Q ·)) (V := U) fun W m ε p => eventually_threefoldUltrafilter.2 <| by
    filter_upwards [h, inv.eventually (eventually_mem_nearby (Divisors.unit_mem (zero_mem _)) u m), inv.eventually (Ioc_mem_nhdsGT p)] with n h m l
    filter_upwards [tendsto_snd_pairFilter.eventually h.2] with i h
    obtain ⟨_, ⟨σ, k, rfl⟩, -, y, a, b, c⟩ := h.fresh ((finite_pad Y Q (n, i)).image _).countable Set.countable_empty
    exact ⟨Y.fn σ, nearby_sec (l := pure σ) (s := id) (by rwa [zero_add]) m, y, (sub_le_sub_left l.2 1).trans a, b.trans l.2, c⟩
  refine ⟨Q, σ, ⟨u, q, fun ε p => ?_⟩, a, b, y, c⟩
  filter_upwards [h, inv.eventually (Ioc_mem_nhdsGT (show 0 < ε / (1 + M) by positivity))] with n h l p
  exact (h.1 p).trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).1 l.2) (X.weak_pos p).le)

variable (Y pos) in
def IsTame (z : I → Y.Fn) : Prop := ∃ U Q w, X.Near U Q ∧ (∀ q, w q ∈ span Y.Cᵐᵒᵖ (ev '' (od '' pad Y Q q))) ∧ IsNull Y.C tripleUltrafilter (κ Y pos) (z - w)

variable {z w a : I → Y.Fn}

theorem IsTame.of (h : X.Near U Q) (m : ∀ q, z q ∈ span Y.Cᵐᵒᵖ (ev '' (od '' pad Y Q q))) : IsTame Y pos z := ⟨U, Q, z, h, m, sub_self z ▸ .zero⟩

theorem IsTame.isNull (e : vec Y pos z = vec Y pos w) : IsTame Y pos z → IsTame Y pos w → IsNull Y.C tripleUltrafilter (κ Y pos) (z - w) := by
  rintro ⟨U, Q, x, h, m, a⟩ ⟨V, R, y, k, n, b⟩
  have mono {Q R} (l : Q ≤ R) (q) : span Y.Cᵐᵒᵖ (ev '' (od '' pad Y Q q)) ≤ span _ (ev '' (od '' pad Y R q)) :=
    Submodule.span_mono (Set.image_mono (Set.image_mono (Set.image_mono ((Y.variety _).pad_mono (l _)))))
  have same {z x} (h : IsNull Y.C tripleUltrafilter (κ Y pos) (z - x)) : vec Y pos z = vec Y pos x := sub_eq_zero.1 ((map_sub ..).symm.trans h.mk)
  exact ((a.sub b).add (isNull_of_mk (z := x - y) (isStable_odd_image₂ Y pos (h.sup k)) (κ_pos Y pos) (fun _ => (finite_pad ..).image _) (mul_nonneg pos.le (vol_nonneg X (h.sup k).1))
    (fun q => sub_mem (mono le_sup_left q (m q)) (mono le_sup_right q (n q)))
    (show vec Y pos _ = 0 by rw [map_sub, ← same a, ← same b, e, sub_self]))).congr fun _ => by dsimp only [Pi.add_apply, Pi.sub_apply]; abel

theorem IsTame.mul {s} (h : s ∈ Y.flat.all.sec U) (c : IsConvex U) (e : mk₃ a = Y.flat.fn s) : IsTame Y pos z → IsTame Y pos fun q => ev (ev (a q)) * z q := by
  rintro ⟨V, R, x, k, m, null⟩
  obtain ⟨Q, near⟩ := X.exists_near c
  have img (q) : span Y.Cᵐᵒᵖ (ev '' ((ev (a q) * ·) '' (od '' pad Y R q))) = (span _ (ev '' (od '' pad Y R q))).map (lmul Y.C (ev (ev (a q)))) := by
    simp only [Submodule.map_span, Set.image_image, map_mul, lmul_apply]
  have le := Ambient.dimLe_of_Rk (K := Y.C) (U := tripleUltrafilter) (A := fun q => (ev (a q) * ·) '' (od '' pad Y R q)) (B := (od '' pad Y (Q + R) ·)) (c := r * X.vol V) (κ_pos Y pos)
    (fun _ => ((finite_pad ..).image _).image _) (fun _ => (finite_pad ..).image _)
    (fun Λ p ε z => ((isStable_odd_image₂ Y pos k).dimLe Λ p ε z).mono fun q => le_trans (mul_le_mul_of_nonneg_left
      (by simpa only [Set.image_empty] using excess_lmul (K := Y.C) (ev (a q)) (od '' pad Y R q) ∅) p.le)) le_rfl <| (Rk.eq_zero <| by
      rintro _ ⟨y, m, rfl⟩
      choose y m eq using fun q => (img q).le (m q)
      have := smul_mem_pads (pos := pos) (v := vec Y pos y) near k h ⟨y, m, rfl⟩
      rw [← e, smul_vec] at this
      rw [← funext eq]; exact this).trans_le zero_le
  obtain ⟨y, m, n⟩ := exists_near le fun q => (img q).ge (Submodule.mem_map_of_mem (m q))
  exact ⟨_, _, y, near.add k, m, ((null.ev (ev <| a ·)).add n).congr fun q => by simp only [Pi.add_apply, Pi.sub_apply, mul_sub, lmul_apply, sub_add_sub_cancel]⟩

end FormsAsCovers.Summit.Free
