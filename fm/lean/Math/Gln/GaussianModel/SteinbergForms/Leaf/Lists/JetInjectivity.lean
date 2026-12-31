import Gln.GaussianModel.SteinbergForms.Leaf.Lists.Schwarz
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.WeightBounds
import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.CompactMonodromyBumps
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.Main
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.MaximumForSections

noncomputable section

namespace SteinbergForms.Leaf.Setting

open GaussianFoundations Maass RankTwoForms Filter Topology MeasureTheory Set Grids
open Potential (lg log_negPower log_le_log₂)
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open Filling (Divisor)
open scoped NNReal Pointwise MatrixGroups

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {v : Vertex m} {V : Finset Rim} {c : Rim} {d : Side → ℝ} {A : Annulus} {μ η t : ℝ}
  {W : Finset (Fin 2 × (Fin (m + 1) → ℚ_[ℓ]))} {D : Divisor (m + 1)} {β : Rim →₀ ℝ}

theorem eventually_gain (h : c ∈ V) (fl : ∀ c' ∈ β.support, c' ≠ c → (fun z => lg (c'.size z.base)) ∈ flats (v.over c)) (p : ∀ k, 0 < d k)
    (thick : ∀ k ∈ sides V, Sum.elim (Divisor.deg D) β k < d k) {T} (near : T ∈ margin (v.over c)) (t₀ : 0 < t) :
    ∃ F, Primitive F ∧ ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ X in L.long v V, ∀ (𝓕 : Filter L.Fun) s, (∀ Y ⊆ T, Bounded Y → ∀ θ, ∀ᶠ φ in 𝓕, φ.IsSection Y θ ∧
      φ.IsBoundedByPow univ Y (pw s * v.bound D β ·) ∧ φ.IsBoundedByPow univ (Y ∩ X.tubes d (X.loss d + t)) (pw (s + t) * v.bound D β ·)) →
      ∀ Y ⊆ (v.over c).piece F 0, Bounded Y → ∀ᶠ φ in 𝓕, φ.IsBoundedByPow univ Y (pw (s + δ) * v.bound D β ·) := by
  obtain ⟨Q, aff, freq⟩ := (v.over c).exists_affinoid
  obtain ⟨F₀, p₀, orbit⟩ := exists_poly ((v.over c).transitive aff freq)
  obtain ⟨C, cpt, move⟩ := L.cocompact L.isOpen_window L.nonempty_window
  replace cpt := aff.bounded.compact_smul cpt
  obtain ⟨Ω, bd, F₁, p₁, H⟩ := L.corners (v.over c) cpt
  obtain ⟨Ψ, fl, eq⟩ := exists_flat v (D := D) fl
  obtain ⟨S, ⟨F₂, p₂, sub⟩, good⟩ := eventually_smallSets.1 (Eventually.and fl ((eq.and near).smallSets.and
    ((hasPositiveGenericLimit_bound (v.over c) D β).div (.prod (s := .univ) (a := fun k z => growth v (c.side k) z ^ Sum.elim (Divisor.deg D) β (c.side k)) fun
      | none => ((hasPositiveGenericLimit_size _ c).div (.const (negPower_pos _))).rpow _ | some k => (hasPositiveGenericLimit_metric _ k).rpow _)).above))
  obtain ⟨F, prim, dvd, k⟩ := L.exists_chambers v h (p₀.mul (Primitive.mul p₁ p₂))
  obtain ⟨μ, o, H, sub⟩ := (eventually_mem_nhdsWithin.and <| (H F (dvd_of_mul_right_dvd (dvd_of_mul_left_dvd dvd))).and <|
    ((Rat.continuous_coe_real.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually (sub F (dvd_of_mul_left_dvd (dvd_of_mul_left_dvd dvd)))).exists
  obtain ⟨fl, eq, M, M₀, above⟩ := good _ sub
  obtain ⟨M, rfl⟩ := Curve.exists_eq_negPower M₀
  replace above {z} (i : z ∈ (v.over c).piece F μ) : -M ≤ Ψ z := by
    have := (above z i).trans_eq congr($((eq z i).1) / _)
    simp only [← powNeg_neg_mul_log (one_pos.trans_le (one_le_growth i _)), ← negPower_neg_sum] at this
    rw [le_div_iff₀ (negPower_pos _), ← pw_add, negPower_le_negPower] at this; linarith
  obtain ⟨E, -, k⟩ := k μ (mod_cast o)
  obtain ⟨l, l₁, l₀, lt⟩ := ((eventually_gt_nhds one_pos).and (eventually_all.2 fun k =>
    (tendsto_id.mul_const _).eventually_const_lt ((thick _ (c.side_mem h k)).trans_eq (one_mul _).symm))).exists_lt
  refine ⟨F, prim, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds (mul_pos (sub_pos.2 l₁) t₀)), nhdsWithin_le_nhds (eventually_all.2 fun k =>
    (((tendsto_id (x := 𝓝 0)).const_mul (E + 2 / 1)).const_add _).eventually_lt_const ((lt k).trans_eq' (by rw [mul_zero, add_zero])))] with δ (δ₀ : 0 < δ) δ₁ slack
  filter_upwards [k, (tendsto_loss d).eventually_le_const (sub_pos.2 δ₁)] with X k loss 𝓕 s hyp Y y b
  have := X.loss_nonneg p
  obtain ⟨Φ, P, B, cover, k⟩ := k (fun _ => 1) _ d l l₀ (X.loss d + t) (by linarith) δ δ₀.le (fun _ => one_pos) p slack
  have inn : (v.over c).piece F 0 ⊆ (v.over c).piece F μ := fun z j => (cover z j).2.elim fun i j => (k i).2.2.subset j
  have eq₀ {z} (j : z ∈ (v.over c).piece F 0) : v.bound D β z = pw (-Ψ z) := by simp [-Fintype.sum_option, (eq z (inn j)).1, growth_eq j]
  have big := ((b.union cpt).union bd).subset (inter_subset_left (t := (v.over c).piece F μ))
  filter_upwards [hyp _ (fun z j => (eq z j.2).2) big (s + δ + M + |B|)] with φ ⟨sec, all, low⟩
  refine sec.invariant.le_of_domain (J := Unit) (Z := fun _ => L.window) (P := fun _ => C • Q ∩ (v.over c).piece F 0) (b := fun _ z => pw (s + δ) * v.bound D β z) big
    (fun z j => ⟨.inl (.inl j), inn (y j)⟩) (fun z j => by rw [eq₀ (y j), ← pw_add, negPower_le_negPower]; linarith [above (inn (y j)), abs_nonneg B])
    (fun _ => ⟨.rfl, fun z j => ⟨.inl (.inr j.1), inn j.2⟩, .mono (v := fun z => pw (s + δ - Ψ z - Φ z)) (.cover (s := .univ) (V := fun i => C • Q ∩ P i) fun z j => ?_) (subset_univ _) .rfl
      fun z j => by rw [eq₀ j.2, ← pw_add, negPower_le_negPower]; linarith [(cover z j.2).1]⟩) fun g z j => ?_
  · obtain ⟨i, mem⟩ := (cover z j.2).2
    obtain ⟨lower, F, ch⟩ := k i
    have ⟨ι, _, a, b, u, mon, corner⟩ := ch
    refine ⟨i, by simp, ⟨j.1, mem⟩, H ι a b _ u mon _ ((sub_mem (add_mem (flat_congr (fl _) ch.subset fun _ _ => rfl) F) (const_mem_flat _ (s + δ) ..)).imp
      fun _ => .imp_right fun e z j => by rw [← e z j]; dsimp; ring_nf) φ _ _ (fun z j => negPower_anti ?_) (fun U l => sec.near U fun z j => ⟨.inr (l j).1, ch.subset (l j).2⟩) ?_⟩
    · linarith [above (ch.subset j.2), (lower z j.2).1, neg_abs_le B]
    refine ((low.mono (V := {z ∈ Ω ∩ P i | _}) (subset_univ _) (fun z j => ?_) fun z j => ?_).union
      (all.mono (V := {z ∈ Ω ∩ P i | _}) (subset_univ _) (fun z j => ⟨.inr j.1.1, ch.subset j.1.2⟩) fun z j => ?_)).subset
      fun z j => (corner z j.1.2 j.2).imp (⟨j.1, ·⟩) (⟨j.1, ·⟩)
    · exact ⟨⟨.inr j.1.1, ch.subset j.1.2⟩, j.2.1.2⟩
    · rw [eq₀ j.2.1.1, ← pw_add, negPower_le_negPower]; nlinarith [j.2.2]
    · rw [(eq z (ch.subset j.1.2)).1, ← pw_add, negPower_le_negPower]; linarith [j.2]
  obtain ⟨β, q⟩ := orbit z (y j).1 _ (fun i => by simpa using ((y j).2.1 i).2) (by simp) <| le_antisymm
    (aeval_near (t := ((v.over c).coord · z)) (fun i => by simpa using ((y j).2.1 i).2) (by simp) _).1 (by simpa using (piece_dvd _ (dvd_of_mul_right_dvd dvd) (y j)).2.2)
  obtain ⟨γ, a, b⟩ := move g β⁻¹
  exact ⟨γ, (), a, ⟨by simpa [mul_smul] using Set.smul_mem_smul b q, by simpa using y j⟩, by rw [bound_smul v (y j).1]⟩

theorem eventually_into (_ : 2 ≤ m) (q : 0 < μ) (hV : ∀ c ∈ V, A.Holds μ c) (hW : HasPoles W D) (_ : 0 ≤ Divisor.deg D)
    (flat : ∀ c ∈ β.support, c ∈ V ∨ A.Misses c ∨ ∀ y ∈ A.set 0, ‖y - c.centre‖₊ ≤ pw c.depth) (p : ∀ k, 0 < d k)
    (thick : ∀ k ∈ sides V, Sum.elim (Divisor.deg D) β k < d k) (o : 0 < η) :
    ∀ᶠ X in L.long v V, ∀ Y, A.Inner 0 W Y → ∀ C : ℝ≥0, ∃ Y' θ, A.Inner 0 W Y' ∧ ∀ {T e π} (R : X.Jets d T e π) (φ : L.Fun), L.left e φ = φ →
      φ.IsSection Y' θ → φ.IsBoundedByPow .univ Y' (C * v.bound D β ·) → φ.IsBoundedByPow .univ {z ∈ Y' | z.base ∉ A.set μ} (v.bound D β) →
      (∀ j, ‖(R j).read φ‖₊ ≤ v.bound D β (X.point j).2) → φ.IsBoundedByPow .univ Y (pw (-η) * v.bound D β ·) := by
  classical
  wlog η₁ : η ≤ 1 generalizing η
  · refine (this one_pos le_rfl).mono fun X h Y y C => (h Y y C).imp fun _ => .imp fun _ => .imp_right fun h _ _ _ R φ a b c d e => ?_
    exact (h R φ a b c d e).mono (subset_univ _) .rfl fun _ _ => by gcongr; linarith
  by_cases! n : ∃ l ∈ W, l.2 = 0
  · obtain ⟨l, i, e⟩ := n
    exact .of_forall fun _ Y ⟨_, c, p, s⟩ _ => ⟨∅, 0, inner_empty, by intros; exact Fun.IsBoundedByPow.empty.subset fun z j => p.not_ge (by simpa [e, wall_zero] using (s j).2 l i)⟩
  by_cases apart : (V : Set Rim).Pairwise Rim.Apart; swap; · exact .of_forall fun X => (apart X.apart).elim
  obtain ⟨r, r₀, zone⟩ := (V.eventually_all.2 fun c i => margin_zone v (hV c i) q n).exists_gt
  choose F prim gain using fun c : V => eventually_gain (L := L) (v := v) c.2 (fun c' i n => (flat c' i).elim (fun i => apart_mem_flats v (apart c.2 i n.symm)) fun h =>
    have k := margin_set v (hV c c.2) q; size_mem_flats _ (h.imp (fun h => k.mono fun _ => h _) fun h => k.mono fun _ => h _)) p thick (zone c c.2) o
  obtain ⟨δ, gain, δ₀, δ₁⟩ := ((eventually_all.2 gain).and (Ioo_mem_nhdsGT o)).exists
  obtain ⟨h, value⟩ := eventually_bound (L := L) (v := v) (V := V) D β
  filter_upwards [eventually_all.2 gain, value, eventually_generic (p := fun _ z => z ∈ A.zone 0 W r) fun c i => generic_le (zone c i)] with X gain value mem Y y C
  let _ : SemilatticeSup {Y // A.Inner 0 W Y} := Subtype.semilatticeSup fun _ _ => inner_union
  have : Nonempty {Y // A.Inner 0 W Y} := ⟨Y, y⟩
  let H (x : {Y // A.Inner 0 W Y} × ℝ) := {φ : L.Fun | (∃ T e π, ∃ R : X.Jets d T e π, L.left e φ = φ ∧ ∀ j, ‖(R j).read φ‖₊ ≤ v.bound D β (X.point j).2) ∧
    φ.IsSection x.1 x.2 ∧ φ.IsBoundedByPow univ x.1 (C * v.bound D β ·) ∧ φ.IsBoundedByPow univ {z ∈ x.1.1 | z.base ∉ A.set μ} (v.bound D β)}
  have basis := hasBasis_iInf_principal (s := H) <| Antitone.directed_ge <| show Antitone H from fun x x' l φ k =>
    ⟨k.1, k.2.1.mono l.1 l.2, k.2.2.1.subset l.1, k.2.2.2.subset fun _ i => ⟨l.1 i.1, i.2⟩⟩
  have hyp {Y} (y θ) := basis.mem_of_mem (i := (⟨Y, y⟩, θ)) trivial
  let P (s) := ∀ Y, A.Inner 0 W Y → ∀ᶠ φ in ⨅ x, 𝓟 (H x), φ.IsBoundedByPow univ Y (pw s * v.bound D β ·)
  suffices P (-η) from
    let ⟨x, _, k⟩ := basis.eventually_iff.1 (this Y y); ⟨x.1, x.2, x.1.2, fun R φ a b c d e => k ⟨⟨_, _, _, R, a, e⟩, b, c, d⟩⟩
  have deep {Y} (y : A.Inner 0 W Y) (s) : ∃ θ, ∀ z ∈ Y, pw θ ≤ pw s * v.bound D β z := by
    obtain ⟨r, p, l⟩ := y.2
    obtain ⟨a, p, k⟩ := above_bound v (A := A) (β := β) hW p
    obtain ⟨t, rfl⟩ := Curve.exists_eq_negPower p
    exact ⟨s + t, fun z i => by grw [pw_add, k z (l i)]⟩
  suffices step : ∀ s ≤ -η, P s → P (s + δ / 2) by
    obtain ⟨s, e⟩ := Curve.exists_eq_negPower (add_pos_of_right one_pos C)
    obtain ⟨k, l⟩ := exists_lt_nsmul (half_pos δ₀) (-η - s)
    have start : P s := fun Y y => mem_of_superset (hyp y 0) fun φ k => k.2.2.1.mono (subset_univ _) .rfl fun _ _ => by grw [← e, ← le_self_add]
    have mono {s} (l : -η ≤ s) (k : P s) : P (-η) := fun Y y => (k Y y).mono fun _ k => k.mono (subset_univ _) .rfl fun _ _ => by gcongr
    clear e; induction k generalizing s with
    | zero => exact mono (by linarith [zero_nsmul (δ / 2)]) start
    | succ k I => exact (le_total s (-η)).elim (fun a => I _ (by linarith [succ_nsmul (δ / 2) k]) (step s a start)) (mono · start)
  intro s le now Y ⟨b, c, c₀, sub⟩
  obtain ⟨Ω, bd, -, ω, max⟩ := L.maximum v (S := A.edges ∪ V.image fun c => (c.centre, c.depth)) (F := ∏ c, F c) Finset.subset_union_left
    (by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun c _ => prim c) b c₀ sub (pw (-δ)) (half_pos δ₀)
  obtain ⟨θ, small⟩ := deep ⟨bd, ω⟩ (s + δ)
  replace gain (c : V) := gain c (⨅ x, 𝓟 (H x)) s (fun Y l b θ => by
    have y : A.Inner 0 W Y := ⟨b, r, r₀, l⟩
    have u := inner_union y (inner_iUnion fun j => ⟨(X.affinoid j).bounded, r, r₀, mem j⟩)
    have i (j) : X.piece j ⊆ Y ∪ ⋃ j, X.piece j := subset_union_of_subset_right (subset_iUnion ..) _
    obtain ⟨θ', small⟩ := deep u (s + η)
    filter_upwards [hyp y θ, hyp u θ', now _ u] with φ a ⟨⟨T, e, π, R, E, read⟩, sec, _⟩ all
    refine ⟨a.2.1, all.subset subset_union_left, sec.invariant.le_of_domain (P := fun j => X.core d j (X.loss d + η)) (b := fun j _ => pw (s + h (X.rim j) + η)) u.1
      (fun _ j => .inl j.1) (fun z j => small z (.inl j.1)) (fun j => ⟨X.leaves_subset j, fun _ k => i j k.1, ?_⟩) fun g z k => ?_⟩
    · refine (R j).taylor ⟨o.le, η₁⟩ E ((sec.near _ (i j) (X.affinoid j)).mono .rfl fun z k => ?_) (all.mono (subset_univ _) (fun _ k => i j k.1) fun z k => ?_) ?_
      · grw [small z (i j k), value j z k, add_right_comm, ← pw_add]
      · rw [value j z k.1, pw_add]
      · grw [read, value j _ (X.point_mem j).2, negPower_le_negPower]; linarith
    obtain ⟨γ, j, a, b⟩ := X.exists_mem_core p (by linarith) g k.2
    exact ⟨γ, j, a, b, by rw [← bound_smul v k.2.1 (L.toSL γ), value j _ b.1, add_right_comm, ← pw_add]⟩) _ inter_subset_right (bd.subset inter_subset_left)
  filter_upwards [eventually_all.2 gain, hyp ⟨bd, ω⟩ θ, now _ ⟨bd, ω⟩] with φ gain ⟨_, sec, _, edge⟩ all
  obtain ⟨r, r₀, ω⟩ := ω
  choose! Ψ toric same using show ∀ c ∈ β.support, ∃ Ψ ∈ v.toric A (A.edges ∪ V.image fun c => (c.centre, c.depth)) W, ∀ z ∈ Ω, Ψ z = lg (c.size z.base) from fun c i => by
    obtain k | k | k := flat c i
    · exact ⟨_, Submodule.subset_span (.inr (.inr (.inr ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ k), rfl⟩))), fun _ _ => rfl⟩
    · exact ⟨_, Submodule.subset_span (.inr (.inr (.inl ⟨c.centre, fun i => by simpa using k _ i, rfl⟩))), fun z i => congrArg _ (max_eq_left (k _ (ω i).1)).symm⟩
    · exact ⟨_, Submodule.smul_mem _ (-c.depth : ℝ) (Submodule.subset_span (.inl rfl)), fun z i => by simp [Rim.size, k _ (ω i).1]⟩
  refine (max _ ⟨_, sub_mem (add_mem (sum_mem fun l i => Submodule.smul_mem _ (D l) (Submodule.subset_span (.inr (.inl ⟨_, hW.mem l i, rfl⟩))))
    (sum_mem fun c i => Submodule.smul_mem _ (β c) (toric c i))) (Submodule.smul_mem _ (s + δ) (Submodule.subset_span (.inl rfl))), fun z i => ?_⟩
    φ univ θ small sec.near (all.mono (subset_univ _) .rfl fun _ _ => by simp [← mul_assoc, ← pw_add])
    (.cover (s := .univ) (V := fun c : Option V => c.elim {z ∈ Ω | z.base ∉ A.set μ} fun c => Ω ∩ (v.over c).piece (F c) 0) ?_)).mono (subset_univ _) .rfl
    fun _ _ => by rw [← mul_assoc, ← pw_add]; gcongr 2; linarith
  · rw [bound_eq v (bd.log_ne i) fun l j => r₀.trans_le ((ω i).2 _ (hW.mem l j)), ← pw_add]
    simp +contextual [-Finsupp.mem_support_iff, sub_eq_add_neg, Grids.level, fun c j => same c j z i]
  rintro z ⟨i, e, k, _, j⟩
  obtain k | k := Finset.mem_union.1 k
  · refine ⟨none, by simp, ⟨i, fun n => ?_⟩, edge.mono (subset_univ _) .rfl fun _ _ => le_mul_of_one_le_left' (negPower_zero.ge.trans (negPower_anti (by linarith)))⟩
    have : ‖z.base - e.1‖₊ = pw e.2 := (centre_eq ⟨v.basis, v.height, e.1, e.2, ‹_›⟩ z).trans (by simpa using j.2.1 none)
    obtain rfl | k := Finset.mem_insert.1 k
    exacts [q.not_ge (by simpa using this.ge.trans n.1), q.not_ge (by simpa using (n.2 e k).trans this.le)]
  obtain ⟨c, a, rfl⟩ := Finset.mem_image.1 k
  exact ⟨some ⟨c, a⟩, by simp, ⟨i, piece_dvd (v.over c) (Finset.dvd_prod_of_mem F (Finset.mem_univ _)) j⟩, gain _⟩

end SteinbergForms.Leaf.Setting
