import Gln.GaussianModel.RankTwo.Square.Reciprocity.CommonSeries
import Gln.GaussianModel.RankTwo.Square.Reciprocity.CongruentSections
import Gln.GaussianModel.RankTwo.Square.ModerateSize.JetDecomposition
import Gln.GaussianModel.RankTwo.Square.FarImages.TaylorTests

noncomputable section
namespace RankTwoForms.Square.Mirror
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology Set Real MeasureTheory

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {P : SubField L}
  {ξ t : Posn} {c c' e r ℓ h : ℝ} {T : Set Site}

theorem jets_le_of_taylor {F : Q.Factor} {U X : L.Sub ι} {A} (u : F.Follows c U A) (a : Q.IsFn P A) (o : ∀ t, On F.sitesᶜ (A t)) (x : On F.sitesᶜ X)
    (l : 0 < ℓ ∧ sideOf ℓ ≤ 2⁻¹) (p : 0 < h) (b : ∀ σ ∈ Moderate.nearBox t ℓ, (Q.taylor (h * exp σ.1) σ A fun _ => X) ≤ e) : F.jets (strip t ℓ h) U X ≤ c + e := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  have lim := Moderate.tendsto_piece l.1
  obtain ⟨n, z, k, w⟩ := ((eventually_gt_atTop 0).and <| (lim.eventually (u.jets_le_taylor a o pos)).and
    (((lim.mono_right nhdsWithin_le_nhds).mul_const h).eventually_lt_const (u := F.width) (by simpa using F.width_pos))).exists
  grw [F.jets_le_avg l p z x, Moderate.avg_mono (g := fun _ => c + e + ε) fun σ m => by linarith [k σ h X p w x, b σ m], Moderate.avg_const z]

theorem bdd_drift {A : Posn → L.Sub ι} (a : Q.IsFn P A) (p : 0 < h) : Bdd (Q.drift h A) := .of_mem fun _ => ⟨a.drift_nonneg p _,
  add_le_add (a.taylor_le_card (.const (P := ⊤) trivial) (by positivity)) ((IsFn.const (P := ⊤) trivial).taylor_le_card a (by positivity))⟩

theorem exists_bad (y : ℕ → Posn) {b : ℕ → ℝ} {n : ℕ} (l : 0 < ℓ) (p : 0 < c) (z : ∀ j, 0 ≤ b j) (s : ℓ * ∑ j ∈ .range n, b j ≤ c * e) :
    ∃ bad : Set Posn, volume bad ≤ .ofReal e ∧ ∀ j < n, ∀ ξ ∈ boxAt (y j) ℓ, ξ ∉ bad → b j ≤ c := by
  refine ⟨⋃ j ∈ {j ∈ Finset.range n | c < b j}, boxAt (y j) ℓ, ?_, fun j k ξ m h => not_lt.1 fun i => h (mem_biUnion (x := j) (by simp [k, i]) m)⟩
  grw [measure_biUnion_finset_le]; simp only [volume_boxAt]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => l.le]
  refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left (le_trans ?_ s) p)
  grw [← Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (c < b ·) _) fun j _ _ => z j, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j m => by grw [(Finset.mem_filter.1 m).2, mul_comm]

namespace Setting
variable (S : Setting Q)

theorem ℓ_mem : S.ℓ ∈ Ioc 0 1 := ⟨S.scales.long, by linarith [S.scales.short, S.scales.small, le_sideOf S.ℓ]⟩

theorem ℓ_small : 0 < S.ℓ ∧ sideOf S.ℓ ≤ 2⁻¹ := ⟨S.scales.long, by linarith [S.scales.short, S.scales.small]⟩

theorem series_of_strip {X : L.Sub Unit} {V A B : PrimePlace L → L.Sub Unit} {a b} (p : 0 ≤ ξ.1) (k : S.Small (frob Θ) (c * S.m) (S.K ξ S.θ)) (mem : Θ.field X)
    (bdl : Bdl X) (v : ∀ x, Θ.field (V x)) (full : ∀ x, exc (X ⊔ V x) (S.K ξ S.θ) ≤ exc X (S.K ξ S.θ) + c * S.m)
    (low : S.Λ * (ht X + ht (S.K ξ S.θ) - ht (X ⊓ S.K ξ S.θ)) ≤ c * S.m)
    (cong : S.w (fun x => Q.reductionRankModulo x S.δ X (Θ.tr x.1.frob (V x))) - S.w (fun x => Q.reductionRankModulo x S.δ (X ⊓ S.K ξ S.θ) (Θ.tr x.1.frob (V x))) ≤ c * S.m)
    (second : ∀ x, On S.F.sitesᶜ (A x) ∧ rk (A x) ≤ S.jets ξ X + e ∧ S.F.jets (strip (ξ + x.1.frob) S.ℓ S.h) X (A x) ≤ a x)
    (first : ∀ x, On S.F.sitesᶜ (B x) ∧ rk (B x) ≤ S.jets ξ X + e ∧ S.F.jets (strip ξ S.ℓ S.h) (Θ.tr x.1.frob (V x)) (B x) ≤ b x)
    (ba : Bdd a) (bb : Bdd b) (wa : S.w a + S.ε + 5 * c ≤ e) (wb : S.w b + S.ε + 5 * c ≤ e) : S.Series (frob Θ) ξ (5 * c) e (X ⊔ S.K ξ S.θ) A B := by
  have pos := S.m_pos
  have loss := (S.liouville bdl k.2).trans low
  have four (Y : PrimePlace L → L.Sub Unit) (l : ∀ x, Θ.tr x.1.frob (S.K ξ S.θ) ≤ Y x) :
      S.w (fun x => Q.reductionRankModulo x S.δ X (Y x)) ≤ S.w (fun x => Q.reductionRankModulo x S.δ (Θ.tr x.1.frob (V x)) (Y x)) + 2 * (c * S.m) := by
    have h := S.mono fun x _ => Q.reductionRankModulo_four x S.δ X (Y x) (X ⊓ S.K ξ S.θ) (Θ.tr x.1.frob (V x))
    simp only [Q.reductionRankModulo_of_le _ _ (inf_le_left (a := X) (b := S.K ξ S.θ))] at h; expand_mean at h
    linarith [k.4, S.mono fun x _ => Q.reductionRankModulo_mono x S.δ (inf_le_right (a := X) (b := S.K ξ S.θ)) (l x)]
  have m := Class.sup _ mem k.1
  have small : S.Small (frob Θ) (5 * c * S.m) (X ⊔ S.K ξ S.θ) := by
    refine ⟨m, Bdl.sup bdl k.2, by linarith [mul_le_mul_of_nonneg_left (ht_sup_add_inf bdl k.2) S.nonneg, k.nonneg], ?_⟩
    have l x := (frob Θ x).mono k.1 m le_sup_right
    have h₁ := S.mono fun x _ => Q.reductionRankModulo_sup_le x S.δ X (S.K ξ S.θ) (frob Θ x (X ⊔ S.K ξ S.θ))
    have h₂ : S.w (fun x => Q.reductionRankModulo x S.δ (Θ.tr x.1.frob (V x)) (frob Θ x (X ⊔ S.K ξ S.θ))) ≤ c * S.m := S.w.le_const fun x => by
      have := full x
      grw [Q.reductionRankModulo_le_excess, (frob Θ x).exc_apply_apply (v x) m]; simp only [exc, sup_left_comm (V x), sup_assoc] at this ⊢; linarith
    expand_mean at h₁
    linarith [four _ l, k.4, S.mono fun x _ => Q.reductionRankModulo_mono x S.δ (le_refl (S.K ξ S.θ)) (l x)]
  have jets : S.jets ξ (X ⊔ S.K ξ S.θ) = S.jets ξ X := by simp [jets_eq, exc]
  have plus (x : PrimePlace L) := (log_prime_pos x.1).le
  refine ⟨⟨small.id, by simp, fun x => (second x).1, fun x => jets ▸ (second x).2.1, ?_⟩, small, by simp, fun x => (first x).1, fun x => jets ▸ (first x).2.1, ?_⟩
  · refine (S.mono (g := fun x => (a x + S.ε) * S.m + Q.loss x S.δ X (S.K ξ S.θ)) fun x r => ?_).trans ?_
    · grw [S.near_le r (s := ξ) 1 (by simp) (by simp [plus]) p _ X, (second x).2.2]; simp [Square.loss, exc, sup_right_comm]
    · expand_mean; linarith [mul_le_mul_of_nonneg_right wa pos.le, k.nonneg]
  refine (S.mono (g := fun x => (b x + S.ε) * S.m + (exc X (S.K ξ S.θ) + c * S.m - Q.reductionRankModulo x S.δ (Θ.tr x.1.frob (V x)) (Θ.tr x.1.frob (S.K ξ S.θ)))) fun x r => ?_).trans ?_
  · grw [S.near_le r (s := ξ + x.1.frob) (-1) (by simp) (by simp [plus]) p _ (Θ.tr x.1.frob (V x)), (first x).2.2, ← full x]
    rw [pow_unit, show S.K (ξ + x.1.frob) S.θ = Θ.tr x.1.frob (S.K ξ S.θ) by rw [S.F.tr_K (profile_strip S.scales.thick.le), shift_strip],
      ← (frob Θ x).map_sup m (v x), (frob Θ x).exc_apply_apply (Class.sup _ m (v x)) k.1]
    simp [exc, sup_right_comm X _ (V x)]
  have h := S.mono fun x _ => Q.reductionRankModulo_triangle x S.δ X (frob Θ x (S.K ξ S.θ)) (S.K ξ S.θ)
  unfold Square.loss at loss; expand_mean at h loss ⊢
  linarith [mul_le_mul_of_nonneg_right wb pos.le, four _ fun _ => le_rfl, k.4, S.swap (frob Θ) k.1]

variable {S} {A : Posn → L.Sub Unit} (a : S.Entry S.F T r c A) (cont : ∀ s t, dist s t ≤ 2 * sideOf S.ℓ → dist (A s) (A t) ≤ c)
include a cont

theorem jets_strip_le_add_drift {U} (u : S.F.Follows c U A) (m : ξ ∈ boxAt t S.ℓ) : S.F.jets (strip t S.ℓ S.h) U (A ξ) ≤ c + (c + Q.drift (3 * S.h) A ξ) := by
  have p := S.scales.pos
  have k : Q.IsFn ⊤ fun _ => A ξ := .const trivial
  refine jets_le_of_taylor u a.toIsFn a.off (a.off _) S.ℓ_small p fun σ n => ?_
  have l : S.h * exp σ.1 ≤ 3 * S.h * exp ξ.1 := by
    grw [show σ.1 ≤ ξ.1 + 1 by linarith [m.1.1, Moderate.fst_le_of_nearBox n, sideOf_le_one S.ℓ_mem.2], exp_add, exp_one_lt_three]; linarith
  grw [a.taylor_mono_depth k (by positivity) l, drift, ← k.taylor_nonneg a.toIsFn (by positivity), add_zero]
  refine le_of_tendsto_of_tendsto' (a.tendsto_huge k (by positivity) σ) ((a.tendsto_huge k (by positivity) ξ).const_add c) fun x => ?_
  grw [Q.reductionRankModulo_le_add _ _ _ _ (A (ξ + x.1.frob)) (A ξ), excess_self₃, excess_le_dist₂, cont _ _ (by
    grw [dist_add_right, dist_triangle_right _ _ t, dist_lt_of_mem_boxAt m, dist_eq_norm, n.2, two_mul])]; linarith

theorem exists_series [HasCopies L] [Q.Division] (k : S.Moves (frob Θ) c) (pos : 0 < c) (l : c ≤ c') (l' : c' ≤ S.ε) (tiny : c * (10 * S.θ + 4) ≤ c' * S.h * S.ε)
    (wide : 2 * S.θ ≤ c * S.F.width) {n} {z : Fin n → Posn} (tiles : Tiling 1 S.ℓ z) : ∃ bad : Set Posn, volume bad ≤ .ofReal S.ε ∧ ∀ j, ∀ ξ ∈ boxAt (z j) S.ℓ, ξ ∉ bad →
      S.w (fun x => Q.drift (3 * S.h) A (ξ + x.1.frob)) ≤ S.ε → S.w (fun x => Q.drift (3 * S.h) A (ξ - x.1.frob)) ≤ S.ε → ∃ J, On (S.F.sites ∪ T) J ∧
        S.Series (frob Θ) (z j) (5 * c') (9 * S.ε) J (fun x => A (ξ + x.1.frob)) fun x => Θ.tr x.1.frob (A (ξ - x.1.frob)) := by
  have long := S.scales.long; have thick := S.scales.thick; have thin := S.scales.pos; have v := S.F.width_pos; have m0 := S.m_pos
  have half := S.scales.small; have two := S.scales.two_le
  obtain ⟨y, rfl⟩ : ∃ y : ℕ → Posn, (fun i : Fin n => y i) = z := Fin.val_injective.surjective_comp_right z
  have grid {j} (h : j < n) : (y j).1 ∈ Icc 0 1 :=
    ⟨tiles.fst_nonneg ⟨j, h⟩, (le_add_of_nonneg_right (sideOf_nonneg _)).trans ((tiles.fst_le ⟨j, h⟩).trans_eq sideOf_one)⟩
  have n1 : n * S.ℓ = 1 := by simpa using tiles.card_mul
  have n2 : n * S.ℓ ≤ 2 := by linarith
  have M : mass (strip 0 1 S.θ) = n * S.ℓ * S.θ := by rw [n1, mass_strip zero_le_one]
  obtain ⟨U, V, mem, on, bdl, u, hV, fills, cost⟩ := a.exists_sections ⟨pos, by linarith⟩ (profile_strip (ξ := 0) (ℓ := 1) thick.le)
    (by rw [M, n1]; positivity) (by grw [M, n2, wide])
  let X (j : ℕ) := U ⊓ (Finset.range j).inf fun i => S.K (y i) S.θ
  have zero : X 0 = U := by simp [X]
  have succ j : X (j + 1) = X j ⊓ S.K (y j) S.θ := by simp only [X, Finset.range_add_one, Finset.inf_insert]; ac_rfl
  have last : X n ≤ U ⊓ S.F.K (strip 0 1 S.θ) := by
    rw [S.F.K_congr (φ := strip 0 1 S.θ) (ψ := ∑ i : Fin n, strip (0 + y i) S.ℓ S.θ) (by profile) (by profile) (tiles.indicator_ae ..),
      S.F.K_sum (fun _ _ => by profile) fun _ _ _ _ n => strip_inf_strip thick.le thick.le (tiles.disjoint 0 n)]
    simp only [zero_add]; exact inf_le_inf_left _ (Finset.le_inf fun i _ => Finset.inf_le (Finset.mem_range.2 i.2))
  have bK ξ : Bdl (S.K ξ S.θ) := S.F.bundle_K (Q.tame_strip thick.le)
  have bX j : Bdl (X j) := by induction j with | zero => rwa [zero] | succ j h => exact succ j ▸ Bdl.inf h (bK _)
  have fX j : S.F.Follows c (X j) A := u.anti inf_le_left (by simp)
  have upper j ξ x : exc (X j ⊔ V x) (S.K ξ S.θ) ≤ (c + c + r) * (S.ℓ * S.θ / S.F.width) := by
    have := jets_le_of_taylor (t := ξ) (e := r) (((fX j).sup (hV x).2).anti (B := A) le_rfl (by simp)) a.toIsFn a.off (Class.bot _) S.ℓ_small thick fun _ _ =>
      a.taylor_le (.const (P := ⊤) trivial) (by positivity) (by simp [a.rk_eq])
    grw [← this, ← jets, jets_eq, pow_unit]; field_simp; rfl
  let e j := S.w fun x => Q.reductionRankModulo x S.δ (X j) (Θ.tr x.1.frob (V x))
  let b₁ (j : ℕ) := (c + c + r) * (S.ℓ * S.θ / S.F.width) - exc (X j) (S.K (y j) S.θ)
  let b₂ (j : ℕ) := S.Λ * (ht (X j) + ht (S.K (y j) S.θ) - ht (X (j + 1)))
  have z₁ j : 0 ≤ b₁ j := sub_nonneg.2 ((excess_mono₃ le_sup_left le_rfl).trans (upper j _ S.w.nonempty.some))
  have z₂ j : 0 ≤ b₂ j := mul_nonneg S.nonneg (sub_nonneg.2 (succ j ▸ ht_inf_le (bX j) (bK _)))
  have z₃ j : e (j + 1) ≤ e j := S.mono fun x _ => Q.reductionRankModulo_mono _ _ (succ j ▸ inf_le_left) le_rfl
  obtain ⟨bad, vol, good⟩ := exists_bad y (b := fun j => b₁ j + b₂ j + (e j - e (j + 1))) (n := n) (e := S.ε) long (mul_pos (pos.trans_le l) m0)
    (fun j => by linarith [z₁ j, z₂ j, z₃ j]) <| by
    let g j := S.Λ * ht (X j) + e j - rk (X j)
    have h₁ : n * S.ℓ * S.θ * (r - 2 * c) / S.F.width ≤ rk U - rk (X n) := by grw [last, fills, Factor.jets, M, n1, bot_sup_eq, pow_unit, excess_eq_rank_sub_rank_inf₂]; field_simp; rfl
    have h₂ : g 0 - g n ≤ 4 * c / S.F.width - n * S.ℓ * S.θ * (r - 2 * c) / S.F.width := by
      have : 0 ≤ e n := S.w.nonneg (by simp)
      simp only [g, e, zero] at this ⊢; linarith [mul_nonneg S.nonneg (ht_nonneg (bX n))]
    grw [Finset.sum_le_sum (g := fun j => g j - g (j + 1) + ((c + c + r) * (S.ℓ * S.θ / S.F.width) + c * S.m)) fun j m => by
      simp only [g, b₁, b₂, excess_eq_rank_sub_rank_inf₂, ← succ]; linarith [(k.small _ (grid (Finset.mem_range.1 m)) _ ⟨thick.le, le_rfl⟩).3],
      Finset.sum_add_distrib, Finset.sum_range_sub', h₂, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Setting.m]
    field_simp; nlinarith [mul_le_mul_of_nonneg_left n2 (show 0 ≤ c * (4 * S.θ + S.h) by positivity)]
  refine ⟨bad, vol, fun ⟨j, lt⟩ ξ near out d₁ d₂ => ?_⟩
  specialize good j lt ξ near out; specialize z₁ j; specialize z₂ j; specialize z₃ j
  have full : b₁ j ≤ c' * S.m := by linarith
  have rank : r ≤ S.jets (y j) (X j) + 9 * S.ε := by
    grw [jets_eq, pow_unit, ← sub_le_comm.1 full, Setting.m]; field_simp; nlinarith
  have bdd := bdd_drift a.toIsFn (h := 3 * S.h) (by positivity)
  refine ⟨_, Class.sup _ (Class.inf _ on (Class.finsetInf _ fun _ _ => On.mono (S.F.on_K _) subset_union_left)) (On.mono (S.F.on_K _) subset_union_left),
    S.series_of_strip (X := X j) (V := V) (a := fun x => c + (c + Q.drift (3 * S.h) A (ξ + x.1.frob))) (b := fun x => c + (c + Q.drift (3 * S.h) A (ξ - x.1.frob)))
    (grid lt).1 ((k.small _ (grid lt) _ ⟨thick.le, le_rfl⟩).mono (by gcongr)) (Class.inf _ mem (Class.finsetInf _ fun _ _ => S.F.K_mem _)) (bX j) (fun x => (hV x).1)
    (fun x => (upper j _ x).trans (sub_le_iff_le_add'.1 full)) (succ j ▸ show b₂ j ≤ _ by linarith) (succ j ▸ show e j - e (j + 1) ≤ _ by linarith)
    (fun x => ⟨a.off _, (a.rk_eq _).trans_le rank, jets_strip_le_add_drift a cont (fX j) (add_mem_boxAt.2 near)⟩)
    (fun x => ⟨Θ.on_tr _ (a.mem _) (a.off _), by simpa [a.mem, a.rk_eq] using rank, ?_⟩) (by fun_prop) (by fun_prop) (by expand_mean; linarith) (by expand_mean; linarith)⟩
  have := jets_strip_le_add_drift a cont (hV x).2 (ξ := ξ - x.1.frob) (t := y j - x.1.frob) (by rwa [sub_mem_boxAt, sub_add_cancel])
  rwa [← S.F.jets_tr (by profile) x.1.frob (hV x).1 (a.mem _), shift_strip, sub_add_cancel] at this

end Setting
end RankTwoForms.Square.Mirror
