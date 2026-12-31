import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.GenericFibre
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Rays

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology FormsAsCovers.Powers
open Grand.Volume (Exact Rep)
open Grand.Variety (ev od tens excess ideal Consts Serves)
open Submodule (span)
open QuaternionForms (Rk)
open scoped Pointwise Grand.Volume ENNReal

theorem excess_le_of_hulls {K F : Type} [OpField K] [OpField F] [Consts K F] {A B : Set F} {μ C θ δ : ℝ} (sub : B ⊆ A) (fin : A.Finite) (pμ : 0 < μ) (pC : 0 < C)
    (near : excess K (C * μ) A ∅ < excess K (C * μ) B ∅ + θ) (few : excess K (C * μ) A ∅ < δ) : excess K μ A B ≤ C * θ + δ := by
  obtain ⟨y, r, p, l, lt⟩ := Variety.exists_of_excess_lt (lt_min near few)
  rw [Submodule.span_empty, bot_sup_eq, ← sup_of_le_right (Submodule.span_mono (R := Kᵐᵒᵖ) sub), Rk.sup_left,
    ← Rk.ofReal_real (QuaternionForms.Rk_ne_top (Submodule.fg_span (fin.subset sub)) _), ← Rk.ofReal_real (QuaternionForms.Rk_ne_top (Submodule.fg_span fin) _)] at l
  replace l := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (ENNReal.ofReal_add_le.trans l)
  have a := Variety.excess_le (K := K) (Λ := C * μ) (S := B) (T := ∅) (y := y) (div_nonneg (Rk.real_nonneg (span Kᵐᵒᵖ B) (ideal K y)) (mul_pos pC pμ).le)
    (by rw [mul_div_cancel₀ _ (by positivity), Rk.ofReal_real (QuaternionForms.Rk_ne_top (Submodule.fg_span (fin.subset sub)) _)]; simp)
  obtain ⟨b, c⟩ := lt_min_iff.1 lt
  refine (Variety.excess_le (y := y) (div_nonneg (Rk.real_nonneg (span Kᵐᵒᵖ A) (span Kᵐᵒᵖ B ⊔ ideal K y)) pμ.le)
    (by rw [mul_div_cancel₀ _ pμ.ne', Rk.ofReal_real (QuaternionForms.Rk_ne_top (Submodule.fg_span fin) _)])).trans (add_le_add ((div_le_iff₀ pμ).2 ?_) (by linarith))
  linarith [(le_div_iff₀ (mul_pos pC pμ)).1 (show r - θ ≤ Rk.real (span Kᵐᵒᵖ B) (ideal K y) / (C * μ) by linarith)]

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {φ : Flow k} {𝓕 : Factor} (𝓚 : Compositum (fun _ : Unit => 𝓕) φ) {ε : ℝ}
local notation "K" => Op k.lin

omit [Complete Ω] [Products Ω] [Exact k] in
theorem over_const {F : Lin} [Tensor F] {k₀ : SubField F} {σ : SitedFieldEmbedding F Ω} (c : ∀ {ι : Type} [Finite ι] {A : F.Sub ι}, k₀ A → k (σ A)) {Q : Sys F} (h : Q.Over k₀ k₀) :
    (sysMap σ Q).Over k k := by
  obtain ⟨N, A, rfl⟩ := Q.exists_rep
  obtain ⟨a, b, p⟩ := Sys.over_sys.1 h
  rw [sysMap_sys]; exact Sys.over_sys.2 ⟨c a, by simpa using c b, p.trans_eq (σ.toEmb.excess_hom_eq ..).symm⟩

theorem rep_tens {X Y : Sys Ω} {A B} (a : Rep k X A) (b : Rep k Y B) : ∃ C, Rep k (X * Y) C ∧ ↑C = tens (A : Set (Op Ω)) B := by
  obtain ⟨g, e⟩ := Variety.exists_move_on TestsBoundedBy.even A.countable_toSet
  obtain ⟨h, o⟩ := Variety.exists_move_on TestsBoundedBy.odd B.countable_toSet
  refine ⟨_, (a.copy g).mul (b.copy h) (Finset.forall_mem_image.2 fun x m => Finset.forall_mem_image.2 fun y k => e x m ▸ o y k ▸ Variety.evenEmbedding_apart_oddEmbedding x y), ?_⟩
  rw [Finset.coe_mul, Finset.coe_smul_finset, Finset.coe_smul_finset]; exact (congrArg₂ (· * ·) (Set.image_congr e) (Set.image_congr o)).symm

variable (𝓕) in
def IsSmall (ε : ℝ) (S : Finset (Op 𝓕.F)) : Prop := 1 ∈ S ∧ ∃ Y Q : Sys 𝓕.F, (Y.Over 𝓕.k ⊤ ∧ Q.Over 𝓕.k 𝓕.k ∧ Rep 𝓕.k (Y * Q) S) ∧ 𝓕.H.tilt Y 1 ≤ ε

theorem exists_invariant (pos : 0 < ε) : ∃ η > 0, ∀ A, 𝓚.smallness.TinySet η A → ∃ S, IsSmall 𝓕 ε S ∧ ∃ μ > 0, letI B := 𝓚.op () '' S
    1 - ε ≤ excess K μ B ∅ ∧ excess K μ (tens A B) (od '' B) < ε := by
  have rich := Exact.rich k
  obtain ⟨T, pT, e, C, pC, ray⟩ := hasRays (fun _ : Unit => 𝓕) (ε / 4) (by positivity) (ε / 8) (by positivity) 1
  obtain ⟨θ, pθ, small⟩ := exists_pos_mul_lt (half_pos pos) (3 * C + 2)
  obtain ⟨m, long⟩ := exists_lt_nsmul pθ (ε / 4)
  have powers (m : ℕ) : ∀ δ > (0 : ℝ), ∀ᶠ η in 𝓝 0, ∀ N : Sys 𝓕.F, N.Over 𝓕.k ⊤ → 𝓕.H.tilt N 1 ≤ η → 𝓕.H.tilt (N ^ m) 1 ≤ δ := by
    induction m with
    | zero => exact fun δ p => .of_forall fun _ N _ _ => pow_zero N ▸ (Sizes.tilt_one _ zero_le_one).trans_le p.le
    | succ m h =>
      exact fun δ p => ((h (δ / 3) (by positivity)).and (eventually_le_nhds (show 0 < δ / 3 by positivity))).mono fun η h N o l =>
        pow_succ N m ▸ (Sizes.tilt_mul_le_two _ (o.pow m) o zero_le_one).trans (by linarith [h.1 N o l, h.2])
  obtain ⟨η, pη, lη, top, all⟩ := ((eventually_le_nhds pθ).and ((powers m (max 1 T)⁻¹ (by positivity)).and
    ((Set.finite_Iio m).eventually_all.2 fun i _ => powers i (ε / 4) (by positivity)))).exists_gt
  refine ⟨η, pη, fun A ⟨X, A', rep, one, sub, oX, N, n, covers⟩ => ?_⟩
  have oN (j) := (n j).1
  obtain ⟨μ, big, L, V, oV, triv, lo, size, hi⟩ := ray 𝓚 rich (N ^ m) fun j => ⟨(oN j).pow m, by
    grw [Pi.pow_apply, Sizes.tilt_le_max _ _ pT.le, top _ (oN j) (n j).2]; exact le_of_eq (by simp [max_comm, (lt_max_of_lt_left pT).ne'])⟩
  replace lo := 𝓚.le_hull_ray rich oV triv (by positivity) lo
  generalize ∏ l ∈ Finset.range L, V l ^ 2 ^ l = R at *
  have oR (j) := (size j).over
  have o (i : ℕ) (j) : ((N ^ i * R) j).Over 𝓕.k ⊤ := ((oN j).pow i).mul (oR j)
  have mono {Λ} (p : 0 ≤ Λ) : Monotone fun i : ℕ => (𝓚.prod (N ^ i * R)).hull k Λ := monotone_nat_of_le_succ fun i => by
    rw [pow_succ', mul_assoc, map_mul _ N]; exact hull_le_mul_left rich (𝓚.over_prod (o i)) (𝓚.over_prod oN) p
  have pΛ : 0 < C * μ := by positivity
  obtain ⟨i, lt, flat⟩ : ∃ i ∈ Finset.range m, (𝓚.prod (N ^ (i + 1) * R)).hull k (C * μ) - (𝓚.prod (N ^ i * R)).hull k (C * μ) < θ * (C * μ) :=
    Finset.exists_lt_of_sum_lt <| by
      rw [Finset.sum_range_sub fun i => (𝓚.prod (N ^ i * R)).hull k (C * μ), Finset.sum_const, Finset.card_range, ← smul_mul_assoc]
      exact ((sub_le_self _ (Sys.hull_nonneg pΛ.le)).trans hi).trans_lt (by gcongr)
  rw [Finset.mem_range] at lt
  obtain ⟨Q, S, const, row, mem⟩ := Volume.exists_rep (o i ())
  have row' := rep_emb (𝓚.const ()) row
  have mem' : 1 ∈ S.image (OpHom.ofFEmb (𝓚.emb ())) := Finset.mem_image.2 ⟨1, mem, map_one _⟩
  have self (N) : 𝓚.prod N = sysMap (𝓚.emb ()) (N ()) := by simp [Compositum.prod_apply]
  rw [map_mul, ← self] at row'
  have eq {Y B Λ} (oY : Y.Over k ⊤) (r : Rep k (Y * sysMap (𝓚.emb ()) Q) B) (m : 1 ∈ B) (p : 0 < Λ) : excess K Λ (B : Set (Op Ω)) ∅ = Y.hull k Λ / Λ :=
    (r.tail_eq p).trans (by rw [Volume.tail_one m, one_mul, Sys.hull_mul_const rich oY.source (over_const (𝓚.const ()) const) p.le])
  have a {Λ} := eq (Λ := Λ) (𝓚.over_prod (o i)) row' mem'
  obtain ⟨B, both, coe⟩ := rep_tens rep row'
  have b := eq (oX.mul (𝓚.over_prod (o i))) (by rwa [mul_assoc X]) (coe.ge ⟨_, ⟨1, one, map_one _⟩, _, ⟨1, mem', map_one _⟩, one_mul _⟩) pΛ
  simp only [coe, Finset.coe_image] at a b
  have cov := covers _ (𝓚.over_prod (o i)) _ pΛ.le
  rw [← map_mul, ← mul_assoc N, ← pow_succ'] at cov
  have fin := S.finite_toSet.image (𝓚.op ())
  refine ⟨S, ⟨mem, _, Q, ⟨o i (), const, row⟩, ?_⟩, μ, by positivity, ?_, ((Variety.excess_mono le_rfl (Set.mul_subset_mul_right (Set.image_mono sub)) le_rfl).trans
    (excess_le_of_hulls (C := C) (θ := 3 * θ) (δ := ε / 4 + 2 * θ) (Set.subset_mul_right _ ⟨1, one, map_one _⟩) ((A'.finite_toSet.image _).mul (fin.image _)) (by positivity) pC
      (b.trans_lt ?_) (b.trans_lt ?_))).trans_lt (by linarith)⟩
  · exact (Sizes.tilt_mul_le_two _ ((oN ()).pow i) (oR ()) zero_le_one).trans (by linarith [all i lt _ (oN ()) (n ()).2, (size ()).le zero_le_one])
  · refine le_trans ((le_div_iff₀ (by positivity)).2 (le_trans ?_ (lo.trans (by simpa using mono (Λ := μ) (by positivity) i.zero_le)))) (a (by positivity)).ge
    gcongr; linarith
  · rw [← Set.image_empty (od (F := Op Ω)), Variety.excess_image_oddEmbedding fin Set.finite_empty]
    refine lt_of_lt_of_eq ((div_lt_iff₀ pΛ).2 ?_) (congrArg (· + _) (a pΛ).symm)
    rw [add_mul, div_mul_cancel₀ _ pΛ.ne']; nlinarith
  · exact (div_lt_iff₀ pΛ).2 (by nlinarith [mono pΛ.le (Nat.succ_le_of_lt lt)])

theorem exists_precision {K' F : Type} [OpField K'] [OpField F] [Consts K' F] [Serves K' F] (pos : 0 < ε) : ∀ᶠ θ in 𝓝 0, ∀ {N A B : Set F} {Λ : ℝ}, N.Finite → A.Finite →
    B.Finite → 0 < Λ → excess K' Λ (tens N A) (od '' B) < θ → 1 - θ ≤ excess K' Λ A ∅ → ∃ σ ∈ span K'ᵐᵒᵖ (A ∪ 1), IsUnit σ ∧ ∃ (g : Laurent.Sym) (y : F), ‖y‖ ≤ ε ∧
      ∀ s ∈ N, ev s * od σ ∈ span K'ᵐᵒᵖ ((g • ·) '' B) ⊔ ideal K' y := by
  obtain ⟨m, l⟩ := exists_nat_one_div_lt pos
  have : ∀ᶠ θ : ℝ in 𝓝 0, (m + 3) * θ + (m + 1 : ℝ)⁻¹ < ε := (Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa using l)
  refine this.mono fun θ l N A B Λ n a b p near rich => ?_
  obtain ⟨σ, i, u, g, y, le, h⟩ := Variety.exists_unit_denominator n a b p near m.succ_pos
  exact ⟨σ, i, u, g, y, by push_cast at le; linarith, h⟩

theorem exists_fraction (pos : 0 < ε) : ∃ η > 0, ∀ A, 𝓚.smallness.TinySet η A → ∃ S, IsSmall 𝓕 ε S ∧ ∃ σ ∈ span Kᵐᵒᵖ (𝓚.op () '' S), IsUnit σ ∧
    ∃ (g : Laurent.Sym) (y : Op Ω), ‖y‖ ≤ ε ∧ ∀ a ∈ A, ev a * od σ ∈ span Kᵐᵒᵖ ((g • ·) '' (𝓚.op () '' S)) ⊔ ideal K y := by
  obtain ⟨θ, p, l, frac⟩ := ((eventually_le_nhds pos).and (exists_precision (K' := K) (F := Op Ω) pos)).exists_gt
  refine (exists_invariant 𝓚 p).imp fun η => .imp_right fun h A tiny => ?_
  obtain ⟨S, ⟨one, Y, Q, r, small⟩, μ, p, rich, near⟩ := h A tiny
  have fin := S.finite_toSet.image (𝓚.op ())
  have := frac tiny.finite fin fin p near rich
  rw [Set.union_eq_left (s := 𝓚.op () '' S) |>.2 (Set.one_subset.2 ⟨1, one, map_one _⟩)] at this
  exact ⟨S, ⟨one, Y, Q, r, small.trans l⟩, this⟩

end FormsAsCovers.Summit.Robustness.Bridge
