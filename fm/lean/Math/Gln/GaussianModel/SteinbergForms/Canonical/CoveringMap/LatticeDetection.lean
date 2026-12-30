import Gln.GaussianModel.SteinbergForms.Canonical.Twins.LatticeFamilyValues
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.FormTransport
import Gln.GaussianModel.SteinbergForms.Variety.Extension
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.FreeSubspace

noncomputable section
namespace SteinbergForms.Canonical.Map
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub PairedFactors
open Cover.Lengths (Reads value)
variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {e : ℝ}

theorem exists_denominator {X Z : K.Sub ι} (h : rk (X ⊓ Z) < e) : ∃ c, ∀ d ≥ 0, ∀ Λ ≤ lat X, len Λ (ball d) ≤ len Λ (ball d ⊔ sub Z) + e * d + c := by
  obtain ⟨t, big⟩ := eventually_atTop.1 (((tendsto_excMod_atTop X Z).eventually_const_le (u := rk X - e) (by rw [excess_eq_rank_sub_rank_inf₂]; linarith)).and (eventually_gt_atTop 0))
  have pos := (big t le_rfl).2; have := rk_nonneg X; have := (rk_nonneg _).trans_lt h
  refine ⟨t * rk X, fun d p Λ l => ?_⟩
  have w : Λ ≲ ball 0 := (l.trans (lat_le_ball _)).within
  have split (Λ : K.Mod ι) (w : Λ ≲ ball 0) : len Λ (ball d) = len Λ (ball d ⊔ sub Z) + len (Λ ⊓ (ball d ⊔ sub Z)) (ball d) := len_eq_of_le_right Λ le_sup_left
  have a := len_mono_left (inf_le_inf_right (ball d ⊔ sub Z) l) (ball d)
  suffices d * rk X ≤ len (lat X) (ball d ⊔ sub Z) + e * d + t * rk X by linarith [split Λ w, split (lat X) (by within), len_lat_ball X p]
  obtain k | k := le_total d t
  · nlinarith [len_nonneg (lat X) (ball d ⊔ sub Z)]
  · have := (big d k).1
    rw [sup_comm, ← mul_excMod _ _ (big d k).2]; nlinarith

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K}

theorem list_of_ranks {U} {A : Y.Pt → K.Sub Unit} {T : K.Sub Unit} {ρ} (a : Fam Y U A) (u : U.Countable) (off : Disjoint Y.sites U) (o : On U T) (mem : ρ ∈ Set.Ioc 0 1)
    (pos : 0 < e) (lt : e < 1) (h : ∀ X ≤ T, ρ * (rk X - e ^ 2) ≤ Y.gauss.mean fun y => exc X (A y)) :
    ∃ c, ∀ d ≥ 0, ∀ Λ ≤ lat T, ρ * (len Λ (ball d) - 3 * e * d - c) ≤ Y.gauss.mean fun y => len Λ (ball d ⊔ sub (A y)) := by
  obtain ⟨pρ, one⟩ := mem
  have pE := Y.rk_frame_pos Filling.Divisor.ample_std
  generalize Filling.Divisor.std n 1 = E at pE
  have lt := sub_pos.2 lt
  have tens (X : K.Sub Unit) (W : K.Sub (Fin (Y.dim E))) : rk (X.tens W) = rk (W ⊓ X.pow _) := by
    rw [show X.tens W = (W ⊓ X.pow _).right Unit by ext; simp [Unique.forall_iff, and_comm]]; simp
  obtain ⟨Z, le, oZ, few, W, sub, ⟨S, oS, count, oW⟩, rank, full⟩ := Cover.Lengths.exists_hall (R := Y.gauss.jets E) (ρ := (1 - e) * ρ * rk (Y.frame E))
    (ε := e * ρ * rk (Y.frame E)) Y.countable u off (Class.HasMap.image (Y.gauss.on_jet E E) (Class.top _)) o (Class.pow _ (a.reads.on u a.on)) (by positivity)
    (by grw [one, sub_le_self 1 pos.le]; simp) (by positivity)
  replace oW : On S W := ⟨S, le_rfl, count, oW⟩
  replace oS := Set.subset_compl_iff_disjoint_left.1 oS
  have small : rk Z ≤ e := by
    have r := Reads.const (Y := Y) (On.compl oZ off)
    have x := few ⊥ (Class.bot _); have y := h Z le
    rw [pow_bot, bot_sup_eq, excess_eq_rank_sub_rank_inf₂, inf_assoc, ← pow_inf, ← tens, ← tens, r.rk_jets, (r.inf a.reads).rk_jets, excess_bot₂] at x
    rw [← r.excess_eq_gauss_mean a.reads, excess_eq_rank_sub_rank_inf₂] at y
    exact le_of_mul_le_mul_left (by linear_combination x + rk (Y.frame E) * y) (show 0 < e * ρ * rk (Y.frame E) by positivity)
  obtain ⟨c, bound⟩ := exists_denominator (X := T.tens W) (Z := (value Y A).left _) (e := 2 * e * ρ * rk (Y.frame E)) (by
    rw [show T.tens W ⊓ (value Y A).left _ = (T ⊓ value Y A).tens W by ext; simp [forall_and]; tauto, tens, pow_inf, ← inf_assoc]
    rw [excess_of_ge₂ le, excess_eq_rank_sub_rank_inf₂, rk_inf_pow (On.indep oW o oS.symm), rank] at full
    linear_combination full + (1 - e) * ρ * rk (Y.frame E) * small + mul_pos (mul_pos (mul_pos pos pos) pρ) pE)
  refine ⟨max c 0 / (ρ * rk (Y.frame E)), fun d p Λ l => ?_⟩
  obtain rfl | p := p.eq_or_lt
  · rw [len_of_le (l.trans (lat_le_ball _))]
    exact (mul_nonpos_of_nonneg_of_nonpos pρ.le (by simp; positivity)).trans (by simp [len_of_le (le_sup_of_le_left (l.trans (lat_le_ball _)))])
  wlog lies : Lies (Y.sites ∪ S)ᶜ Λ generalizing Λ with H
  · obtain ⟨R, r, lies⟩ := exists_lies Λ
    obtain ⟨g, fix, k⟩ := exists_copy u (r.mono (Set.sdiff_subset (t := U))) (Y.countable.union count) Set.disjoint_sdiff_right
    have same {X} (o : On U X) : len (move g Λ) (ball d ⊔ ValuedField.sub X) = len Λ (ball d ⊔ ValuedField.sub X) := by
      simpa [On.fixed o fix] using len_move g Λ (ball d ⊔ ValuedField.sub X)
    have := H (move g Λ) (by simpa [On.fixed o fix] using (move g).mono l) (Lies.mono (Lies.image lies g) (by
      rintro _ ⟨x, m, rfl⟩
      by_cases l : x ∈ U
      · rw [fix x l]; exact (off.symm.union_right oS).notMem_of_mem_left l
      · exact k.notMem_of_mem_right ⟨x, ⟨m, l⟩, rfl⟩))
    simpa only [same (a.on _), show len (move g Λ) (ball d) = _ by simpa using same (Class.bot _)] using this
  have int := l.trans (lat_le_ball _)
  have into : Λ.tens (ValuedField.sub W) ≤ lat (T.tens W) := le_inf (by grw [l, lat_le_sub]; simp [Lin.Sub.tens]) (inf_le_left.trans (by grw [int]; simp))
  have x := (Weighs.const (Lies.mono lies (by simp))).dep_le a.reads.weighs p E (S := Λ.tens (ValuedField.sub W)) (inf_le_right.trans (by gcongr)) inf_le_left
  simp only [dep_eq int, dep_eq (into.trans (lat_le_ball _))] at x
  have y := bound d p.le _ into
  have z : len Λ (ball d) ≤ d := (len_mono_left int _).trans (by simpa using (len_lat_ball (⊤ : K.Sub Unit) p.le).le)
  have := Lies.mono lies (Set.compl_subset_compl.2 Set.subset_union_right)
  rw [show ValuedField.sub ((value Y A).left (Fin (Y.dim E))) = (ValuedField.sub (value Y A)).left _ by simp,
    show len (Λ.tens (ValuedField.sub W)) (ball d) = len Λ (ball d) * rk W by simpa using ValuedField.Hall.len_tens (G := W) Λ (ball d), rank] at y
  refine le_of_mul_le_mul_left ?_ pE
  linear_combination x + y + e * ρ * rk (Y.frame E) * z + le_max_left c 0 - div_mul_cancel₀ (max c 0) (mul_pos pρ pE).ne'

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var) {T : Frame Ω G P}
omit [SteinbergRankThree.Datum]

theorem eventually_thin_lt_excess (m : T ∈ v.frames) (p : 0 < e) : ∀ᶠ β in G.thin, ∀ X ≤ T.space, v.const X → β.area / G.vol T.width * (rk X - e) < exc X (T.K v.pt β) := by
  have pv := G.vol_pos T.width_pos; have pu := T.unit_pos
  obtain ⟨δ, q, small⟩ := (ContinuousAt.eventually_lt (x₀ := 0) (f := fun δ => δ / G.vol T.width + (G.vol T.width + δ) * δ * T.unit) (by fun_prop)
    (continuousAt_const (y := e)) (by simpa)).exists_gt
  filter_upwards [Twigs.bounds_bot v m q (lt_add_of_pos_right _ q), Cell.thin_ne_zero] with β b z X l c
  replace b := b X c (by simpa)
  have pa := Cell.area_pos.2 z
  rw [excess_bot₂] at b
  refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ (G.vol T.width + δ) / β.area by positivity)
  have : δ / G.vol T.width * (rk X - e) ≤ δ / G.vol T.width := mul_le_of_le_one_right (by positivity) (by linarith [rk_le_one X])
  linear_combination (norm := (field_simp; ring_nf; rfl)) b + small + this

def Dominates {Q : Type} (j : PartialFieldEmb v.const K) (w : Weight Q) (val : Q → ∀ ⦃ι : Type⦄ [Finite ι], Ω.Sub ι → K.Sub ι) : Prop :=
  ∀ {N : Lin} [Tensor N] [Complete N] (a : SitedFieldEmbedding K N) (b : PartialFieldEmb v.field N), (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, v.const X → b X = a (j X)) →
    ∀ {ι : Type} [Finite ι] (A : Ω.Sub ι), v.field A → ∀ C, exc (a C) (b A) ≤ w fun y => exc C (val y A)

variable {v} in
theorem Dominates.thin {Q : Type} {j : PartialFieldEmb v.const K} {w : Weight Q} {val} (h : Dominates v j w val) (m : T ∈ v.frames) (p : 0 < e) :
    ∀ᶠ β in G.thin, ∀ X ≤ j T.space, β.area / G.vol T.width * (rk X - e) ≤ w fun y => exc X (val y (T.K v.pt β)) := by
  obtain ⟨N, _, _, _, _, _, S', a, u, f, -, -, const, -, -, eq⟩ := v.toGround.exists_baseChange j
  filter_upwards [eventually_thin_lt_excess u (f.mem m) p] with β k X l
  refine le_trans ?_ (h a (SteinbergForms.Sections.onField f) (fun c => (SteinbergForms.Sections.onField_const f c).trans (eq c)) _ (v.field_K m β) X)
  simpa [f.width_eq m, SteinbergForms.Sections.onField_K f m] using (k (a X) (by simpa [← f.map_space m, eq (v.const_space m)]) (const ▸ a.range_self X)).le

end
end SteinbergForms.Canonical.Map
