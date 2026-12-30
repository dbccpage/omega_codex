import Gln.GaussianModel.SteinbergForms.Frames.RationalField
import Gln.GaussianModel.SteinbergForms.Frames.FrameInclusion
import Gln.GaussianModel.SteinbergForms.Variety.Entropy
import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.Images
import Gln.GaussianModel.MaassForms.Variety.Hull.Map

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

theorem exc_le_mul_rk_of_nearIso {Ω : Lin} [Tensor Ω] {k : SubField Ω} {δ : ℝ} {N A K : Ω.Sub Unit} (h : NearIso k δ N (fun _ : Unit => A) ⊤ fun _ => K)
    (l : A ≤ N) : exc N A ≤ (exc ⊤ K + δ) * rk N := by
  obtain ⟨S, c, n, a, k⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on K)))
  obtain ⟨Q, Q', Θ, -, -, -, o, o', z, -, iso, d⟩ := h S c
  have e : rk Q' = rk N * rk Q := by simpa [(On.indep_compl n o).rk_inf, eq_comm] using iso.rk_sub
  replace d := (abs_le.1 ((abs_rk_sub_le ..).trans (d ()))).1
  rw [iso.rk_relImage, inf_eq_left.2 (inf_le_inf_right Q l), excess_bot₂, rk_bot, (On.indep_compl n o).rk_inf, (On.indep_compl a o).rk_inf,
    (On.indep_compl k o').rk_inf, e] at d
  rw [excess_of_ge₂ l, show exc ⊤ K = 1 - rk K by simp [excess_of_ge₂]]
  exact le_of_mul_le_mul_right (by linarith) ((rk_nonneg Q).lt_of_ne' (mt rk_eq_zero.1 z))

namespace Functions.Realisation
open SteinbergRankThree.Fractions Variety.Var

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} (ρ : 𝓕.Realisation) {ι : Type} [Finite ι]

abbrev rational : SubField ρ.Ω := (ρ.emb.comp 𝓕.const).range

theorem rational_le : ρ.rational ≤ ρ.v.const := (SitedFieldEmbedding.range_le _).2 fun _ _ => ρ.const_mem

theorem rational_le_range : ρ.rational ≤ ρ.emb.range := (SitedFieldEmbedding.range_le _).2 fun _ _ _ => ⟨_, trivial, rfl⟩

theorem range_le : ρ.emb.range ≤ ρ.v.field := (SitedFieldEmbedding.range_le _).2 fun _ _ => ρ.mem

theorem le_exc_add_of_forall_rational_for_cost {N A : Fn.Sub ι} {K : ρ.Ω.Sub ι} {Λ V : ℝ} {U : Set Site} (p : 0 ≤ Λ)
    (low : ∀ X, ρ.rational X → On U X → V ≤ exc (ρ.emb N) X + Λ * exc X (ρ.emb A)) (k : ρ.v.const K) (o : On U K) :
    V ≤ exc (ρ.emb N) K + Λ * exc K (ρ.emb A) := by
  refine SteinbergRankThree.Entropy.le_excess_add_mul_excess_of_imitations_for_cost ρ.rational_le p (fun s c ε e => ?_) low k o
  obtain ⟨N', n', -⟩ := ρ.v.exists_values (ρ.mem N) (on_univ _)
  obtain ⟨A', a', -⟩ := ρ.v.exists_values (ρ.mem A) (on_univ _)
  obtain ⟨x, ⟨C, d⟩, h⟩ := ((ρ.values (X := N.prod A) (by simpa using n'.prod a') (ε / 2 / (1 + Λ)) (by positivity)).and_eventually
    (s.eventually_all.2 fun X m => Metric.tendsto_nhds.1 ((ρ.v.tendsto_excess₂ n' (ρ.v.values_const (c X m))).add
      ((ρ.v.tendsto_excess₂ (ρ.v.values_const (c X m)) a').const_mul Λ)) _ (half_pos e))).exists
  have r : ρ.rational (ρ.emb (𝓕.const C)) := ⟨C, trivial, rfl⟩
  generalize ρ.emb (𝓕.const C) = C at d r
  refine ⟨C.map .fst, C.map .snd, Class.map _ r, Class.map _ r, fun X m => (dist_triangle ..).trans
    ((add_le_add (?_ : _ ≤ ε / 2) (h X m).le).trans (by simp))⟩
  have u : dist (N' x) (C.map .fst) ≤ dist ((N' x).prod (A' x)) C := by simpa using dist_map_le .fst ((N' x).prod (A' x)) C
  have w : dist (A' x) (C.map .snd) ≤ dist ((N' x).prod (A' x)) C := by simpa using dist_map_le .snd ((N' x).prod (A' x)) C
  rw [le_div_iff₀ (by positivity)] at d
  rw [Real.dist_eq, abs_le]
  constructor
  · linear_combination d + u + excess_triangle₄ (N' x) (C.map .fst) X + excess_le_dist₂ (N' x) (C.map .fst) +
      Λ * (w + excess_triangle₄ X (C.map .snd) (A' x) + excess_le_dist₂ (C.map .snd) (A' x) + dist_comm (C.map .snd) (A' x))
  · linear_combination d + u + excess_triangle₄ (C.map .fst) (N' x) X + excess_le_dist₂ (C.map .fst) (N' x) + dist_comm (C.map .fst) (N' x) +
      Λ * (w + excess_triangle₄ X (A' x) (C.map .snd) + excess_le_dist₂ (A' x) (C.map .snd))

theorem rawHull_rational {N A : ρ.Ω.Sub ι} {Λ : ℝ} (n : ρ.emb.range N) (a : ρ.emb.range A) (p : 0 ≤ Λ) :
    rawHull ρ.v.const Λ N A = rawHull ρ.rational Λ N A := by
  obtain ⟨N, -, rfl⟩ := n; obtain ⟨A, -, rfl⟩ := a
  exact (unnormalisedHull_anti_const p ρ.rational_le).antisymm (le_rawHull fun K k => ρ.le_exc_add_of_forall_rational_for_cost p (fun _ x _ => rawHull_le p x) k (on_univ K))

theorem noEntropy_rational {A : ρ.Ω.Sub Unit} (a : ρ.emb.range A) : SteinbergRankThree.NoEntropy ρ.rational A := by
  have same {N A} (n : ρ.emb.range N) (a : ρ.emb.range A) (m : ℕ) {Λ} (p : 0 ≤ Λ) : (sys N A ^ m).hull ρ.v.const Λ = (sys N A ^ m).hull ρ.rational Λ := by
    obtain ⟨n, a, -⟩ := of_sys_pow (fun g _ => ρ.emb.range.perm_mem g) n a (sys N A ^ m).sys_source
    rw [Sys.hull, ρ.rawHull_rational n a p, Sys.hull]
  have h := ρ.v.noEntropy (ρ.range_le a)
  exact ⟨fun p => (h.direct p).congr fun m => by rw [same (Class.top _) a m (by positivity)],
    fun p => (h.opposite p).congr fun m => same a (Class.bot _) m (by positivity)⟩

theorem keepsHulls (φ : Φ) : KeepsHulls ρ.rational ρ.v.const (ρ.emb.transfer (ρ.emb.comp (𝓕.act φ))) := by
  have e {ι : Type} [Finite ι] (X : Fn.Sub ι) : ρ.emb.transfer (ρ.emb.comp (𝓕.act φ)) (ρ.emb X) = ρ.emb (𝓕.act φ X) := ρ.emb.transfer_apply _
  generalize ρ.emb.transfer (ρ.emb.comp (𝓕.act φ)) = σ at e
  have c {ι : Type} [Finite ι] {X : ρ.Ω.Sub ι} (c : ρ.rational X) : ρ.rational (σ X) := by
    obtain ⟨X, -, rfl⟩ := c; exact ⟨𝓕.base φ X, trivial, ((e _).trans (by simp)).symm⟩
  refine ⟨fun _ _ _ x => ρ.rational_le (c x), fun {A l} a p => ?_⟩
  have m : ρ.emb.range (σ A) := by obtain ⟨A, -, rfl⟩ := a; exact ⟨_, trivial, (e A).symm⟩
  rw [ρ.rawHull_rational m (Class.bot _) p, ← unnormalisedHull_emb (k' := ρ.rational) σ ρ.rational_le_range (fun K => ?_) a (Class.bot _), PHom.map_bot]
  refine ⟨?_, fun ⟨_, x, e⟩ => e ▸ c x⟩
  rintro ⟨K, -, rfl⟩
  exact ⟨ρ.emb (𝓕.const (𝓕.base φ⁻¹ K)), ⟨_, trivial, rfl⟩, (e _).trans (by simp)⟩

theorem exists_fraction [IsRich E] {w : Width} {ψ : Cell G} {ε : ℝ} (w0 : w.Pos) (z : ψ ≠ 0) (small : ψ.supp ⊆ ρ.S.nhd)
    (wide : ρ.S.bound • ψ.peak ≤ w) (p : 0 < ε) :
    ∃ B : Fn.Sub Unit, ∀ t : Width, t.Pos → ρ.v.Has ε (t * w) (t • ψ) (sys ⊤ (ρ.emb (𝓕.act (𝓕.flow t) B))) := by
  have area := Cell.area_pos.2 z; have vol := G.vol_pos w0
  obtain ⟨x, x0, ex⟩ : ∃ x > 0, ψ.area = 2 * x * G.vol w := ⟨ψ.area / (2 * G.vol w), by positivity, by field_simp⟩
  obtain ⟨δ, δ0, δx, δε⟩ : ∃ δ > 0, δ ≤ x ∧ δ ≤ ε * x / 2 := ⟨min x (ε * x / 2), by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨ι, _, B, h⟩ := ρ.generates w0 small wide δ δ0
  have i : 𝓕.const.range.image ρ.emb = (ρ.emb.comp 𝓕.const).range := by ext; simp
  obtain ⟨_, ⟨A, -, rfl⟩, lt, into⟩ := SteinbergRankThree.Fractions.exists_fraction (C := ρ.emb.range.toClass) (B := ρ.emb B) (SitedFieldEmbedding.rich_range _) ρ.rational_le_range
    (i ▸ 𝓕.swaps.image ρ.emb) (fun g _ => ρ.emb.range.perm_mem g) ρ.rational_le_range le_rfl (fun _ => ρ.noEntropy_rational) ⟨B, trivial, rfl⟩ x0 (half_pos p)
  refine ⟨A, fun t t0 => ?_⟩
  obtain ⟨T, m, width, X, c, iso⟩ := h t t0
  replace into := into _ _ ρ.v.rich (ρ.keepsHulls (𝓕.flow t)) X c
  have e {ι : Type} [Finite ι] (X : Fn.Sub ι) : ρ.emb.transfer (ρ.emb.comp (𝓕.act (𝓕.flow t))) (ρ.emb X) = ρ.emb (𝓕.act (𝓕.flow t) X) :=
    ρ.emb.transfer_apply _
  erw [e, e] at into
  have f : ρ.S.Fits T (t • ψ) := ⟨ρ.v.subset m, (Cell.supp_scale_subset ..).trans small, by
    rw [Cell.peak_scale t0, width, ← mul_smul_comm]; exact mul_le_mul_of_nonneg_left wide t0.le⟩
  have n : 0 < rk T.space := T.rk_space ▸ mul_pos T.unit_pos (G.vol_pos T.width_pos)
  have rank : exc T.space (T.K ρ.v.pt (t • ψ)) = 2 * x * rk T.space := by
    rw [ρ.S.exc_K f, Cell.area_scale t0, T.rk_space, width, ex, G.vol_mul]; ring
  have big : x ≤ exc ⊤ (X.relImage (ρ.emb (𝓕.act (𝓕.flow t) B))) := by
    linarith [le_of_mul_le_mul_right (rank.ge.trans (exc_le_mul_rk_of_nearIso iso (by simp))) n]
  have first := into_of_nearIso (ε := ε / 4) ρ.v.rich iso () (by simp) le_top (x0.lt.trans_le big) (by
    rw [rank]; linarith [mul_le_mul_of_nonneg_right δε n.le])
  exact width ▸ has_of_into m f (Cell.area_pos.1 (by rw [Cell.area_scale t0]; exact mul_pos (G.vol_pos t0) area))
    (Sys.over_sys.2 ⟨Class.top _, ρ.mem _, by simpa [excess_of_ge₂] using lt⟩) fun η l => (first.trans (into big)).mono (by linarith)

end Functions.Realisation
end SteinbergForms
