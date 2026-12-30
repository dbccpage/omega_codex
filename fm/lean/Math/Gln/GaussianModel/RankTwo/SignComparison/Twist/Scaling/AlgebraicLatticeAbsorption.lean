import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Main
import Gln.GaussianModel.RankTwo.SignComparison.Twist.NearLegPoints
import Gln.GaussianModel.RankTwo.Descent.Frames.GenericSurface
import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.Basic

namespace RankTwoForms.Same.Twist.Scale
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Heights Heights.ExactFrameFilter

variable {Ω : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω} {s : Leg} {ε : ℝ}

theorem exists_covers {Ω' : Lin} [Tensor Ω'] [GaussianFoundations.Complete Ω'] {V : Variety Ω (Fin 2)} {V' : Variety Ω' (Fin 2)} (e : Change V V') {Z : Sys Ω'}
    (o : Z.Over V'.const V'.field) (e0 : 0 < ε) : ∃ P : Sys Ω, P.Over V.const V.field ∧ Sys.Covers V'.const ε (e.sys P) Z := by
  obtain ⟨δ, d, h⟩ := exists_embeds_small (half_pos e0)
  obtain ⟨z, p, t⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => (V'.height i).eventually_tilt_lt Z d)).exists
  have := V.pads_neBot p
  obtain ⟨P, v, m⟩ := ((V.pads_over z).and ((e.tendsto_pads p).eventually (h V' p o fun i => (t i).le))).exists
  exact ⟨_, v.1, (m.covers V'.rich o (e.over_sys v.1)).mono (by linarith)⟩

section
variable {K : Lin} [Tensor K] [ValuedField K] {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {𝓢 : Component.Surface K Q.P} {Y : Samp K Q.P} {A : (Fun K).Sub Unit}
  {N : K.Sub Unit} {B : Q.P → K.Sub Unit} {T U : Set Site} (F : 𝓢.Fits Q)
include F

theorem eventually_pad (y : IsAlg 𝓢 Y) : ∀ ξ > 0, ∃ C, ∀ a ≥ C, ∀ b ≥ C,
    ∀ᶠ X in pads 𝓢 ![b, a], (Y * X.1).hull (𝓢.w + 𝓢.g) (a * b / ξ * X.2) ≤ (1 + ξ) * (a * b) * (X.2 * 𝓢.w (Y * X.1).rank) := fun ξ p => by
  obtain ⟨η, (q : 0 < η), s⟩ := (eventually_mem_nhdsWithin.and (small (fun η => (1 + η) ^ 2 + η * (4 / ξ) + η) (1 + ξ))).exists
  obtain ⟨Z, z, rZ, l⟩ := y.exists_evaluates F
  obtain ⟨P, o, covers⟩ := exists_covers (S.toMap f) ((over_iff_fnField ..).2 z) q
  obtain ⟨M, m, -⟩ := F.generic.exists_isLattice (over_sysOver S f o)
  obtain ⟨C, c, r⟩ := exists_raises o q
  rw [toMap_eq_sysOver, Surf.const_eq] at covers
  refine ⟨C / η, fun a ha b hb => ?_⟩
  have a0 := (div_pos c q).trans_le ha; have b0 := (div_pos c q).trans_le hb
  rw [ge_iff_le, div_le_iff₀ q] at ha hb
  have k : S.hull _ _ _ ≤ S.hull _ _ _ + _ := r.hull (y := ![b, a]) (y' := ![b + b * η, a + a * η]) (Λ := 2 * (a * b / ξ)) .one (by simp [a0, b0, ha, hb]) (by positivity)
  grw [mul_one, S.hull_one (by simp; constructor <;> positivity) (by positivity), min_le_left] at k
  filter_upwards [eventually_hull_mul F (a := ![b, a]) (Λ := 2 * (a * b / ξ)) (ε := η * (a * b)) (by simp [a0, b0]) (by positivity) (by positivity) o (.inl rfl),
    eventually_pos] with X h ⟨x, _⟩
  obtain ⟨W, w, rW, e⟩ := x.exists_evaluates F
  replace e := e.isLattice.of_le ae_left
  have := w.pos; have := z.pos; have := o.pos
  have h : (sysOver S f P * W).hull (Fun.const K).range (2 * (a * b / ξ) * X.2) ≤ (S.hull P ![b, a] (2 * (a * b / ξ)) + η * (a * b)) * X.2 := by
    have h := h M m
    rw [mul_comm X.1, (m.mul e).hull_eq F.generic (by simp; positivity) (by positivity), rW, Sys.rank_mul, rank_sysOver] at h
    exact le_of_mul_le_mul_left (h.trans_eq (by ring)) (by positivity)
  grw [(y.mul x).hull_add F (by positivity), ((l.isLattice.of_le ae_left).mul e).hull_eq F.generic (by simp; positivity) (by positivity), ← mul_assoc 2,
    covers W w.top _ (by positivity), h, k, y.mean_mul, rW, rZ, ← s]
  · exact le_of_eq (by simp only [Fin.prod_univ_two, Matrix.cons_val, Sys.rank_mul]; ring)
  all_goals exact Sys.rank_nonneg _

theorem type_near (s : Leg) : TendsToType (𝓢.w + 𝓢.g).ae (fun _ => (Fun.const K).invOn) (Q.leg s).value fun m => fnOver S (legEmb S f s) (S.member m) :=
  fun _ _ p u C k => 𝓢.ae_eq ▸ ((F.generic.twist _).type p u C k).sup ((F.gauss.twist _).type p u C k)

theorem values_add (w : (Q.leg s).Values 𝓢.w A B) (g : (Q.leg s).Values 𝓢.g A B) : (Q.leg s).Values (𝓢.w + 𝓢.g) A B := by
  have h := type_near F s
  rw [Sample.Values]; rw [← 𝓢.ae_eq] at h ⊢
  exact tracks_sup (Q := Q) h w g

theorem samp_mem_lattices₂ [HasLim B] (b : (Q.leg s).Values (𝓢.w + 𝓢.g) A B) (N) : sampledSystem₂ N B ∈ lattices 𝓢 :=
  have := NeBot.mono inferInstance (ae_left (𝓢 := 𝓢))
  have ⟨_, t⟩ := exists_tracks (Q := Q) (B := B) (A := A) (y := fun m => fnOver S (legEmb S f s) (S.member m)) (Symmetry.act S (.ofLegs 1 s)).member (type_add F) b
  samp_mem_lattices_of_add t N

theorem isAlg_near {Z r} (l : (Q.leg s).IsLattice (𝓢.w + 𝓢.g) Z Y) (e : ∀ z, Y.rank z = r) (p : 0 < r) : IsAlg 𝓢 Y := by
  obtain ⟨_, ⟨N, A, B, _, b, -, rfl⟩, i⟩ := l
  exact .of_rank (mem_of_iso (samp_mem_lattices₂ F b N) i) e p

theorem exists_values (a : fnField S (legEmb S f s) A) (t : T.Countable) (u : (U \ T).Infinite) (n : On T N) (o : On T A) :
    ∃ B, (Q.leg s).Values (𝓢.w + 𝓢.g) A B ∧ ∀ z, On (T ∪ U) (B z) ∧ exc N (B z) = exc (Fun.const K N) A := by
  have h := type_near F s
  obtain ⟨C, c⟩ := h.exists_values a
  obtain ⟨C, c, oC⟩ := h.exists_values_on c t o
  have oN : On T (Fun.const K N) := (Fun.const K).on n
  obtain ⟨B, b, r⟩ := h.exists_values_rk (Tracks.inf ((Q.leg s).values_const (𝓢.w + 𝓢.g) N) c) (Class.bot _) ⟨N, trivial, rfl⟩ bot_le inf_le_left t u
    (Class.inf _ oN o) (Class.bot _) oN
  have (z : Q.P) : ∃ D, On (T ∪ U) D ∧ N ⊓ D = ⊥ ∧ N ⊓ C z ⊔ D = C z := by
    obtain ⟨D, -, d⟩ := rich_top.exists_isCompl (k := ⊤) (X := N ⊓ C z) auxiliaryOperator_top
    obtain ⟨g, fix, into⟩ := exists_perm_into t u D
    have p := congrArg (perm g ·) d.inf_eq_bot; have q := congrArg (perm g ·) d.sup_eq_top
    simp only [Hom.map_inf, Hom.map_sup, On.fixed n fix, On.fixed (oC z) fix] at p q
    exact ⟨perm g D ⊓ C z, Class.inf _ into (On.inl (oC z)), by rw [inf_comm _ (C z), ← inf_assoc, p]; simp,
      by rw [← sup_inf_assoc_of_le _ inf_le_right, q]; simp⟩
  choose D oD p q using this
  refine ⟨fun z => B z ⊔ D z, Tracks.of_dist c ?_, fun z => ⟨Class.sup _ (r z).1 (oD z), ?_⟩⟩
  · refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) (dist_self (Fun.const K N ⊓ A) ▸ h.tendsto_dist b (Tracks.inf ((Q.leg s).values_const _ N) c))
    simpa only [q, dist_self, add_zero] using dist_sup_sup (B z) (D z) (N ⊓ C z) (D z)
  · have le : B z ≤ N := by simpa using (r z).2.2.1
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm N, sup_inf_assoc_of_le _ le, inf_comm _ N, p, sup_bot_eq, (r z).2.2.2, (Fun.const K).rk_eq]

theorem exists_space (a : fnField S (legEmb S f s) A) (t : T.Countable) (c : U.Countable) (u : (U \ T).Infinite) (n : On T N) (o : On T A)
    (p : 0 < exc (Fun.const K N) A) : ∃ B, (Q.leg s).Values (𝓢.w + 𝓢.g) A B ∧
      letI V : Space K Q.P := ⟨T ∪ U, N, B, exc (Fun.const K N) A⟩; V.Valid ∧ IsAlg 𝓢 V.toSample₂ := by
  obtain ⟨B, b, h⟩ := exists_values F a t u n o
  have v : Space.Valid ⟨T ∪ U, N, B, _⟩ := ⟨t.union c, On.inl n, (h · |>.1), (h · |>.2), p⟩
  have : HasLim B := v.hasLim
  exact ⟨B, b, v, .of_rank (samp_mem_lattices₂ F b N) (congrFun v.rank_toSample) p⟩

end

variable {E : Lin} [Tensor E] [GaussianFoundations.Complete E] [IsRich E] {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j} {𝓢 : Component.Surface ℋ.K ℋ.Q.toSample.P}

theorem pad_of_isAlg (F : ℋ.Fits 𝓢) {Y} (y : IsAlg 𝓢 Y) : F.frames.Pad Y := fun ξ p =>
  (eventually_pad F.fits y ξ p).imp fun _ h a p b q => frameFilter_le_pads (h a p b q)

end RankTwoForms.Same.Twist.Scale
