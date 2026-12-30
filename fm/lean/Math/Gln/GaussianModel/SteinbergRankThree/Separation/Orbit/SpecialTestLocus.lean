import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.ExactPairs
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Defs

namespace SteinbergRankThree.Orbit
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergRankThree.Frame Surface Var

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Tensor L] {G : HaarGroup} {P ι : Type} [MulAction G P] [Finite ι] {S : Surface Ω G P} {v : S.Var}
  {j : PartialFieldEmb v.const L} {z : Ω.Sub Unit → L.Sub Unit} {T : ι → Frame Ω G P} {ψ : ι → Profile G} {ε : ℝ} {X : Ω.Sub (ι × Unit)}

variable (j z) in
structure Extends : Prop extends v.IsValue z where
  const {X : Ω.Sub Unit} : v.const X → z X = j X

theorem Extends.act [IsRich Ω] (h : Extends j z) (g : G) : Extends j fun X => z (v.act g X) :=
  ⟨h.toIsValue.act g, fun c => by rw [v.act_const g c, h.const c]⟩

theorem Extends.exists_rational [IsRich Ω] (h : Extends j z) {y} (r : v.Rational y) :
    ∃ z', Extends j z' ∧ ∀ T ∈ v.frames, ∀ ψ, S.Fits T ψ → z' (T.K v.pt ψ) = j (T.K y ψ) := by
  obtain ⟨x, a, b, c⟩ := v.exists_isValue y
  refine ⟨_, ⟨h.comp a ?_, fun k => by rw [b _ k, h.const k]⟩, fun T m ψ f => ?_⟩
  · rintro X (k | ⟨T, m, g, ψ, f, rfl⟩)
    exacts [.inl ((b X k).symm ▸ k), .inl (c T m g ψ f ▸ r.smul g T m ψ)]
  · simpa [h.const (r T m ψ)] using congrArg z (c T m 1 ψ f)

variable (v) in
theorem huge_off {Z : Set Site} (c : Z.Countable) (w : ℝ := 0) : ∀ᶠ T in v.huge, T ∈ v.frames ∧ Disjoint T.sites Z ∧ w ≤ T.width :=
  ⟨w, Z, c, fun _ m l d => ⟨m, d.symm, l⟩⟩

variable (v) in
theorem huge_fits {ψ : Profile G} (s : tsupport ψ ⊆ S.nhd) : ∀ᶠ T in v.huge, S.Fits T ψ :=
  ⟨_, ∅, by simp, fun _ m l _ => ⟨v.subset m, s, l⟩⟩

variable (m : ∀ i, T i ∈ v.frames) (f : ∀ i, S.Fits (T i) (ψ i))
include m f

theorem exists_inside (p : 0 < ε) : ∃ φ : ι → Profile G, (∀ i, (φ i).Inside (ψ i)) ∧ ∀ z : _ → L.Sub Unit, v.IsValue z → ∀ Y,
    rk (Lin.Sub.pi (fun i => z ((T i).K v.pt (φ i))) ⊔ Y) ≤ rk (Lin.Sub.pi (fun i => z ((T i).K v.pt (ψ i))) ⊔ Y) + ε := by
  have := Fintype.ofFinite ι
  obtain ⟨δ, q, h⟩ := (eventually_dist_block_lower T ψ p).exists_gt
  refine ⟨_, fun i => (ψ i).inside_lower q, fun z k Y => (rk_le_rk_add_excess _ _).trans (add_le_add le_rfl ((excess_sup_right_le ..).trans ?_))⟩
  refine (excess_le_dist₂ ..).trans (le_trans ?_ (h v.pt))
  simpa [block] using sum_le_sum (s := univ) fun i _ => k.dist_le (regular_K (m i) ((f i).lower δ)) (regular_K (m i) (f i))

theorem huge_diagonals : ∀ᶠ T₀ in v.huge, ∀ i, v.const (T₀.D (T i) (ψ i)) := eventually_all.2 fun i =>
  ((huge_off v (T i).countable).and (huge_fits v (f i).small)).mono fun _ h => v.const_D h.1.1 (m i) h.1.2.1 h.2 (f i)

omit m f in
variable (v T X) in
theorem huge_apart : ∀ᶠ T₀ in v.huge, T₀ ∈ v.frames ∧ (∀ i, Disjoint T₀.sites (T i).sites) ∧ On T₀.sitesᶜ X := by
  obtain ⟨A, c, o, l⟩ := Site.exists_large ((eventually_on X).and (eventually_all.2 fun i => Site.eventually_subset (T i).countable))
  exact (huge_off v c).mono fun _ ⟨m, d, _⟩ => ⟨m, fun i => d.mono_right (l i), On.compl o d⟩

variable (c : v.const X)
include c

variable (j) in
theorem thin_shareLe (p : 0 < ε) : ∀ᶠ α in thin G, ∀ᶠ T₀ in v.huge, ∀ z, Extends j z →
    ShareLe T₀.sites (j (T₀.diagonals T ψ ⊔ X)) (z (T₀.K v.pt α)) (rk (Lin.Sub.pi (fun i => z ((T i).K v.pt (ψ i))) ⊔ j X) + ε) := by
  obtain ⟨φ, inside, r⟩ := exists_inside (L := L) m f p
  filter_upwards [eventually_all.2 fun i => (inside i).inGraphs, thin_support S.nhd_mem] with α gr s
  filter_upwards [huge_apart v T X, huge_diagonals m f, huge_fits v s] with T₀ ⟨m₀, d, o⟩ k f₀ z h
  have a := regular_K m₀ f₀
  have b i := regular_K (m i) ((f i).mono (inside i).le)
  refine (ShareLe.of_le (h.on a (T₀.on_K ..)) ((On _).sup ((On _).pi fun i => h.on (b i) (On.compl ((T i).on_K ..) (d i))) (j.on c o)) ?_).mono
    (r z h.1 _)
  rw [diagonals, j.map_sup (v.const.pi k) c, j.map_pi k, sup_right_comm]
  refine sup_le_sup_right (le_trans (by simp) (Generic.pi_le_sup (X := fun i => j (T₀.D (T i) (ψ i))) (R := ⊤) fun i => ?_)) _
  simpa [h.const (k i), sup_comm] using h.D_le (k i) a (b i) (d i) (gr i)

theorem rk_block_sup_le (y) : rk (block T ψ y ⊔ X) ≤ rk (block T ψ v.pt ⊔ X) := by
  simpa [exc] using v.generic.excess_block_le m f c y

theorem huge_rk (p : 0 < ε) : ∀ᶠ T₀ in v.huge, (rk (block T ψ v.pt ⊔ X) - ε) * rk T₀.space ≤ rk ((T₀.diagonals T ψ ⊔ X) ⊓ T₀.space.pow _) := by
  obtain ⟨C, h⟩ := S.abs_diagonals f
  filter_upwards [huge_apart v T X, huge_off v Set.countable_empty (C / ε)] with T₀ ⟨m₀, d, o⟩ ⟨_, _, w⟩
  have s := T₀.diagonals_le_space T ψ
  have b : rk (T₀.diagonals T ψ) + rk X * rk T₀.space = rk ((T₀.diagonals T ψ ⊔ X) ⊓ T₀.space.pow _) + rk (T₀.diagonals T ψ ⊓ X) := by
    rw [← rk_inf_pow (On.indep_compl T₀.on_space o).symm, ← rk_sup_add_inf, sup_inf_assoc_of_le _ s, ← inf_assoc, inf_right_comm, inf_eq_left.2 s]
  replace h := (abs_le.1 ((h T₀ (v.subset m₀) d X o).trans ((div_le_comm₀ p T₀.width_pos).1 w))).1
  rw [← v.generic.excess_block_eq_iSup m f c, le_sub_iff_add_le, le_div_iff₀ T₀.rk_pos, exc, excess_eq_rank_sub_rank_inf₂] at h
  linarith

variable [IsRich Ω] [Complete L] (h : Extends j z) (dense : ∃ᶠ y in S.generic, v.Rational y)
include h dense

theorem huge_shareLe (p : 0 < ε) : ∀ᶠ T₀ in v.huge, ShareLe T₀.sites (j (T₀.diagonals T ψ ⊔ X)) ⊥ (rk (block T ψ v.pt ⊔ X) + ε) := by
  obtain ⟨β, n, s, k⟩ := (thin_ne_zero.and ((thin_support S.nhd_mem).and (thin_shareLe j m f c p))).exists
  filter_upwards [k, huge_off v Set.countable_empty, huge_fits v s] with T₀ k ⟨m₀, _⟩ f₀
  have e : ⨅ y : {y // v.Rational y}, j (T₀.K y β) = ⊥ := by
    rw [← j.map_iInf v.const.closed fun y : {y // v.Rational y} => y.2 T₀ m₀ β, iInf_subtype]
    exact (congrArg _ (S.iInf_K_generic (s := {y | v.Rational y}) (v.subset m₀) dense n)).trans j.map_bot
  refine e ▸ .iInf (add_nonneg (rk_nonneg _) p.le) fun ⟨y, r⟩ => ?_
  obtain ⟨z, a, b⟩ := h.exists_rational r
  refine b T₀ m₀ β f₀ ▸ (k z a).mono (add_le_add (le_of_eq_of_le ?_ (rk_block_sup_le m f c y)) le_rfl)
  have l i := r _ (m i) (ψ i)
  rw [block, ← j.rk_eq (v.const.sup (v.const.pi l) c), j.map_sup (v.const.pi l) c, j.map_pi l]
  simp only [b _ (m _) _ (f _)]

theorem thin_special (p : 0 < ε) : ∀ᶠ α in thin G, ∀ δ > 0, ∀ᶠ T₀ in v.huge, ∃ Q, On T₀.sites Q ∧ exc (j T₀.space) Q ≤ δ * rk T₀.space ∧
    ∀ z, Extends j z → rk (Lin.Sub.pi (fun i => z ((T i).K v.pt (ψ i))) ⊔ j X) + 2 * ε ≤ rk (block T ψ v.pt ⊔ X) → Q ≤ z (T₀.K v.pt α) := by
  filter_upwards [thin_shareLe j m f c p] with α k δ q
  have e : 0 < ε * δ / 2 := by positivity
  filter_upwards [k, huge_rk m f c e, huge_shareLe m f c h dense e, huge_diagonals m f, huge_off v Set.countable_empty] with T₀ k lo hi d ⟨m₀, _⟩
  have t := T₀.rk_pos
  by_cases n : ε ≤ rk (block T ψ v.pt ⊔ X); swap
  · exact ⟨⊤, (On _).top, by rw [excess_eq_zero₂.2 le_top]; positivity, fun z _ l => (n (le_trans (by linarith) ((le_add_of_nonneg_left (rk_nonneg _)).trans l))).elim⟩
  replace n := sub_nonneg.2 n
  have a := ShareLe.iInf n fun z => .iInf n fun h : Extends j z => .iInf n
    fun l : rk (Lin.Sub.pi (fun i => z ((T i).K v.pt (ψ i))) ⊔ j X) + 2 * ε ≤ rk (block T ψ v.pt ⊔ X) => (k z h).mono (by linarith)
  refine ⟨_, a.on, le_of_mul_le_mul_left ?_ p, fun z h l => iInf₂_le_of_le z h (iInf_le _ l)⟩
  have s := v.const_space m₀
  have b := hi.rk_le_sub (d := ε) (a.mono (by linarith)) (j.on s T₀.on_space)
  replace d : v.const (T₀.diagonals T ψ ⊔ X) := v.const.sup (v.const.pi d) c
  rw [← j.map_pow s, ← j.map_inf d (v.const.pow s), j.rk_eq (v.const.inf d (v.const.pow s)), j.rk_eq s] at b
  linarith

end SteinbergRankThree.Orbit
