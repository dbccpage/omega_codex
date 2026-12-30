import Gln.GaussianModel.RankTwo.Heights.Exponents.LatticePowers

noncomputable section
namespace RankTwoForms.Heights.Exponents
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField MeasureTheory Filter Topology

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {c : ℝ} {u : MainLog} {δ ε η : ℝ} {e s : 𝓛.Q.P → ℝ}

theorem section_neutral_isRich : 𝓛.neutral.Rich := ⟨𝓛.packings, fun g R c f _ _ _ _ => 𝓛.swaps g R c f trivial⟩

theorem exists_swap {ι : Type} [Finite ι] {A : (Fun E).Sub ι} (a : (surface S j).field A) (p) (e : 0 < ε) :
    ∃ Θ, 𝓛.neutral Θ ∧ IsPacking Θ ∧ dist A (turn (Fun.const E Θ) (perm p A)) < ε := by
  obtain ⟨_, ⟨Θ, n, rfl⟩, packs, near⟩ := ((section_neutral_isRich (𝓛 := 𝓛)).image (Fun.const E)).constantElement_iff_exists_packing.1 (𝓛.surface_field_le_neutral_image (SubField.perm_mem _ p a)) p⁻¹ ε e
  exact ⟨Θ, n, SubField.isPacking_of_emb (Fun.const E) packs, by simpa [dist_comm] using near⟩

namespace NeutralLattice

def Close (σ τ : NeutralLattice 𝓛) (ε : ℝ) : Prop := ∀ u, ∃ f, Bdd f ∧ 𝓛.Q.w f ≤ ε ∧ ∀ z t, |σ.cdf u z t - τ.cdf u z t| ≤ f z

theorem exists_general_of_le (σ : NeutralLattice 𝓛) (big : σ.rank ≤ rk σ.Γ) (e : 0 < ε) : ∃ τ : NeutralLattice 𝓛, τ.sys = σ.sys ∧ rk τ.Γ = τ.rank ∧ τ.Close σ ε := by
  have := σ.pos; have ⟨_, o, _, b⟩ := σ.on_sites
  obtain ⟨p, d⟩ := Site.exists_disjoint σ.countable σ.countable
  have m := const_mem_field S j σ.Γ
  obtain ⟨Θ, θ, packs, near⟩ := exists_swap (𝓛 := 𝓛) (Class.prod _ m (Class.inf _ m σ.field)) p (ε := ε * σ.rank / 2) (by positivity)
  obtain ⟨φ, same⟩ := Hall.exists_emb (packs.hom (Fun.const E).toHom)
  simp only [same, Lax.map_prod, dist_prod] at near; simp only [← same] at near
  obtain ⟨T, t, oΘ⟩ := exists_on Θ
  obtain ⟨_, ⟨g, n, rfl⟩, le, rank, h⟩ := exists_general_red (T := T \ σ.T ∪ p '' σ.T) (ε := ε * σ.rank / 2) (Γ := 𝓛.emb 0 σ.Γ) (section_neutral_isRich.image (𝓛.emb 0))
    (by rintro _ _ _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩; exact red_sup x y 0) σ.countable ((t.mono Set.sdiff_subset).union (σ.countable.image _))
    (Set.disjoint_union_right.2 ⟨Set.disjoint_sdiff_right, d⟩) Set.subset_union_right ⟨Θ, θ, rfl⟩ (packs.hom _)
    (by rw [← Set.union_assoc, Set.union_sdiff_self]; sites) ⟨_, σ.neutral, rfl⟩ (by sites)
    (by simpa only [← SitedFieldEmbedding.map_perm, ← map_turn, Emb.dist_eq] using (le_add_of_nonneg_right dist_nonneg).trans_lt near) σ.pos.le (by simpa)
  obtain ⟨U, c, og⟩ := exists_on g
  refine ⟨σ.withSub c n (le_trans (by simpa using le) σ.le) (On.inr og), rfl, by simpa using rank, fun u => ?_⟩
  simp only [← 𝓛.emb_neutral u n, ← 𝓛.emb_neutral u θ, ← 𝓛.emb_neutral u σ.neutral] at h le
  have near' (z) := abs_cdf_sub_le_red (σ.excess_emb_pos u z) le
  simp only [σ.rank_eq] at near'
  refine ⟨_, by fun_prop, ?_, near'⟩
  have v := (Huge.Values.const σ.Γ).inf (σ.values u)
  have v' := ((Huge.Values.const (packAlong Unit Θ)).inf (((v.perm p).left Unit).comap .fst)).map .snd
  have mean := mean_dist (A' := turn (Fun.const E Θ) (perm p (Fun.const E σ.Γ ⊓ σ.A)))
    (B' := fun z => turn (𝓛.emb u Θ) (perm p (𝓛.emb u σ.Γ ⊓ σ.B u z))) v (by simpa [turn, pack] using v')
  grw [Weight.div_const, div_le_iff₀ σ.pos, 𝓛.Q.w.mono fun z => h _ (b u z) ((excess_mono₃ (σ.emb_le u) le_rfl).trans (σ.rank_eq u z).le), Weight.map_add, mean,
    (le_add_of_nonneg_left dist_nonneg).trans near.le]
  simp

theorem exists_general (σ : NeutralLattice 𝓛) (e : 0 < ε) :
    ∃ (τ : NeutralLattice 𝓛) (Z : _), Scalar 𝓛 0 Z ∧ τ.sys = σ.sys * Z ∧ rk τ.Γ = τ.rank ∧ τ.Close σ ε := by
  obtain ⟨Z, n, o, r⟩ := (section_neutral_isRich (𝓛 := 𝓛)).ample.exists_rk σ.countable (t := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨T, d, t, o⟩ := On.exists_countable o
  have z : 𝓛.Scalar T 0 Z := ⟨t, o, by linarith, by simpa using .neutral n⟩
  let π := scalar t n o o z.rk_lt
  replace d : Disjoint σ.T T := Set.subset_compl_iff_disjoint_left.1 d
  obtain ⟨τ, eq, rank, close⟩ := (σ.sum π d).exists_general_of_le (by
    have := σ.on_sites.1
    refine le_trans ?_ (rk_mono le_sup_right)
    change σ.rank * (1 - rk Z) ≤ rk (σ.N ⊓ Z)
    rw [Indep.rk_inf (by sites), r, ← σ.excess_const_eq_rank]; linarith [(excess_le_rk₂ (Fun.const E σ.N) σ.A).trans_eq (Emb.rk_eq ..)]) e
  have zero (u x t) : π.cdf u x t = 0 := by
    rw [cdf, Exponents.cdf, ← expProb_sup_sub, ← expProb_bot (lat (𝓛.emb u π.N) ⊔ sub (π.B u x)) t, ← expProb_sup_sub _ ⊥]; congr 1; simp [π]
  exact ⟨τ, π.sys, .of z, eq.trans (sys_sum d), rank, by simpa [Close, cdf_sum (τ := π) d, zero] using close⟩

variable {σ τ : NeutralLattice 𝓛}

theorem Close.gap (h : σ.Close τ ε) (u) (l : ∀ z, s z ∈ Set.Icc 0 c) (b : Bdd e := by fun_prop) :
    (𝓛.Q.w fun z => |gap (σ.law u z) (s z) - e z|) ≤ c * ε + 𝓛.Q.w fun z => |gap (τ.law u z) (s z) - e z| := by
  obtain ⟨f, _, small, h⟩ := h u
  have := Bdd.of_mem l
  have : 0 ≤ c := 𝓛.Q.w.nonempty.elim fun z => (l z).1.trans (l z).2
  grw [← small, ← Weight.const_mul, ← Weight.map_add]
  exact 𝓛.Q.w.mono fun z => (abs_sub_le ..).trans (add_le_add_left
    (abs_gap_sub_le (σ.emb_le u) (τ.emb_le u) (σ.excess_emb_pos u z) (τ.excess_emb_pos u z) (h z) (max_le (l z).2 this)) _)

variable (σ) in
@[simps] def toSection (h : rk σ.Γ = σ.rank) : 𝓛.Section := ⟨σ.N, σ.Γ, σ.A, σ.source, σ.neutral, σ.le, h ▸ σ.pos, h.trans σ.excess_const_eq_rank.symm⟩

theorem Close.hasExponent {φ : Lattices.Lat → ℝ} {v} (h : σ.Close τ ε) (k : τ.Tight v e δ η) (p : 0 < δ) (b : Bdd e) (b' : Bdd φ) (r)
    (l : η + 2 * ε + 4 * ((𝓛.Q.w fun z => dist (σ.B v z) (σ.B u z)) / σ.rank) + (𝓛.Q.w fun z => |e z - φ (𝓛.Q.plane z)|) / δ ≤ 2 * δ) :
    (σ.toSection r).HasExponent 𝓛.toHuge u φ (2 * δ) := fun B values => by
  obtain ⟨f, _, _, h⟩ := h v; obtain ⟨g, _, _, k⟩ := k
  refine le_trans ?_ (𝓛.Q.w.mono (f := fun z => 1 - g z - 2 * f z - 2 * (2 * (dist (σ.B v z) (σ.B u z) + dist (σ.B u z) (B z)) / σ.rank) -
    |e z - φ (𝓛.Q.plane z)| / δ) (fun z => ?_) (by fun_prop) (.sub (.of_mem fun _ => cdf_mem) (.of_mem fun _ => cdf_mem)))
  · simp only [Weight.map_sub, Weight.const_mul, Weight.div_const, Weight.map_add, mean_dist (σ.values u) values, Weight.const, Weight.IsMean.mass_eq]
    rw [toSection_A, dist_self, add_zero, mul_div_assoc]; linarith
  have := σ.pos
  have a (t) := abs_le.1 ((abs_sub_le ..).trans (add_le_add ((abs_sub_comm ..).trans_le (h z t)) (abs_cdf_sub_le (σ.excess_emb_pos v z) (B z) t)))
  have tight := (k z).le_sub p
  grw [← dist_triangle]
  simp only [law, law_Iic (τ.emb_le v), σ.rank_eq] at tight a
  simp only [cdf, Exponents.cdf, toSection, 𝓛.emb_neutral _ σ.source, 𝓛.emb_neutral _ σ.neutral] at tight a ⊢
  have m := monotone_expProb (lat (𝓛.emb 0 σ.N) ⊔ sub (B z)) (lat (𝓛.emb 0 σ.Γ))
  generalize φ (𝓛.Q.plane z) = x
  obtain near | far := le_total |e z - x| δ
  · linarith [(a (e z + δ)).2, (a (e z - δ)).1, m (show e z + δ ≤ x + 2 * δ by linarith [abs_le.1 near]),
      m (show x - 2 * δ ≤ e z - δ by linarith [abs_le.1 near]), show 0 ≤ |e z - x| / δ by positivity]
  · linarith [(one_le_div p).2 far, (k z).nonneg, a 0, m (show x - 2 * δ ≤ x + 2 * δ by linarith)]

variable (σ τ) in
theorem exists_net {α : Type*} (e : 0 < ε) (p : MainLog → α → Prop) : ∃ s : Finset α, (∀ a ∈ s, ∃ v, p v a) ∧ ∀ u ∈ legBox 𝓛.lo 𝓛.hi, (∃ a, p u a) →
    ∃ a ∈ s, ∃ v, p v a ∧ (𝓛.Q.w fun z => dist (σ.B v z) (σ.B u z)) / σ.rank ≤ ε ∧ (𝓛.Q.w fun z => dist (τ.B v z) (τ.B u z)) / τ.rank ≤ ε := by
  classical
  let U (σ : NeutralLattice 𝓛) (u) := {v | (𝓛.Q.w fun z => dist (σ.B v z) (σ.B u z)) ≤ ε * σ.rank / 2}
  have mem (σ u) : U σ u ∈ 𝓝 u := (𝓛.tendsto_dist σ.field σ.values u).eventually_le_const (half_pos (mul_pos e σ.pos))
  have near {σ x u v} (a : v ∈ U σ x) (b : u ∈ U σ x) : (𝓛.Q.w fun z => dist (σ.B v z) (σ.B u z)) / σ.rank ≤ ε := by
    grw [div_le_iff₀ σ.pos, 𝓛.Q.w.mono fun z => dist_triangle_right (σ.B v z) (σ.B u z) (σ.B x z), Weight.map_add]; linarith [a.out, b.out]
  obtain ⟨t, -, cover⟩ := (isCompact_legBox 𝓛.lo 𝓛.hi).elim_nhds_subcover _ fun u _ => inter_mem (mem σ u) (mem τ u)
  choose a v m h using fun x : t.filter fun x => ∃ a, ∃ v ∈ U σ x ∩ U τ x, p v a => (Finset.mem_filter.1 x.2).2
  refine ⟨.image a .univ, Finset.forall_mem_image.2 fun x _ => ⟨_, h x⟩, fun u i ⟨b, k⟩ => ?_⟩
  obtain ⟨x, i, l⟩ := Set.mem_iUnion₂.1 (cover i)
  exact ⟨a ⟨x, Finset.mem_filter.2 ⟨i, b, u, l, k⟩⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), _, h _, near (m _).1 l.1, near (m _).2 l.2⟩

end NeutralLattice
end RankTwoForms.Heights.Exponents
