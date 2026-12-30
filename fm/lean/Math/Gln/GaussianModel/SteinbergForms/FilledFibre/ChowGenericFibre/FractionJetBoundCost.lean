import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.OneStage
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.FractionPlurisubharmonicity
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.NearlyFilledSubspaces
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.SequenceSections

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory MulOpposite Stokes Stokes.Make
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt Setting Rim Roots)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {Y : Set (Pt (m + 1))} {Q : Problem K (m + 1) G} {c : Rim}
  {α β κ θ δ ε η μ w N : ℝ}

section
variable {Λ M M' : K.Mod Unit} {e a a' x x' v : Bop K} {R S Z : Set Site} {τ Θ : ℝ} {g : Equiv.Perm Site}
omit [AdicField σ K]

theorem cost_bounded_by_twist_of_ball_le (big : ball 0 ≤ Λ) (w : M ≲ ball 0) (θ) : M ≲ twist θ Λ := (show M ≲ twist θ (ball 0) by within).trans (.of_le ((twist θ).mono big))

theorem pair_within (e a x : Bop K) (τ) : ((1 - e) * a).lattice ⊔ twist τ x.lattice ≲ ball 0 := by have := ((1 - e) * a).lattice_within; have := x.lattice_within; within

theorem pair_mono_lattice (big : ball 0 ≤ Λ) (h : a.lattice ≤ a'.lattice) (k : x.lattice ≤ x'.lattice) : pair e Λ θ τ a x ≤ pair e Λ θ τ a' x' :=
  len_mono_left (sup_le_sup (by simpa only [Bop.lattice_mul] using act_mono _ h) ((twist τ).mono k)) _ (cost_bounded_by_twist_of_ball_le big (pair_within ..) θ)

theorem pair_sum_le {ι : Type} (big : ball 0 ≤ Λ) (s : Finset ι) (a x : ι → Bop K) : pair e Λ θ τ (∑ j ∈ s, a j) (∑ j ∈ s, x j) ≤ ∑ j ∈ s, pair e Λ θ τ (a j) (x j) := by
  induction s using Finset.cons_induction with
  | empty => simp [pair, cost]
  | cons j s _ h =>
    simp only [Finset.sum_cons]; grw [← h]
    have w := (cost_bounded_by_twist_of_ball_le big (pair_within e (a j) (x j) τ) θ).sup (cost_bounded_by_twist_of_ball_le big (pair_within e (∑ j ∈ s, a j) (∑ j ∈ s, x j) τ) θ)
    refine (len_mono_left ?_ _ w).trans (len_sup_le _ _ _ w)
    rw [sup_sup_sup_comm, ← Hom.map_sup, mul_add]; exact sup_le_sup (Bop.lattice_add_le ..) ((twist τ).mono (Bop.lattice_add_le ..))

theorem pair_perm (lies : Lies R Λ) (o : e.On R) (f : ∀ s ∈ R, g s = s) (a x) : pair e Λ θ τ (g • a) (g • x) = pair e Λ θ τ a x := by
  refine .trans ?_ (len_move g ..)
  rw [move_twist, Lies.fixed lies f, Hom.map_sup, move_twist, ← Bop.lattice_perm, ← Bop.lattice_perm, smul_mul', smul_sub, smul_one, o.fixed f]; rfl

theorem _root_.SteinbergForms.Filling.Stage.FractionConstructionData.pair_frac {X : Type} {J t : X → Bop K} (k : Stage.FractionConstructionData S Z g J t μ δ ε) (pμ : 0 < μ) (dj : Disjoint R (S ∪ Z)) (big : ball 0 ≤ Λ)
    (lies : Lies R Λ) (pe : IsProj e) (oe : e.On R) (dv : Deep 0 v) (oa : a.On Zᶜ) {y} (ja : J y * a = a) (l : θ ≤ Θ) (l' : θ - τ ≤ Θ) (p : 0 ≤ Θ) :
    μ * pair e Λ θ τ 1 (k.frac v y a) ≤ pair e Λ θ τ (J y) a + μ * (2 * δ + (Θ + δ) * ε) := by
  have d := dj.mono_right subset_union_right; have pδ := k.plain.nonneg; have oJ := k.off (k.on_jets y)
  have sub : R ⊆ (Z \ k.sites)ᶜ := (d.mono_right sdiff_subset).subset_compl_right
  have rk {a : Bop K} (o : a.On Zᶜ) (j : J y * a = a) : (k.cut * g • a).rank ≤ k.cut.rank * μ := by
    have := k.cut.rank_nonneg
    grw [k.on_cut.rank_mul (k.free_copy o) disjoint_compl_right, Bop.rank_perm, ← j, Bop.rank_mul_le_left, k.rank_jets]
  have H (j) : pair e Λ θ τ (k.copies.v j * k.copies.w j) (k.copies.v j * (k.small.inv y * (k.cut * g • a * v)) * k.copies.w j) ≤
      k.cut.rank * (pair e Λ θ τ (J y) a + μ * (2 * δ + (Θ + δ) * ε)) := by
    have dm := (k.copies.deep_v j).mul (θ := -δ) (k.small.deep_inv y)
    have x := pair_le big lies pe oe (((k.on_copies j).1.mul (k.small.on_inv y)).mono d.subset_compl_left) dm pδ l l' (k.cut * g • t y * k.small.gen) (k.cut * g • a)
      (k.copies.v j) (k.copies.v j * k.small.inv y * (k.cut * g • a))
    have z := (((k.copies.deep_v j).mono (s := -δ)).sub (dm.mul ((k.small.deep_frame y).mul k.small.deep_gen le_rfl))).len_le (t := Θ) (by linarith)
    have r := (Bop.rank_mul_le_right (k.copies.v j) _).trans (k.small.left y)
    rw [mul_sub, k.copies.v_mul, ← mul_assoc _ (k.small.inv y)] at r
    have : 0 ≤ Θ - -δ := by linarith
    grw [Bop.count_le_rank, r] at z
    grw [sub_self, Deep.zero.len, z, Bop.rank_mul_le_left _ k.small.gen, rk oa ja, rk (k.off (k.on_frame y)) (smul_left_cancel g (by simpa using k.plain.mul_frame y)),
      pair_mono_lattice (a := k.cut * g • t y * k.small.gen) (a' := k.cut * g • J y) big (by
        simpa only [← mul_assoc _ _ k.small.gen, k.small.mul_frame, twist_zero]
          using ((k.small.deep_frame y).mul (θ := 0) k.small.deep_gen).lattice_mul_le (k.cut * g • J y)) le_rfl,
      pair_proj big (Exists.imp (fun _ => And.imp_left (·.trans sub)) lies) (oe.mono sub) k.proj_cut (by simpa only [compl_compl] using k.on_cut) (k.free_copy oJ) (k.free_copy oa),
      pair_perm lies oe fun s i => k.fix s (fun n => disjoint_left.1 dj i (.inl n)) fun n => disjoint_left.1 d i (k.invol s ▸ k.maps _ n)] at x
    refine (pair_mono_lattice big ?_ ?_).trans (x.trans_eq (by rw [k.rank_cut]; ring))
    · simpa using (k.copies.deep_w j).lattice_mul_le (k.copies.v j)
    · simpa only [mul_assoc, twist_zero] using (dv.mul (θ := 0) (k.copies.deep_w j)).lattice_mul_le (k.copies.v j * k.small.inv y * (k.cut * g • a))
  have := (pair_sum_le big .univ _ _).trans (Finset.sum_le_sum fun j _ => H j)
  rw [k.copies.sum] at this
  refine (mul_le_mul_of_nonneg_left this pμ.le).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; linear_combination (pair e Λ θ τ (J y) a + μ * (2 * δ + (Θ + δ) * ε)) * k.size_mul

end

variable (Q) in
def Problem.Affords (C N θ M ψ : ℝ) (x : G × Pt (m + 1)) (a : Bop K) : Prop :=
  ∀ Λ ∈ Q.inst C ((N + 1) * θ) x.1 x.2, pair Q.new Λ ((N + 1) * θ) (N * θ - ψ) 1 a ≤ M

theorem Problem.Affords.perm {C M ψ x a} {g : Equiv.Perm Site} (h : Q.Affords C N θ M ψ x a) (f : ∀ s ∈ Q.sites, g s = s) : Q.Affords C N θ M ψ x (g • a) :=
  fun Λ i => by simpa using (pair_perm (Q.lies i) (Q.on_new.mono sdiff_subset) f 1 a).trans_le (h Λ i)

theorem JetColengthLeCost.affords {R : Room L} {t : AffinoidFractionData b R A Y} {ψ S U C M x v} (h : JetColengthLeCost t Q ψ S U C N θ M) (s : Solution t Q ψ S) (dj : Disjoint Q.sites (R.all ∪ R.far))
    (d : Deep 0 v) (pN : 0 ≤ N) (p : 0 ≤ θ) (i : x ∈ b.home ×ˢ (Y ∩ U)) :
    Q.Affords C N θ (M + 2 * t.loss + ((N + 1) * θ + max (ψ x.2) 0 + t.loss) * t.err) (ψ x.2) x (t.fractionData.frac v x S) := fun Λ j => by
  have pμ := mul_pos R.pos t.fractionData.rank_pos
  have := t.fractionData.fractionConstruction.pair_frac (θ := (N + 1) * θ) (τ := N * θ - ψ x.2) (Θ := (N + 1) * θ + max (ψ x.2) 0) pμ dj (Q.ball_le j) (Q.lies j) Q.isProj (Q.on_new.mono sdiff_subset) d
    (t.fractionData.off_read (s.off.mono (by grind)) _) (t.fractionData.jets_read s.cut (x.1, ⟨_, i.2.1⟩)) (by simp) (by linarith [le_max_left (ψ x.2) 0, mul_nonneg pN p]) (by positivity)
  rw [t.fractionData.frac_eq i.2.1]; exact le_of_mul_le_mul_left (by linarith [h (x.1, ⟨_, i.2.1⟩) i.1 i.2.2 Λ j]) pμ

variable {I : Type} {𝒰 : Ultrafilter I} {x : I → G × Pt (m + 1)} {a : I → Bop K}

variable (b) in
theorem exists_elem : (∃ C, IsCompact C ∧ ∀ᶠ i in 𝒰, (x i).1 ∈ C) → ∃ γ, ∀ᶠ i in 𝒰, b.elem (x i).1 = γ := fun ⟨_, c, h⟩ =>
  have := L.topGroup
  ((Ultrafilter.eventually_exists_mem_iff (L.proper (L.isCompact_window.mul c.inv) b.isCompact)).1 (h.mono fun i h =>
    ⟨_, ⟨⟨_, subset_closure (b.subset (b.mem_baseRegion (x i).1)), _, inv_mem_inv.2 h, mul_inv_cancel_right ..⟩, b.mem_moves _⟩, rfl⟩)).imp fun _ => And.right

theorem Uniform.jet_bound_of_representatives {𝒬} (u : Uniform L.toG L.toSL univ 𝒬) (q : Q ∈ 𝒬) (c : ∃ C, IsCompact C ∧ ∀ᶠ i in 𝒰, (x i).1 ∈ C) (bd : Leaf.Bounded Y) (mem : ∀ᶠ i in 𝒰, (x i).2 ∈ Y)
    (o : ∀ i, Deep 0 (a i) ∧ (a i).On Q.freeᶜ) (pN : 0 ≤ N)
    (h : ∀ C, ∃ F, ∀ θ > 0, ∀ᶠ i in 𝒰, Q.Affords C N θ (((N + 1) * κ + β) * θ + F) 0 (b.rep (x i)) (a i)) : Q.AddsSmallColength 𝒰 N κ β x a := fun C => by
  obtain ⟨⟨g, u⟩, γ, e⟩ := And.intro u (exists_elem b c)
  have t := (bd.compact_smul b.isCompact).tame
  obtain ⟨j, k⟩ := (Local.Tame.finite_margin (t.translate g.det_ne_zero) (𝒰 := 𝒰.map fun i => (b.rep (x i)).2.translate g)
    (mem.mono fun _ i => mem_image_of_mem _ (b.rep_mem i))).exists
  obtain ⟨r, k, p⟩ := (k.and self_mem_nhdsWithin).exists
  obtain ⟨C₀, u⟩ := u j r p {z ∈ b.moves • Y | r ≤ Local.margin j (z.translate g)} (subset_univ _) (t.mono (sep_subset ..)) fun _ => And.right
  obtain ⟨⟨F, h⟩, B, u, l⟩ := And.intro (h C₀) ((u γ⁻¹).and (eventually_ge_atTop C)).exists
  refine ⟨F + Q.scale * B, fun θ p => ?_⟩
  filter_upwards [h θ p, e, mem, eventually_map.1 k] with i h e mem k Λ n
  obtain ⟨Λ', -, inst, le⟩ := u Q q (b.rep (x i)).1 ⟨_, b.rep_mem mem, k⟩ 0 ((N + 1) * θ) (by positivity) Λ (by simpa [Stage.Back.rep, e] using Q.mono l n)
  have old : Q.old ≤ ball 0 := Bop.deep_iff.1 Q.isProj.compl.deep
  have x := cost_latticeLength_add_le_twist (Q.ball_le n) old (Bop.deep_iff.1 (o i).1) p.le (mul_nonneg pN p.le)
  have y := le 1 .one .one (Q.old ⊔ twist (N * θ) (a i).lattice) (by
    rw [Bop.lattice_one]; exact sup_le old (by simpa using twist_le_twist (mul_nonneg pN p.le) (Bop.deep_iff.1 (o i).1)))
    (Class.sup _ (Bop.On.one.sub (Q.on_new.mono fun _ => And.right)).lattice (Lies.twist (o i).2.lattice _))
  replace h := h _ (inst ⟨_, b.rep_mem mem, k⟩)
  rw [pair, mul_one, sub_zero, ← Problem.old] at h; rw [← add_one_mul] at x; rw [Bop.rank_one] at y; linarith

end SteinbergForms.Filling.Chow
