import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.SchwarzLemma
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.FractionConstruction

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory SteinbergForms.Leaf.Potential
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep)
open SteinbergForms.Leaf (Pt Setting Rim Side sides)
open Stokes (gauss coords Interior)
open Stokes.Make (Room affinoidFractionFilter Ripe)
open scoped NNReal
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] {Q : Problem K (m + 1) G}
  {𝒟 Y Y₀ : Set (Pt (m + 1))} {α κ μ ν η β : ℝ} {A : Leaf.Annulus} {O : Set G} {𝒜 : Set (Set (Pt (m + 1)))}

theorem Problem.Member.old {𝒬 Φ τ} (h : Q.Member 𝒬 𝒟 Φ τ α κ) (b : Leaf.Bounded Y) {C F} (l : Φ (Y ∩ 𝒟) C ≤ F) :
    ∀ z ∈ Y ∩ 𝒟, ∀ g, ∀ θ > 0, ∀ N ∈ Q.inst C θ g z, cost N θ Q.old ≤ κ * θ + F := by
  intro z i g θ p N n
  obtain ⟨U, u, r, q, h⟩ := h.fills _ inter_subset_right (b.subset inter_subset_left).tame C θ
  obtain ⟨P, -, -, -, -, h⟩ := h g z i
  have := Q.ball_le n; have := P.lattice_within; have : Q.old ≲ ball 0 := Bop.lattice_within _
  exact (len_mono_left (le_sup_left (b := P.lattice)) _).trans ((h 1 (mem_of_mem_nhds u) z i (by simp [q.le]) θ ⟨p, le_rfl⟩ N (by simpa)).trans (by simpa))

theorem inner_sUnion {W} (f : 𝒜.Finite) (h : ∀ U ∈ 𝒜, A.Inner ν W U) : A.Inner ν W (⋃₀ 𝒜) :=
  ⟨bounded_sUnion f fun U u => (h U u).1, (eventually_mem_nhdsWithin.and <| f.eventually_all.2 fun U u => let ⟨_, _, p, l⟩ := h U u
    mem_of_superset (Ioo_mem_nhdsGT p) fun c k => show U ⊆ A.zone ν W c from fun _ i => ⟨(l i).1, fun w j => k.2.le.trans ((l i).2 w j)⟩).exists.imp fun _ => .imp_right sUnion_subset⟩

variable [AdicField σ K] [MeasureSpace G] {L : Setting K (m + 1) Γ G}

theorem Fraction.Reads.sup_le {Ψ B Θ E Z S U r C F z} {θ y t : ℝ} {X : Fraction L Q O 𝒜 Ψ B Θ E} (h : X.Reads Z S U r) (d : Disjoint Q.sites Z) (sub : Y ⊆ ⋃₀ 𝒜) (p : 0 ≤ F)
    (old : ∀ z ∈ Y, ∀ g, ∀ N ∈ Q.inst C θ g z, cost N θ Q.old ≤ F) (neg : y ≤ 0) (l : t ≤ θ + y)
    (deep : ∀ γ, L.toSL γ • z ∈ Y → ∀ g ∈ O, Deep (t - Ψ (L.toSL γ • z)) (X.b g (L.toSL γ • z))) : X.sup Y C θ y z ≤ F + (θ + y - t) :=
  Real.sSup_le (fun _ ⟨γ, j, g, i, N, n, e⟩ => e ▸ (h.cost_colength_le_of_confined (P := 0) d i (sub j) n .zero (by simpa using deep γ j g i) neg l).trans (by simpa using old _ j g N n)) (by linarith)

theorem level_eq {w b a} {z : Pt (m + 1)} (o : Leaf.Roots.log z.base ≠ 0) : level w b a z = -(weight w b z - a) := by
  simp [level, weight, o, pole, Stokes.low, Wall.coord, Stokes.Make.baseWeightValuation, Finsupp.linearCombination_apply ℝ b]; ring

theorem region_subset_window (b : Stage.Back L) : b.home ⊆ L.window := (subset_mul_left _ (mem_of_mem_nhds b.room_mem)).trans b.window

set_option maxHeartbeats 1000000 in
theorem Uniform.exists_bound {𝒬} (h : Uniform L.toG L.toSL 𝒟 𝒬) (dom : ∀ z : Pt (m + 1), z.base ∈ A.set ν → z ∈ 𝒟) (neg : ν < 0)
    (o : Stage.Back L) (V) (pμ : 0 < μ) (b₀ : Leaf.Bounded Y₀) (hη : η ∈ Ioc 0 1) (hβ : β ∈ Ioc 0 1) : ∃ N ≥ 1, N = Real.exp (16 / (β * η)) ∧ ∃ w₀ > 0, ∃ C₀, ∀ {τ κ w} (Φ F₀),
      0 < τ → 0 ≤ κ → w₀ * τ ≤ w → ∀ K', A.Inner 0 (coords m) K' → ∀ C, ∃ F, ∀ {Q : Problem K (m + 1) G} {α}, Q.Member 𝒬 𝒟 Φ τ α κ →
      ∀ Θ > 0, ∀ {b b₁ u u₁}, Suits A V μ A V b → Convex A ν b → Convex A ν b₁ →
      (∀ c ∈ V, w ≤ b c) → (∀ z : Pt (m + 1), z.base ∈ A.set ν → level w b u z ≤ level w b₁ u₁ z ∧ (z.base ∉ A.set μ → level w b u z + (N + 1) * Θ ≤ level w b₁ u₁ z)) →
      ∀ {A' : Leaf.Annulus} {γ : ℝ}, 0 < γ → A.set ν ⊆ A'.set γ →
      ∃ Y, Interior A' (coords m) Y ∧ ∀ᶠ X in L.long (gauss m) V, ∀ Y' ⊇ Y, ∀ R : Room L, Disjoint Q.sites (R.all ∪ R.far) → ∀ᶠ T in affinoidFractionFilter o R A' Y', ∀ {S U r d},
        Solution T Q (level w b₁ u₁) S → T.plan.leaves.supp ⊆ U → T.plan.radius ≤ r → (∀ k, 0 < d k) → (∀ k ∈ sides V, (1 + η) * k.elim (fun _ => w) b ≤ d k) →
        (∀ t ∈ Icc 2 ((N + 1) * Θ), ∀ z ∈ X.tubes d t, Confined (R.all ∪ R.far) L Q o.home Y₀ C₀ κ F₀ ((N + 1) * Θ) S U r z (level w b₁ u₁ z + (t - 2))) →
        ∀ θ ∈ Ioc 0 Θ, JetColengthLeCost T Q (level w b u) S K' C N θ (((N + 1) * κ + β) * θ + F) := by
  have op := o.isOpen; have ne : o.home.Nonempty := ⟨_, o.mem_baseRegion 1⟩; have win := region_subset_window o
  obtain ⟨N, N1, eN, B₁, bd₁, barrier⟩ := exists_barrier L A V pμ hη hβ
  have N0 := one_pos.trans_le N1
  obtain ⟨a₁⟩ := h.nonempty_atlas dom neg op ne win (bd₁.union b₀)
  obtain ⟨C₁, ctl₁, l₁, z₁⟩ := ((a₁.controls _ a₁.bounded).and ((eventually_ge_atTop a₁.const).and (eventually_ge_atTop 0))).exists
  obtain ⟨w₀, w0, r₁, pr₁, K₁, sub₁, generic, barrier⟩ := barrier _ (fine_mono subset_union_left a₁.fine)
  refine ⟨N, N1, eN, w₀ * (C₁ + 5), by positivity, a₁.const, fun {τ κ w} Φ F₀ s0 k0 lw K' ⟨bK, cK, pK, zK⟩ C => ?_⟩; clear eN
  obtain ⟨B₂, sub₂, bd₂, maxim⟩ := maximum A (cocompact L) bK pμ
  obtain ⟨a₂⟩ := h.nonempty_atlas dom neg op ne win bd₂
  obtain ⟨C₂, ⟨ctl₂, ctl⟩, l₂, z₂, lC⟩ := (((a₂.controls _ a₂.bounded).and (a₁.controls _ a₂.bounded)).and
    ((eventually_ge_atTop a₂.const).and ((eventually_ge_atTop 0).and (eventually_ge_atTop C)))).exists
  obtain ⟨D, D0, maxim⟩ := maxim _ a₂.fine
  obtain ⟨⟨F₁, f₁, old₁⟩, F₂, f₂, old₂⟩ := And.intro (exists_ge_ge 0 (Φ (a₁.hull ∩ 𝒟) C₁)) (exists_ge_ge 0 (Φ (a₂.hull ∩ 𝒟) C₂))
  obtain ⟨E₁, e₁⟩ := exists_eq (a' := F₁ + |F₀| + 2 + (τ * C₁ + τ))
  obtain ⟨E₂, e₂⟩ := exists_eq (a' := τ * C₂ + τ + D * (τ * C₂ + 5 * τ))
  have p₁ : 0 < E₁ := by rw [e₁]; positivity
  have p₂ : 0 < E₂ := by rw [e₂]; positivity
  refine ⟨E₁ + E₂ + F₂ + max w 2 + τ, fun {Q α} member Θ pΘ b b₁ u₀ u₁ suits nef nef₁ heavy steep A' γ pγ wide => ?_⟩
  replace old₁ := member.old a₁.bounded old₁; replace old₂ := member.old a₂.bounded old₂
  obtain ⟨q, rfl, -⟩ := member
  have pos : 0 < w := lw.trans_lt' (by positivity)
  obtain ⟨c₁, ⟨q₁, lr⟩, barrier⟩ := barrier ((N + 1) * Θ) (Q.scale * C₁ + 5 * Q.scale) (by positivity)
  obtain ⟨c₂, ⟨q₂, lK⟩, maxim⟩ := maxim ((N + 1) * Θ) cK pK (Q.scale * C₂ + 5 * Q.scale) (by positivity)
  have fin := (a₁.finite c₁).union (a₂.finite c₂)
  have plain (U) (u : U ∈ a₁.charts c₁ ∪ a₂.charts c₂) : Plain U ∧ A.Inner ν (coords m) U :=
    u.elim (fun u => (a₁.plain _ q₁ U u).imp_right And.left) fun u => (a₂.plain _ q₂ U u).imp_right And.left
  obtain ⟨i₁, i₂⟩ := union_subset_iff.1 (subset_refl (a₁.charts c₁ ∪ a₂.charts c₂))
  generalize a₁.charts c₁ ∪ a₂.charts c₂ = 𝒜 at fin plain i₁ i₂
  have inner := inner_sUnion fin fun U u => (plain U u).2
  have base {z} (i : z ∈ ⋃₀ 𝒜) : z.base ∈ A.set ν := let ⟨_, _, _, l⟩ := inner; (l i).1
  have tan (H) (t : H ∈ tangents (m := m) V w b) : (∀ U ∈ 𝒜, IsWeight U H) ∧ ∀ (γ : Matrix.SpecialLinearGroup (Fin (m + 1)) ℚ_[SteinbergRankThree.Datum.ℓ]) z, H (γ • z) = H z := by
    obtain rfl | ⟨c, -, rfl⟩ := t
    exacts [⟨fun U u => (plain U u).1.isWeight (plain U u).2 pos.le nef, weight_smul⟩, ⟨fun U u => ((plain U u).1.isWeight (plain U u).2 le_rfl (b := b.erase c) fun r l =>
      nef r (by classical rw [Finsupp.erase_apply] at l; split at l <;> linarith)).add (.const _), by simp [weight_smul]⟩]
  obtain ⟨B, bound, B0⟩ := (((((V.finite_toSet.image _).insert _).eventually_all (I := tangents V w b)).2 fun H t => fin.eventually_all.2 fun U u =>
    let ⟨B, h⟩ := ((tan H t).1 U u).bdd; (eventually_ge_atTop B).mono fun _ l z i => (h z i).trans l).and (eventually_gt_atTop 0)).exists
  have int : Interior A' (coords m) (⋃₀ 𝒜) := let ⟨b, c, p, l⟩ := inner; ⟨γ, pγ, b, c, p, fun _ i => ⟨wide (l i).1, (l i).2⟩⟩
  have inv (γ : Matrix.SpecialLinearGroup (Fin (m + 1)) ℚ_[SteinbergRankThree.Datum.ℓ]) (z : Pt (m + 1)) : weight w b (γ • z) - u₀ = weight w b z - u₀ := by rw [weight_smul]
  have lu := le_abs_self u₀
  refine ⟨_, int, (barrier w b (by linarith) suits heavy).mono fun list barrier Y' sub R dZ => ?_⟩
  filter_upwards [eventually_fraction (Ψ := (weight w b · - u₀)) (B := B + |u₀|) (Θ := (N + 1) * Θ) fin (fun U u => ⟨(plain U u).1, ((tan _ (.inl rfl)).1 U u).add (.const _)⟩) int sub
    (fun z ⟨U, u, i⟩ => by grw [abs_sub, bound _ (.inl rfl) U u z i]) (by positivity) (by positivity) s0, Stokes.Make.eventually_region int 0,
    Stokes.Make.of_radius (fin.eventually_all.2 fun U u => ((plain U u).1.isWeight (plain U u).2 pos.le nef₁).eventually (plain U u).1.affinoid)]
    with T frac ⟨reg, _⟩ same S U r d sol supp radius pd thick confined θ hθ x home iK M inst
  replace steep {z} (i : z ∈ ⋃₀ 𝒜) := steep z (base i)
  have eqn {z b u} (i : z ∈ ⋃₀ 𝒜) := level_eq (w := w) (b := b) (a := u) (inner.1.log_ne i)
  obtain ⟨X, rank, eq, reads⟩ := frac Q dZ (sol.off.mono (by sites)) sol.cut sol.isSection ((sol.le.onto reg).weaken fun z i => Leaf.negPower_anti (eqn i ▸ (steep i).1))
  simp +contextual only [eqn] at steep
  have deep {z g} (j : z ∈ ⋃₀ 𝒜) (i : g ∈ o.home) : Deep (-(weight w b₁ z - u₁)) (X.b g z) := let ⟨W, u, k⟩ := id j; one_mul (X.b g z) ▸ (reads _ _ le_rfl le_rfl g i z j).2 1 _ .one (by
    rw [Setting.left_one]
    exact sol.le.mono (subset_univ _) (fun y d => reg ⟨W, u, (same W u z k y d).1⟩) fun y d => by rw [eqn ⟨W, u, (same W u z k y d).1⟩, (same W u z k y d).2])
  replace reads := reads U r supp radius
  have t0 := hθ.1
  have depth : (N + 1) * θ ∈ Ioc 0 ((N + 1) * Θ) := ⟨by positivity, by grw [hθ.2]⟩
  have Nθ := mul_pos N0 t0; have κθ := mul_nonneg k0 depth.1.le; have βθ := mul_pos hβ.1 t0; have sC := mul_nonneg s0.le z₁; have sC' := mul_nonneg s0.le z₂
  have hull₁ := sUnion_subset fun U u => (a₁.plain _ q₁ U u).2.2; have hull₂ := sUnion_subset fun U u => (a₂.plain _ q₂ U u).2.2
  have j₁ := sUnion_mono i₁; have j₂ := sUnion_mono i₂
  have crude {Y C F x} (sub : Y ⊆ ⋃₀ 𝒜) (p : 0 ≤ F) (old : ∀ z ∈ Y, ∀ g, ∀ M ∈ Q.inst C ((N + 1) * θ) g z, cost M ((N + 1) * θ) Q.old ≤ F) (l : x ∈ Icc 0 ((N + 1) * θ)) (z) :
      X.sup Y C ((N + 1) * θ) (x - (N + 1) * θ) z ≤ F + x ∧ (z.base ∉ A.set μ → X.sup Y C ((N + 1) * θ) (x - (N + 1) * θ) z ≤ F) :=
    ⟨(reads.sup_le (t := 0) dZ sub p old (sub_nonpos.2 l.2) (by simpa using l.1) fun _ j _ i => (deep (sub j) i).mono (by linarith [(steep (sub j)).1])).trans (by simp), fun n =>
      (reads.sup_le (t := x) dZ sub p old (sub_nonpos.2 l.2) (by simp) fun _ j _ i => (deep (sub j) i).mono (by linarith [(steep (sub j)).2 (by simpa), l.2, depth.2])).trans (by simp)⟩
  have crude₁ {x} := crude (x := x) j₁ (add_nonneg κθ f₁) fun z i g => old₁ z ⟨hull₁ i, dom z (base (j₁ i))⟩ g _ depth.1
  have crude₂ := crude (x := θ) j₂ (add_nonneg κθ f₂) (fun z i g => old₂ z ⟨hull₂ i, dom z (base (j₂ i))⟩ g _ depth.1) ⟨t0.le, by linarith⟩
  replace ctl₁ := ctl₁ Q q c₁ q₁ _ hull₁
  have abs := le_abs_self F₀; have abs' := abs_nonneg F₀
  have first := barrier (f := X.sup (⋃₀ a₁.charts c₁) C₁ ((N + 1) * θ)) (x₀ := θ) (M := κ * ((N + 1) * θ) + E₁) (t := X.rank⁻¹) (θ := (N + 1) * θ) pd thick
  have mem := a₂.covers c₂ q₂ (Schwarz.zone_subset sub₂ lK ⟨iK, zK iK⟩)
  have fill := X.fill (t := weight w b x.2.1 - u₀ - (θ - (N + 1) * θ)) home (j₂ mem) (Q.ball_le inst) depth.2
  have top := X.le_sup (γ := 1) (z := x.2.1) (y := θ - (N + 1) * θ) j₂ depth (by linarith) home (by simpa using mem) (by simpa using Q.mono lC inst)
  rw [map_one, one_smul, Fraction.cost, div_le_iff₀' X.pos] at top
  rw [← rank, ← (eq x home (j₂ mem)).1, ← (eq x home (j₂ mem)).2, show N * θ - level w b u₀ x.2.1 = weight w b x.2.1 - u₀ - (θ - (N + 1) * θ) by rw [eqn (j₂ mem)]; ring]
  grw [fill, top, mul_comm Q.scale, ← mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_of_le_sub_right ?_) X.pos.le
  obtain small | large := le_total θ (max w 2); · linarith [(crude₂ x.2.1).1]
  obtain ⟨lw, two⟩ := max_le_iff.1 large
  replace first := first lw rfl depth.2 (fun _ γ _ => X.sup_smul γ) (fun H t y l W i zone int => ((X.rough j₁ depth ctl₁ i₁ inv z₁ s0 (H := (H · - (y + u₀))) le_rfl l₁
    (fun U u => ⟨((tan H t).1 U (i₁ u)).add (.const _), fun z i => by linarith [neg_le_of_abs_le (bound H t U (i₁ u) z i)]⟩) (by simp [(tan H t).2])
    (fun z i => by linarith [int z i]) (a₁.reach c₁ q₁ W i zone)).add (.const (X.rank⁻¹ * u₀)) (by linarith)).congr fun z _ => by
      rw [← sub_sub, sub_sub_sub_cancel_right]; ring)
    fun t i z => have c := crude₁ ⟨t0.le.trans i.1, i.2⟩ z; ⟨by linarith [c.1], fun zone => Or.rec (fun tube => (X.sup_le j₁ depth ctl₁ i₁ inv z₁ s0
      (M := κ * ((N + 1) * θ) + |F₀| + 2) (sub_nonpos.2 i.2) (by linarith) fun g => by
        obtain ⟨γ, o, j, R, -, off, cheap, low⟩ := confined t ⟨two.trans i.1, i.2.trans depth.2⟩ z tube g
        replace j := a₁.covers c₁ q₁ ⟨.inr j, (Leaf.Grids.zone_steady ..).2 _ z zone⟩
        exact ⟨γ, o, j, fun M n => (reads.cost_colength_le_of_confined (t := t - 2) dZ o (j₁ j) n off (((reads _ o _ (j₁ j)).2 _ _ (.sub .one off) low).mono
          (by linarith [(steep (j₁ j)).1, weight_smul (w := w) (b := b₁) (L.toSL γ) z,
            level_eq (w := w) (b := b₁) (a := u₁) (Stokes.log_ne_of_mem zone.1 le_rfl)])) (sub_nonpos.2 i.2) (by linarith)).trans (by linarith [cheap _ depth M n])⟩).trans (by linarith))
      fun n => by linarith [c.2 n]⟩
  choose! F prim generic using fun c i => Schwarz.exists_piece _ (generic c i)
  refine (maxim (w := w) (t := X.rank⁻¹) (f := X.sup (⋃₀ a₂.charts c₂) C₂ ((N + 1) * θ) (θ - (N + 1) * θ)) (L := κ * ((N + 1) * θ) + E₁ + F₂ + β * θ + (Q.scale * C₂ + Q.scale)) suits prim
    (forall_mem_range.2 fun γ _ => X.sup_smul γ) (fun W i zone => ?_) (fun z => (Real.sSup_le (X.le_of_mem_leafColengthSetCost j₂ depth (by linarith)) depth.1.le).trans (by linarith [depth.2]))
    (fun z i => Or.rec (fun n => ?_) fun ⟨c, j, k⟩ => ?_) _ ⟨iK, zK iK⟩).trans (by linarith [le_max_right w 2])
  · exact ((X.rough j₂ depth (ctl₂ Q q c₂ q₂ _ hull₂) i₂ inv z₂ s0 (H := (weight w b · + (N * θ - u₀))) le_rfl l₂ (fun U u => ⟨((tan _ (.inl rfl)).1 U (i₂ u)).add (.const _),
      fun z i => by linarith [neg_le_of_abs_le (bound _ (.inl rfl) U (i₂ u) z i)]⟩) (by simp [weight_smul]) (fun _ _ => by linarith) (a₂.reach c₂ q₂ W i zone)).add
      (.const (-(X.rank⁻¹ * (N * θ - u₀)))) (by linarith)).congr fun z _ => by rw [show weight w b z - u₀ - (weight w b z + (N * θ - u₀)) = θ - (N + 1) * θ by ring]; ring
  · linarith [(crude₂ z).2 n]
  obtain ⟨γ, u⟩ := generic c j k i.2.1
  rw [← X.sup_smul γ]
  refine (X.sup_le j₂ depth (ctl Q q c₁ q₁ _ hull₂) i₁ inv z₂ s0 (M := κ * ((N + 1) * θ) + E₁ + β * θ) (by linarith) (by linarith) fun g => ?_).trans (by linarith)
  obtain ⟨δ, o, W, w, a⟩ := a₁.reach c₁ q₁ _ (singleton_fine a₁.fine (.inl (sub₁ u).1)) (singleton_subset_iff.2 (Schwarz.zone_subset le_rfl lr (sub₁ u)).2) g
  have j := mem_sUnion_of_mem (t := W) (subset_of_around a rfl) w
  exact ⟨δ, o, j, fun M n => (X.le_sup j₁ depth (by linarith) o j (Q.mono l₁ n)).trans (first _ u)⟩

end SteinbergForms.Filling.Chow
