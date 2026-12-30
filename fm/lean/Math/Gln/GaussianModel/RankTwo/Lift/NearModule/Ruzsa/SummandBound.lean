import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.Cancellation
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.Hall
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.FrameParameters

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Heights Points Set ValuedField Fixed

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {V : Set Lattices.Lat} {e τ κ θ A A' : ℝ} {T : Form 𝓛} {π : Params E} {𝒜 : Finset (Fin 2 → ℝ)}

variable (V 𝒜) in
structure Params.Lifted (π : Params E) (κ : ℝ) (T : Form 𝓛) (u : MainLog) (Y' : 𝓛.K.Sub Unit) : Prop where
  leg : u ∈ legBox 0 π.u₀
  le : Y' ≤ 𝓛.emb u T.N
  balanced : (T.space u).toSample₂.BalancedAt 𝓛.Q.w π.θ π.ε (4 * κ)
  core : ∃ O Y W, Disjoint used O.sites ∧ IsCore 𝓛.Q.w π.θ π.ε κ (T.space u) O Y W ∧ Cancels (used ∪ T.sites) (rk W) Y Y' ∧ ∀ a ∈ 𝒜, π.HasDisjointFrame V T u O Y a

structure Zones where
  (own spare extra : Set Site)
  countable : own.Countable ∧ spare.Countable ∧ extra.Countable
  infinite : spare.Infinite ∧ (extra \ own).Infinite
  disjoint : Disjoint own spare
  subset : own ∪ spare ∪ extra ⊆ used

abbrev Zones.all (z : Zones) : Set Site := z.own ∪ z.spare ∪ z.extra

theorem Zones.values_subset (z : Zones) : z.own ∪ z.extra ⊆ z.all := union_subset_union_left _ subset_union_left

set_option maxHeartbeats 800000 in
theorem Params.HasKernelBlockPair.fills {i a a' X X' R} {z z' : Zones} (h : π.HasKernelBlockPair 𝓛 V i e A a X X' z.own) (h' : π.HasKernelBlockPair 𝓛 V (!i) e A' a' X' X z'.own)
    (base : π.IsBase κ T) (d : Disjoint z.all z'.all) (m : a ∈ 𝒜) (m' : a' ∈ 𝒜) (le : R ≤ T.N) (oR : On (T.sites ∪ z.own ∪ z'.own) R) (x0 : 0 < 1 - rk X)
    (x1 : 0 < 1 - rk X') (A0 : 0 < A) (A1 : 0 < A') (p : 0 < π.θ) (t0 : 0 < τ) (t1 : τ ≤ 1) (e0 : 0 ≤ e) (e1 : π.ε ≤ e) (small : e ≤ (τ ^ 2 / 5) ^ 2) :
    ∃ Γ Γ' : E.Sub Unit, (𝓛.neutral Γ ∧ On (z.own ∪ z.spare) Γ ∧ rk Γ ≤ A * (1 - rk X)) ∧
      (𝓛.neutral Γ' ∧ On (z'.own ∪ z'.spare) Γ' ∧ rk Γ' ≤ A' / 2 * (1 - rk X')) ∧
      ∀ ⦃u Y F F'⦄, π.Lifted V 𝒜 κ T u Y → Copy 𝓛 u ⊤ X F ∧ F.sites = z.own ∪ z.extra → Copy 𝓛 u ⊤ X' F' ∧ F'.sites = z'.own ∪ z'.extra →
        ∀ ⦃N⦄, T.space u * F * F' = N → N.IsRel 𝓛.Q.w (𝓛.emb u R) (e / 2) (A * A' * κ) → ∃ J, Full N J ∧
          N.share 𝓛.Q.w (depthOn π.θ (planeSide 𝓛 V i)ᶜ) J ≤ π.θ * e ∧
          A * A' * κ * N.rank * π.θ * (𝓛.Q.w.prob (planeSide 𝓛 V i) - 23 * τ) ≤ len (lat (Y ⊓ 𝓛.emb u (Γ ⊓ Γ')) ⊓ J) (N.zero π.θ (𝓛.emb u R)) := by
  obtain ⟨⟨R₁, le₁, o₁, w⟩, R', -, -, w'⟩ := And.intro (h base) (h' base)
  have κ0 := base.frame.pos; have r0 : 0 < T.rank := (base.copy 0).valid.rank_pos; have cT : T.sites.Countable := (base.copy 0).valid.countable
  have off := base.off; have s := z.subset; have s' := z'.subset
  dsimp only [Zones.all] at d
  have offT := off.mono_left (union_subset s s')
  obtain ⟨Γ, n, oΓ, rank, g⟩ := exists_general 𝓛 (R := R₁) (η := τ * (2 * κ * T.rank)) z.countable.1 z.countable.2.1 cT z.infinite.1
    (by sites [z.disjoint]) (by sites) (by sites) A0 x0 (by positivity)
  obtain ⟨Γ', n', oΓ', rank', g'⟩ := exists_general 𝓛 (R := R ⊔ R₁) (η := τ * (2 * A * κ * T.rank * (1 - rk X))) z'.countable.1 z'.countable.2.1
    (cT.union z.countable.1) z'.infinite.1 (by sites [z'.disjoint]) (by sites) (by sites) (half_pos A1) x1 (by positivity)
  refine ⟨Γ, Γ', ⟨n, oΓ, rank⟩, ⟨n', oΓ', rank'⟩, ?_⟩
  rintro u Y' F F' ⟨leg, le', bal, O, Y, W, offO, core, cancel, later⟩ ⟨f, eF⟩ ⟨f', eF'⟩ _ rfl r
  have sF : F.sites ⊆ z.all := eF ▸ z.values_subset
  have sF' : F'.sites ⊆ z'.all := eF' ▸ z'.values_subset
  have dF := d.mono sF sF'; have sub' := union_subset (sF.trans s) (sF'.trans s'); have offO' := off.union_right offO
  obtain ⟨C, μ, w, half⟩ := w leg bal offO core.part (later a m) f f' (eF ▸ subset_union_left) sub' dF
  obtain ⟨C', μ', w', -⟩ := w' leg bal offO core.part (later a' m') f' f (eF' ▸ subset_union_left) (union_comm .. ▸ sub') dF.symm
  have := r.valid.rank_pos; have := f'.valid.rank_pos; have := core.pos; have := core.frame.rank_pos
  have r₂ : (T.space u * F * F').IsRel 𝓛.Q.w (𝓛.emb u (R ⊔ R₁)) e (A * A' * κ) := by
    rw [(𝓛.emb u).map_sup]
    refine ⟨r.valid, Class.sup _ r.on_sites (On.inl w.rel.on_sites), (excess_mono₃ le_rfl le_sup_left).trans (r.exc_le.trans (by gcongr; linarith)), ?_⟩
    have d : Disjoint (T.space u * F).sites F'.sites := disjoint_union_left.2 ⟨w'.off.mono_left subset_union_left, dF⟩
    have eq (z) := excess_inf_sup_of_on_compl₂ w.rel.on_sites (w.rel.valid.kernel_on z) (On.compl f'.valid.source_on d) (On.compl (f'.valid.kernel_on z) d)
    simp only [f'.valid.rank_eq] at eq; simp only [w'.source, inf_top_eq] at eq
    have eq : 𝓛.Q.w.share (T.space u * F * F').kernel (𝓛.emb u R₁) = 𝓛.Q.w.share (T.space u * F).kernel (𝓛.emb u R₁) * F'.rank :=
      (congrArg _ (funext eq)).trans (Weight.mul_const ..)
    have k := r.share_le
    rw [Space.mul_rank _ F'] at k ⊢
    linear_combination 𝓛.Q.w.share_sup_le (T.space u * F * F').kernel (𝓛.emb u R) (𝓛.emb u R₁) + k + eq + F'.rank * half
  obtain ⟨J, full, sJ, k⟩ := IsCore.fills (S := z.all) (S' := z'.all) { core with hull := fun I i w => le_trans (by gcongr) (core.hull I i w) } w p κ0 t0
    (planeSide_not (𝓛 := 𝓛) (V := V) i ▸ w') dF (f.rank ▸ g' u F' _ f'.rank ((off.mono_left (sF'.trans s')).union_right (dF.symm.mono_right (eF ▸ subset_union_left)))
    subset_union_left) ((offO'.mono_left s').union_right (d.symm.mono_right sF)) r₂
    ((𝓛.emb u).mono (sup_le le le₁)) t1 e0 (g u F _ f.rank (off.mono_left (sF.trans s)) subset_union_left)
    (((offO'.mono_left s).union_right (d.mono_right sF')).union_right d)
    ((𝓛.emb u).mono le_sup_right) small
  refine ⟨J, full, sJ, ?_⟩
  have source : (T.space u * F * F').source = 𝓛.emb u T.N := by simp [w.source, w'.source]
  have sites : (T.space u * F * F').sites ⊆ used ∪ T.sites := by rw [union_comm, mul_assoc]; exact union_subset_union_right _ sub'
  have oG : On (used ∪ T.sites) (𝓛.emb u (Γ ⊓ Γ')) := (𝓛.emb u).on (On.inl (Class.inf _ (On.mono (On.inl oΓ) s) (On.mono (On.inl oΓ') s')))
  have oJ := Lies.mono full.lies sites
  have oM : Lies (used ∪ T.sites) (modulo π.θ (𝓛.emb u R)) := Class.sup _ (lies_sub.2 (On.mono r.on_sites sites)) (by simp)
  have wJ : lat (𝓛.emb u T.N) ≲ J := source ▸ full.within
  have y : lat Y ≤ lat (𝓛.emb u T.N) := core.le_inf.trans inf_le_left
  have y' := lat_mono le'
  rw [← (𝓛.emb u).map_inf] at k
  rw [← len_modulo (source ▸ (𝓛.emb u).mono le) (inf_le_of_right_le full.le), lat, Hom.map_inf, inf_right_comm (sub Y'), ← lat]
  replace k := k.trans (len_mono_right _ (sup_le_sup_right (sub.mono ((𝓛.emb u).mono le_sup_left)) _))
  have c := cancel oG (Class.inf _ oJ oM) (by within)
  rw [len_inf_eq _ J (modulo π.θ (𝓛.emb u R)), len_inf_eq _ J (modulo π.θ (𝓛.emb u R)), cancel oG oJ (by within), add_div, add_right_inj] at c
  rwa [c, le_div_iff₀' core.pos]

theorem lenShare_le_whole {K : Lin} [Tensor K] [ValuedField K] {P : Type} (v : Weight P) {N : Space K P} (n : N.Valid) {a b : P → K.Sub Unit} {I}
    (i : I ≤ N.lat) (oa : ∀ z, On N.sitesᶜ (a z)) (ob : ∀ z, On N.sitesᶜ (b z)) (p : 0 ≤ θ) :
    v.lenShare (vanish N.lat (fun z => N.kernel z ⊔ a z) fun _ => θ) I ≤
      v.lenShare (fun z => modulo θ (N.source ⊓ N.kernel z ⊔ b z)) I + θ * N.rank * v fun z => dist (a z) (b z) := by
  rw [Weight.lenShare, Weight.lenShare, ← v.const_mul, ← v.map_add]
  refine v.mono (fun z => ?_) (ValuedField.bdd_len ..) ((ValuedField.bdd_len ..).add (by fun_prop))
  have k := excess_source_inf_kernel_sup_eq_rank_mul n z (ob z) (oa z)
  rw [Hulls.excess_inf_right_of_le₂ inf_le_left] at k
  have l : I ⊓ modulo θ (N.source ⊓ N.kernel z ⊔ b z) ≤ lat (N.source ⊓ (N.kernel z ⊔ b z)) ⊔ twist θ N.lat := by
    rw [lat, Hom.map_inf, inf_right_comm, ← lat, inf_sup_assoc_of_le _ (twist_le (lat N.source) p)]
    refine le_inf (inf_le_of_left_le i) ((inf_le_inf_right _ (i.trans inf_le_left)).trans ((inf_modulo_le θ inf_le_left (by sites [n.source_on])).trans ?_))
    exact sup_le_sup_right (sub.mono (sup_le_sup_right inf_le_right _)) _
  have le : lat (N.source ⊓ (N.kernel z ⊔ b z)) ≤ N.lat := lat_mono inf_le_left
  have := n.rank_pos
  rw [ValuedField.vanish]
  grw [len_triangle I (I ⊓ modulo θ (N.source ⊓ N.kernel z ⊔ b z)) _, len_inf, len_mono_left l _, len_sup_of_le le_sup_left,
    len_mono_right (lat _) (sup_le_sup_right ((twist θ).mono le) _), len_target _ _ p, span_lat, k, excess_le_dist₂, dist_comm, mul_assoc]

end RankTwoForms.Lift.Near
