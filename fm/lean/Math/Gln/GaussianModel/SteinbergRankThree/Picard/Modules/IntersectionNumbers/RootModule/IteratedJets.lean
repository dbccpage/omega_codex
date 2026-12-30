import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.JetLayers

namespace SteinbergRankThree.Picard.Modules.Lower

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

theorem eventually_forall_mem {α β : Type*} [TopologicalSpace β] {f : Filter α} {K : Set β} {r : α → β → Prop} (c : IsCompact K)
    (l : ∀ b ∈ K, ∀ᶠ y in f ×ˢ 𝓝 b, r y.1 y.2) : ∀ᶠ a in f, ∀ b ∈ K, r a b :=
  (Eventually.curry (c.mem_prod_nhdsSet_of_forall l)).mono fun _ => Eventually.self_of_nhdsSet

variable {Ω : Lin} [Tensor Ω] {N A B W : Ω.Sub Unit} {k F : SubField Ω} {M : Sys Ω} {Λ ε : ℝ} {Q : Set Site}

theorem hull_le_add (n : k N) (m : M.Over k F) (l : 0 ≤ Λ) (p : 0 < exc N A) (e : exc N B = exc N A) (d : exc B A ≤ ε * exc N A) :
    (M * sys N A).hull k Λ ≤ (M * sys N B).hull k Λ + ε * Λ := by
  have := m.pos
  simp only [mul_comm M, Sys.hull_eq_div, Sys.rank_mul, Sys.rank_sys, e]
  grw [Sys.mul_le_add_inf n m.source l A B, inf_le_right (a := N), d]
  apply le_of_eq; field_simp

variable [Complete Ω]

theorem deficit_le (r : k.Rich) (cw : k W) (z : W ≠ ⊥) (cn : k N) (w : On Qᶜ W) (n : On Q N) (a : On Q A) (i : A ≤ B) (m : M.Over k F) (l : 0 ≤ Λ) :
    exc (W ⊓ N) B * (Λ - (M * sys (W ⊓ N) B).hull k Λ) ≤ exc N A * rk W * (Λ - (M * sys N A).hull k Λ) := by
  have h := Sys.deficit_mul_quot (Class.inf _ cn cw) m l i
  have e := sys_mul n a w (Class.bot _)
  rw [sup_bot_eq] at e
  rwa [excess_inf_eq_mul_rk₂ n a w, ← e, mul_right_comm (sys N A), Sys.hull_mul_const r (Sys.source_mem_mul (Sys.source_mem_sys.2 cn) m.source) (Sys.over_const cw z) l,
    inf_comm, mul_comm _ M, mul_comm _ M] at h

variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {T p q : Frame Ω G P} {E : Profile G} {g : G} {K : Set G}

theorem act_K (m : T ∈ v.frames) (g : G) (β) : v.act g (T.K v.pt β) = (T.translate g).K v.pt ((Scaling.inner g).app β) := by
  rw [v.act_K g m, T.K_smul, T.translate_K]; congr 1; ext; simp

theorem act_jets (m : T ∈ v.frames) (f : S.Fits T E) (f' : S.Fits T ((Scaling.inner g).app E)) (a : v.dom T A) :
    v.act g (v.jets T E A) = v.jets (T.translate g) ((Scaling.inner g).app E) (v.act g A) :=
  v.emb_jets m f (v.act g).toPartialRankEmbedding _ (v.translate_mem m g) (f'.translate g) (act_K v m g) (Surface.Var.Map.act v g).const (fun a => v.dom_act a g) a

theorem moved_sys (n : v.const N) (a : v.field A) (g : G) : moved v g (sys N A) = sys N (v.act g A) :=
  (Sys.map_sys _ (v.const_le n) a).trans (congrArg (sys · _) (v.act_const g n))

theorem excess_act_of_const (n : v.const N) (a : v.field A) (g : G) : exc N (v.act g A) = exc N A :=
  (congrArg (exc · _) (v.act_const g n)).symm.trans (PartialRankEmbedding.exc_apply_apply _ (v.const_le n) a)

theorem over_act (x : (sys N A).Over v.const v.field) (g : G) : (sys N (v.act g A)).Over v.const v.field :=
  let ⟨n, a, p⟩ := Sys.over_sys.1 x; Sys.over_sys.2 ⟨n, v.act.mem g a, excess_act_of_const v n a g ▸ p⟩

theorem excess_space_inf_jets (m : T ∈ v.frames) (f : S.Fits T E) (a : v.dom T A) (c : v.const N) (n : On T.sitesᶜ N) :
    exc (T.space ⊓ N) (v.jets T E A) = T.unit * E.area * exc N A := by simpa [inf_comm] using v.excess_inf_space_jets₂ m f a c n

theorem over_jets (m : T ∈ v.frames) (f : S.Fits T E) (z : E ≠ 0) (x : (sys N A).Over v.const v.field) (n : On T.sitesᶜ N) (a : On T.sitesᶜ A) :
    (sys (T.space ⊓ N) (v.jets T E A)).Over v.const v.field :=
  let ⟨cn, fa, p⟩ := Sys.over_sys.1 x
  Sys.over_sys.2 ⟨Class.inf _ (v.const_space m) cn, v.field_jets m f ⟨fa, a⟩, excess_space_inf_jets v m f ⟨fa, a⟩ cn n ▸ mul_pos (mul_pos T.unit_pos (Divisor.area_pos.2 z)) p⟩

theorem thin_le_hull_act (c : IsCompact K) (m : p ∈ v.frames) (m' : q ∈ v.frames) (f : S.Fits p E)
    (f' : ∀ h ∈ K, S.Fits p ((Scaling.inner h).app E) ∧ S.Fits q ((Scaling.inner h).app E)) (z : E ≠ 0) (x : (sys N A).Over v.const v.field)
    (n : On p.sitesᶜ N) (a : On p.sitesᶜ A) (e : 0 < ε) : ∀ᶠ α in thin G, ∀ h ∈ K, ∀ M : Sys Ω, M.Over v.const v.field → ∀ Λ ≥ 0, ∀ c,
      (∀ g ∈ tsupport E, ∀ h ∈ K, c ≤ (M * moved v (g * h) (sys N A)).hull v.const Λ) →
        c - 2 * ε * Λ ≤ (M * v.pad q α * sys (p.space ⊓ N) (v.act h (v.jets p E A))).hull v.const Λ := by
  obtain ⟨cn, fa, -⟩ := Sys.over_sys.1 x
  obtain ⟨cb, fb, pos⟩ := Sys.over_sys.1 (over_jets v m f z x n a)
  refine eventually_forall_mem c fun h i => ?_
  have late := thin_le_hull_jets v (v.translate_mem m h) m' ((f' h i).1.translate h) (f' h i).2 (Divisor.area_pos.1 (by simpa using Divisor.area_pos.2 z))
    (over_act v x h) n (v.dom_act ⟨fa, a⟩ h).2 e
  filter_upwards [(late.and ((S.thin_fits (v.subset m')).and thin_ne_zero)).prod_mk
    (Metric.tendsto_nhds.1 ((v.act.continuous fb).tendsto h) _ (mul_pos e pos))] with ⟨α, h'⟩ ⟨⟨late, fq, za⟩, d⟩ M y Λ l c k
  have late := late M y Λ l c fun g s => by
    obtain ⟨y, t, rfl⟩ := (Scaling.tsupport_app ..).le s
    simpa [moved_sys v cn fa, moved_sys v cn (v.act.mem h fa), ← v.act.mul_apply _ _ fa, mul_assoc] using k y t h i
  rw [← act_jets v m f (f' h i).1 ⟨fa, a⟩, ← mul_assoc, Frame.translate_space] at late
  have := hull_le_add (A := v.act h (v.jets p E A)) (B := v.act h' (v.jets p E A)) (ε := ε) cb (y.mul (v.over_pad m' fq za)) l
  simp only [excess_act_of_const v cb fb] at this
  linarith [this pos trivial ((excess_le_dist₂ ..).trans d.le)]

end SteinbergRankThree.Picard.Modules.Lower
