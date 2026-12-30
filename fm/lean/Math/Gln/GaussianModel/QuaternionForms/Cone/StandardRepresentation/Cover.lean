import Gln.GaussianModel.QuaternionForms.Cone.StandardRepresentation.FramedLattices

noncomputable section
namespace QuaternionForms.Half
open GaussianFoundations.Laurent.Label (mapOn imageOn exists_preimageOn)
open GaussianFoundations.Laurent Set Function Filter Topology
variable {A D₀ F D : Type} [VField A] [VComplete A] [Group D₀] [TopologicalSpace D₀] [MeasurableSpace D₀] [Scaled D₀] {S₀ : Scaling A D₀} (W : Ref S₀)
  [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] (S : Scaling F D) {M : Lattices A F}
  (const : ∀ q, (M.const q : F) ∈ consts F)
include const

theorem isConj_monodromy {L : Type} [OpField L] {φ : F →ₒ L} {u} (h : ((M.cover W).image φ).Solves u) {σ} {τ g g' : L →ₒ L} {s t}
    (e : τ.comp φ = φ.comp (S σ)) (c : g.comp τ = τ.comp g') (fix : g.comp φ = φ) (x : imageOn u g = turn u s) (y : imageOn u g' = turn u t) : IsConj t s := by
  have p : Scales _ (S σ) := ⟨expPosition_pos σ, S.v_apply σ⟩
  obtain ⟨r, f⟩ := ((Lattices.isIso W (M := M) (N := M.map p) (by ext q; exact S.const σ (const q))).image φ).exists_turn (w := imageOn u τ) h <| Cover.solves_iff.2 <| by
    rw [← image_ratio, ← Cover.solves_iff.1 h]
    exact congr(Link.image $(Lattices.link_map (W := W) (Eq.refl M.const) p) φ).trans congr((M.link W M).image $e.symm)
  have k := congr(Link.image $f g)
  rw [Link.image_image, fix, f, image_ratio, image_turn, x, show imageOn (imageOn u τ) g = imageOn (imageOn u g') τ from congrArg (imageOn u) c, y, image_turn] at k
  have : r⁻¹ * s * r = t := (ratio_turn (u := turn u r) (w := imageOn u τ)).1 (by simpa [mul_assoc] using k.symm)
  exact isConj_iff.2 ⟨r, by simp [← this, mul_assoc]⟩

theorem exists_covering : ∃ (N : S.Covering) (u : _), ((M.cover W).image N.φ.toOpHom).Solves u := by
  obtain ⟨f, u, m⟩ := (M.cover W).exists_hom
  have : CompactSpace f.1.range := isCompact_iff_compactSpace.1 (isCompact_range f.continuous)
  have : SecondCountableTopology f.1.range := inferInstanceAs (SecondCountableTopology (range f))
  let f' : _ →ₜ* f.1.range := ⟨f.1.rangeRestrict, f.continuous.subtype_mk _⟩
  have onto : Surjective f' := f.1.rangeRestrict_surjective
  obtain ⟨L, _, i, j, ρ, ji, o, eq, mem⟩ := m.galois.exists_quotient f' onto
  have moves (d) : imageOn u (AlgClosure.action F d) = turn u (f d) := DFunLike.ext _ _ (m.moves d)
  have one (d) : f' d = 1 ↔ f d = 1 := Subtype.ext_iff
  obtain ⟨w, rfl⟩ := exists_preimageOn (φ := j) (v := u) fun a B => (mem _).2 fun d e => by simpa [(one d).1 e] using congrArg (· a B) (moves d)
  have solves : ((M.cover W).image i).Solves w := Cover.solves_iff.2 <| (Link.image_inj j).1 <|
    congr((M.link W M).image $ji).trans ((Cover.solves_iff.1 m.solves).trans (image_ratio j).symm)
  have turns : ∀ g, imageOn w (ρ g) = turn w g := onto.forall.2 fun d => DFunLike.ext _ _ fun a => Label.ext fun B _ =>
    j.injective ((eq ..).trans (congrArg (· a B) ((moves d).trans (image_turn j).symm)))
  have cover : IsCover S i := by
    refine isCover_of_small o (fun g e => Subtype.ext ((ratio_turn (u := w) (w := w)).1 ?_)) (fun σ => ?_) fun V n => ?_
    · rw [← turns, show ρ g = .id L from OpHom.ext e]; exact congrArg _ turn_one
    · obtain ⟨τ, -, e⟩ := m.galois.exists_extension (α := S σ) fun a => ⟨S σ⁻¹ a, by simp⟩
      obtain ⟨τ', k⟩ := OpHom.exists_factor (τ.comp j) j fun a => (mem _).2 fun d z => by
        have fix : (AlgClosure.action F d).comp (AlgClosure.emb F) = _ := OpHom.ext (m.galois.fixes d)
        obtain ⟨d', c⟩ := m.galois.conjugate τ ((AlgClosure.action F d).comp τ) ((congrArg (OpHom.comp _) e).trans ((congrArg (·.comp (S σ)) fix).trans e.symm))
        exact congr($c (j a)).trans (congrArg τ ((mem _).1 ⟨a, rfl⟩ d' ((one _).2
          (isConj_one_left.1 ((one d).1 z ▸ isConj_monodromy W S const m.solves e c fix (moves d) (moves d'))))))
      exact ⟨τ', fun a => j.injective ((k _).trans (by rw [← ji] at e; exact congr($e a)))⟩
    obtain ⟨ε, p, sub⟩ := Metric.mem_nhds_iff.1 n
    refine Metric.eventually_nhds_iff.2 ⟨ε, p, fun g l σ τ h e c => sub (lt_of_eq_of_lt ?_ l)⟩
    obtain ⟨r, k⟩ := isConj_iff.1 (isConj_monodromy W S const solves (OpHom.ext e) (OpHom.ext c) (OpHom.ext (o.fixes g)) (turns g) (turns h))
    change dist h.1.1 1 = dist g.1.1 1
    rw [← k, dist_eq_norm, dist_eq_norm, show (r * h.1 * r⁻¹).1 - 1 = r.1 * (h.1.1 - 1) * r.1⁻¹ by simp [mul_sub, sub_mul, ne_zero_of_mem_unit_sphere]]; simp
  obtain ⟨N, k, -, e⟩ := cover.exists_covering
  refine ⟨N, imageOn w k, Cover.solves_iff.2 ?_⟩
  rw [← image_ratio, ← Cover.solves_iff.1 solves]
  exact congrArg (M.link W M).image (show _ = k.comp i from (OpHom.ext e).symm)

end QuaternionForms.Half
