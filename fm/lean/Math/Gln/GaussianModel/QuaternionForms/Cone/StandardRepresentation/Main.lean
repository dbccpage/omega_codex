import Gln.GaussianModel.Foundations.Laurent.ArtinSchreier.Cover
import Gln.GaussianModel.QuaternionForms.Cone.LocalGroups
import Gln.GaussianModel.QuaternionForms.Cone.StandardRepresentation.Cover
import Gln.GaussianModel.QuaternionForms.Cone.StandardRepresentation.GenericPoints

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent.Label (mapOn imageOn exists_preimageOn)
open GaussianFoundations.Laurent Set Function Filter Half Cone
open GaussianFoundations (Flow)
open GaussianFoundations.Lie.S3 (I J)

theorem Half.hom_trivial {G : Type} [Group G] (P : Subgroup (G × S3)) (f : G →* S3) (onto : ∀ q, ∃ g, (g, q) ∈ P)
    (one : ∀ g, (g, 1) ∈ P ∨ (g, -1) ∈ P → f g = 1) {g q} (m : (g, q) ∈ P) : f g = 1 := by
  let N := (P ⊓ (f.comp (.fst _ _)).ker).map (.snd _ _)
  have : N.Normal := ⟨by
    rintro _ ⟨x, ⟨m, e : f _ = 1⟩, rfl⟩ q
    obtain ⟨g, k⟩ := onto q
    exact ⟨_, ⟨mul_mem (mul_mem k m) (P.inv_mem k), by simpa using e⟩, rfl⟩⟩
  obtain ⟨a, i⟩ := onto I
  obtain ⟨r, e⟩ := GaussianFoundations.Lie.S3.conj_of_re (a := I) (b := J) rfl
  obtain ⟨b, k⟩ := onto r
  have sq := one (a * a) (.inr ((show I * I = -1 by simp [GaussianFoundations.Lie.S3.ext_iff]) ▸ mul_mem i i))
  have top : N = ⊤ := by_contra fun n => absurd (GaussianFoundations.Lie.S3.normal N (a := I * J) n ⟨_, ⟨mul_mem i (mul_mem (mul_mem k i) (P.inv_mem k)),
    by obtain e | e := GaussianFoundations.Lie.S3.sq_eq_one (map_mul f .. ▸ sq) <;> simp [e]⟩, congrArg (I * ·) e⟩) (by simp [GaussianFoundations.Lie.S3.ext_iff])
  obtain ⟨⟨x, _⟩, ⟨k, e : f x = 1⟩, rfl⟩ := top.ge (Subgroup.mem_top q)
  simpa [e] using one (g * x⁻¹) (.inl (by simpa using mul_mem m (P.inv_mem k)))

namespace Translations
variable {K : Type} [CField K] {α : Translations K Flow.line} [α.Integral]

theorem HasSpin.exists_half_prime (k : α.HasSpin none) {o : α.Place} (C : o.Completion) {p : Nat.Primes} (h : o.IsOver p) : ∃ M : C.S.Covering, M.HasHalf := by
  obtain ⟨Z, X, κ, a, n, A, form, w, bad⟩ := k
  obtain ⟨o', h'⟩ := A.exists_place none
  obtain ⟨B⟩ := A.nonempty_completion o'
  obtain ⟨W, τ, z, ne⟩ : ∃ (W : Ref B.S) (τ : o'.D), pos τ = 0 ∧ W.Y.rot τ ≠ 1 := by
    obtain ⟨Y, y, -⟩ := B.disc.exists_obeys
    obtain ⟨D, μ, S, -, e⟩ := A.exists_splits h' B
    have l : Local none (μ none) _ _ := e ▸ B.local h' y
    have bot := l.bot S A.full A.crossing.choose_spec form w bad
    obtain ⟨g, im⟩ := l.image S A.full
    obtain ⟨τ, z, e⟩ := ((Y.image_of_bot bot _).symm.trans im).ge (show -1 ∈ _ by simp [Spin.mem_pin])
    exact ⟨⟨_, Y, y, bot, im ▸ Spin.span_pin⟩, τ, z, e.trans_ne (by norm_num [GaussianFoundations.Lie.S3.ext_iff])⟩
  obtain ⟨c₀, c, back⟩ : ∃ (c₀ : Const B.F →ₒ Const C.F) (c : Const C.F →ₒ Const B.F), ∀ q, c (c₀ q) = q := by
    obtain ⟨i, e⟩ := OpHom.exists_factor (X.i.comp (Const.incl K)) (Const.incl X.L) fun a => ⟨.mk _ (X.out.mem_consts.2 ⟨a, a.mem, rfl⟩), rfl⟩
    obtain ⟨j, s, -⟩ := (B.const.comp i).exists_inverse (B.surjective_const.comp fun a =>
      let ⟨b, m, f⟩ := X.out.mem_consts.1 a.mem; ⟨.mk b m, Const.ext ((e _).trans f)⟩)
    obtain ⟨l, -, t⟩ := C.const.exists_inverse C.surjective_const
    exact ⟨C.const.comp j, (B.const.comp i).comp l, fun q => (congrArg (B.const.comp i) congr($t (j q))).trans congr($s q)⟩
  obtain ⟨ρ, lat⟩ := exists_lattice B.disc.toSeriesSpace ((𝒪.ofConst C.F).comp c₀.toNHom)
  obtain ⟨act, copy⟩ := GaussianFoundations.Laurent.Schreier.exists_copies ρ
  let M : Lattices B.F C.F := ⟨_, act, fun a => let ⟨g, e⟩ := copy a; e ▸ lat.smul g⟩
  obtain ⟨N₀, u₀, self⟩ := Half.exists_covering W C.S (M := M) fun q => (c₀ q).mem
  obtain ⟨N, ⟨per, im⟩, j, e⟩ := ((eventually_image C h).and (eventually_ge_atTop N₀)).exists
  obtain ⟨u, solves⟩ : ∃ u, ((M.cover W).image N.φ.toOpHom).Solves u := ⟨imageOn u₀ j, Cover.solves_iff.2 <| by
    rw [← image_ratio, ← show j.comp N₀.φ.toOpHom = N.φ.toOpHom from OpHom.ext e]
    exact congrArg (Link.image · j) (Cover.solves_iff.1 self)⟩
  obtain ⟨Δ, Y, y⟩ := exists_obeys N
  refine ⟨N, Δ, Y, y, by_contra fun big => ?_⟩
  have := (Spot.cyclic per).discrete
  have := (Spot.cyclic h).discrete
  obtain ⟨f, m⟩ := solves.exists_monodromy N.covers.galois
  have top : Y.image (inertia _) = ⊤ := im Δ Y y
  have neg : -1 ∈ Y.H := by
    have := Subgroup.normalizer_eq_top_iff.1 (top_unique (top ▸ Y.image_le_normalizer (inertia _)))
    obtain ⟨q, m, n⟩ := Y.H.bot_or_exists_ne_one.resolve_left big
    by_cases t : Y.H = ⊤; exacts [t.ge trivial, (GaussianFoundations.Lie.S3.normal _ t m).resolve_left n ▸ m]
  obtain rfl : f = 1 := ContinuousMonoidHom.ext fun g => by
    refine hom_trivial (Y.graph.comap (N.π.gal.subtype.prodMap (.id S3))) f.1 (fun q => ?_) (fun g k => ?_) (g := g) (q := Y.rot g) (Y.rot_mem g)
    · obtain ⟨σ, z, m⟩ := Y.mem_image.1 (top.ge (Subgroup.mem_top q))
      exact ⟨⟨σ, o.pos_injective (by simpa using z)⟩, m⟩
    have z : pos g.1⁻¹ = 0 := (N.π.pos_map _).symm.trans ((congrArg pos g⁻¹.2).trans pos_one)
    let ι := (Hat.of N.L).comp N.φ
    have self : W.Differ (M.map ι.scales, imageOn u (Hat.of N.L).toOpHom) (M.map ι.scales, imageOn u (Hat.of N.L).toOpHom) 1 :=
      ⟨rfl, (Lattices.link_map rfl _).trans (by rw [turn_one, ← image_ratio, ← Cover.solves_iff.1 solves]; rfl)⟩
    obtain ⟨c₁, e⟩ := OpHom.exists_factor (ι.toOpHom.comp (Const.incl _)) (Const.incl _) fun a => ⟨.mk _ (N.covers.nearQuot.const a), rfl⟩
    have same {r r'} {j j' : C.F →ₒ Hat N.L} (s : Scales r j) (s' : Scales r' j') (e : j = j') : M.map s = M.map s' := by subst e; rfl
    have s : Scales _ (N.T.hat g.1⁻¹) := ⟨expPosition_pos _, N.T.hat.v_apply _⟩
    refine turn_eq_one (c₀ := (c₁.comp c₀).toNHom) self (fun q => 𝒪.ext (e _).symm) y z ?_ (s := s) (self.of_eq (same (s.comp ι.scales) _
      (OpHom.ext fun a => (N.T.hat_of ..).trans (congrArg _ (N.covers.galois.fixes g a)))) ?_)
    · obtain k | k := k
      · simpa using Y.mem_graph.1 (Y.graph.inv_mem k)
      · simpa using mul_mem (Y.mem_graph.1 (Y.graph.inv_mem k)) neg
    rw [← image_turn, ← show imageOn u (N.covers.action g) = turn u (f.1 g) from DFunLike.ext _ _ (m.moves g)]
    exact DFunLike.ext _ _ fun a => Label.ext fun _ _ => N.T.hat_of ..
  obtain ⟨u, rfl⟩ := exists_preimageOn (φ := N.φ.toOpHom) (v := u) fun a V => N.covers.galois.mem_range.2 fun g => by simpa using congrArg (· V) (m.moves g a)
  exact ne (rot_eq_one (X := (M, u)) (c₀ := c₀.toNHom) ⟨rfl, (Link.image_inj N.φ.toOpHom).1 ((Cover.solves_iff.1 solves).trans (by simp))⟩ (fun _ => rfl)
    C.disc o.pos_injective c.toNHom back z)

end Translations
end QuaternionForms
