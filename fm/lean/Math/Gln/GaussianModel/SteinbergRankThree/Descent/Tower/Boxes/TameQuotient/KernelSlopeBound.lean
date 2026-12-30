import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.TameQuotient.LiftSlopes
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.TameQuotient.Existence

noncomputable section
namespace SteinbergRankThree.Descent.Base.Ruling
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology Hodge
variable {G : HaarGroup} {B : Base G} (R : B.Ruling) {M A : B.Ω.Sub Unit} {T : Frame B.Ω G B.P} {α : Profile G}

theorem subsheaf_emb (x : B.V.Finite (sys M A)) (l : A ≤ M) : R.surf.V.family.Subsheaf fun _ => R.emb A :=
  subsheaf_family_iff.2 ⟨R.field_emb (Sys.over_sys.1 x.over).2.1, fun i => inf_eq_right.2 l ▸ R.bdl i x⟩

theorem ht_kernel_le (h : B.v.tower.Fits T α) {X} (le : X ≤ R.emb (T.K B.v.pt α)) (x : R.surf.V.family.Subsheaf fun _ => X) (i) :
    letI K := R.emb (T.K B.v.pt α)
    GaussianFoundations.ht ((R.surf.V.height i).emb K) ≤ GaussianFoundations.ht ((R.surf.V.height i).emb X) + 3 * T.width * (rk K - rk X) := by
  obtain ⟨S, s, o⟩ := exists_on X
  obtain ⟨U, m, w, d⟩ := B.v.exists_frame_off (s.union T.countable) T.width_pos
  have spans := B.v.spans_K m h.mem (Set.disjoint_union_right.1 d).2 ⟨B.v.subset m, h.fits.small, w ▸ h.fits.wide⟩ h.fits
  choose β fits near using fun n : ℕ => ((show ∀ᶠ β in thin G, B.v.tower.Fits U β from Level.thin_bot (G := G) ▸ B.v.tower.thin_fits m).and
    (spans.thin_dist m (ε := 1 / (n + 1) * U.unit) (mul_pos n.one_div_pos_of_nat U.unit_pos))).exists
  have k := B.v.field_K h.mem α
  have a n := B.v.field_K m (β n)
  have c : B.v.field U.space := B.V.le (B.v.const_space m)
  have z : B.v.field (U.D T α) := B.V.le spans.const
  have map n : (B.v.pad U (β n)).map R.emb.toPPoint = sys (R.emb U.space) (R.emb (U.K B.v.pt (β n))) := Sys.map_sys _ c (a n)
  have e : R.surf.V.family.Over fun n => (B.v.pad U (β n)).map R.emb.toPPoint := .of_forall fun n => R.over_emb (fits n).over
  have tilt (i) (Λ : ℕ) : R.surf.V.family.tilt (fun n => (B.v.pad U (β n)).map R.emb.toPPoint) i Λ ≤ 3 * T.width :=
    e.tilt_le Λ.cast_nonneg <| .of_forall fun n => by
      have ⟨r, d⟩ := R.rational_emb (fits n).finite
      change (R.surf.V.height i).tilt _ (Λ * 1) ≤ _ * 1
      grw [mul_one, ← Sheaf.tilt_family, r.tilt_le, d, Hodge.Variety.le_iff.1 (R.isNull _).le, B.v.tower.degree_le (fits n).width]
      linarith [(fits n).fits.wide]
  simp only [map] at e tilt
  have proper : rk (R.emb (T.K B.v.pt α)) < 1 := by
    have p : 0 < exc ⊤ (T.K B.v.pt α) := (Sys.over_sys.1 h.over).2.2.trans_le (by gcongr; exact le_top)
    simpa [exc, R.emb.rk_eq k] using p
  refine (Tame.ht_le_of_spans (S := S ∪ T.sites) (R.subsheaf_emb h.finite (T.K_le _ α)) x le proper (R.emb.on k (On.mono (T.on_K ..) Set.subset_union_right))
    (On.mono o Set.subset_union_left) (R.emb.on c (On.mono U.on_space d.subset_compl_right)) (fun n => R.emb.on (a n) (On.mono (U.on_K ..) d.subset_compl_right))
    (R.const_emb spans.const) ⟨e, fun i => ⟨_, Set.forall_mem_range.2 (tilt i)⟩⟩ (fun n => R.emb.mono (a n) c (U.K_le ..)) ?_ i).trans ?_
  · refine (squeeze_zero (fun _ => div_nonneg dist_nonneg (exc_nonneg ..)) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat).mono_left Nat.hyperfilter_le_atTop
    rw [← PHom.map_inf _ k c, ← PHom.map_sup _ z (a n), ← PHom.map_sup _ (a n) (Class.inf _ k c), R.emb.exc_apply_apply c (a n),
      R.emb.dist_eq (Class.sup _ z (a n)) (Class.sup _ (a n) (Class.inf _ k c)), div_le_iff₀ (Sys.over_sys.1 (fits n).over).2.2, B.S.exc_K (fits n).fits, ← mul_assoc]
    simpa only [Frame.mark, Lin.Sub.pow_unit] using near n
  · have := sub_nonneg.2 (rk_mono le)
    grw [deg_le_of_tilt (tilt i)]

end SteinbergRankThree.Descent.Base.Ruling
