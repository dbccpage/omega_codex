import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Hull
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.PartialMaps

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Rate.Roof (Rows Row toRows isIso_toRows serreQuotientRank free exists_desc good_free)
open Language.Thick (coh)
open Transport.Frame (points toPoints rowModuleFunctor pointsIso)
open RamanujanBound.Descent (cone toCone tri_cone)
open scoped ENNReal
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

theorem quot_eq_zero {R : Type} [Ring R] [BigLength R] {M N : ModuleCat.{0} R} {V} (k : N ⟶ M) (f : (toQuot R).obj M ⟶ V)
    (z : k ≫ (toPoints R).app M ≫ (points R).map f = 0) : (toQuot R).map k ≫ f = 0 := by
  have := Functor.Faithful.of_iso (pointsIso R)
  refine (points R ⋙ toQuot R).zero_of_map_zero _ (zero_of_epi_comp ((toQuot R).map ((toPoints R).app N)) (((toQuot R).map_comp ..).symm.trans ?_))
  rw [(points R).map_comp, ← Category.assoc]
  exact (congrArg _ ((((toPoints R).naturality k).symm =≫ _).trans z)).trans ((toQuot R).map_zero ..)

open Large in
set_option maxHeartbeats 800000 in
theorem exists_shadow (r p : ℕ) [NeZero r] : ∃ q ≥ p, ∀ (i : Frame.Case r) {h}, IsAmple i.A h → ∀ V : GrMod i.𝒜 (ModuleCat.{0} i.c.R), (∀ c ∈ i.A.nef, elen (V.obj c) ≠ ∞) →
    ∃ (X : i.𝔸.Mod i.c.R) (f : Shadow V ((rowModuleFunctor _ _).obj (coh 0 X)) {c | p • h - c ∈ i.A.nef}), Clean i.A (p • h) 0 X.obj ∧
      ∀ a c t, c - q • h ∈ i.A.nef → 𝔤 ((f.app a ≫ ((rowModuleFunctor _ _).obj (coh 0 X)).act a c t).hom.ker.map (V.act a c t).hom) ⊥ = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, a = (r + 2) * (p + 1) := ⟨_, rfl⟩
  have pa : p + 1 ≤ a := ha ▸ Nat.le_mul_of_pos_left _ (by omega)
  have aa : a ≤ (r + 2) * a := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨b, ab, hull⟩ := exists_large_hull r (a := p) (p := (r + 2) * a) (by omega)
  refine ⟨(r + 2) * b, le_trans (by omega) (Nat.le_mul_of_pos_left b (by omega)), fun i h ample V fin => ?_⟩
  have nef := ample.nef
  obtain ⟨X, P, π, ξ, clean, early, late⟩ := exists_large (b := b) ample (by omega) (V.map (toQuot _))
  obtain ⟨O, j, o, inj, first, -⟩ := hull i ample ξ clean <| by
    obtain ⟨_, d, e⟩ := early _ (nef_sub nef le_rfl)
    rw [← e, Rate.Roof.serreQuotientRank_epi_comp]; exact ne_top_of_le_ne_top (serreQuotientLength_obj.trans_ne (fin _ (nsmul_mem nef b))) (Rate.Roof.serreQuotientRank_le_src d)
  obtain ⟨d, t⟩ := (tri_cone j).inv
  have zero {c} (m : a • h - c ∈ i.A.nef) : (Row _ _ c 0).map d = 0 := (mul_smul (r + 2) a h ▸ o).zero_large ample (by omega) ((Rows _ _ 0).map d) (nef_sub nef le_rfl)
    (hrank_eq_zero.1 (by simpa [t.zero] using inj a aa d)) m
  have rest : Clean i.A ((r + 2) • (p + 1) • h) 0 (cone j) := fun c m k l => by
    rw [smul_smul, ← ha] at m
    have x := clean (c := c) (nef_trans (by rw [smul_smul]; exact nef_sub nef (le_trans (by omega) (Nat.le_mul_of_pos_left b (by omega)))) m) k l
    obtain n | rfl := ne_or_eq k (-1)
    · exact zero₃ (tri_cone j).isExt (o (nef_trans (nef_sub nef) m) _ (by omega)) x
    obtain ⟨e, v⟩ := t.inv
    simpa [hrank_eq_zero.2 (zero m), x] using (cohomologyLength_eq_hrank_add v c 0).trans_le (add_le_add (hrank_le_src e ..) le_rfl)
  let W := {c | p • h - c ∈ i.A.nef}
  have mono (c : W) : Mono ((Row _ _ c.1 0).map j) := ((Ordinary.operation i.𝔸 i.c.R []).exact_rows 0 t c).mono_g (zero (nef_trans (nef_sub nef) c.2))
  have epi (c : W) := (early c (nef_trans (nef_sub nef) c.2)).1
  choose l fac using fun c : W => show ∃ l : (toQuot _).obj (V.obj c) ⟶ ((coh 0 O).obj c).obj, π.app c ≫ l ≫ ((Rows _ _ 0).map j).app c = ξ.app c by
    obtain ⟨_, f, e⟩ := early c (nef_trans (nef_sub nef) c.2)
    exact (@ShortComplex.Exact.lift' _ _ _ _ _ ((Ordinary.operation i.𝔸 i.c.R []).exact_rows 0 (tri_cone j) c) _ f (zero_of_epi_comp (π.app c) (((reassoc_of% e) _).trans
      (rest.zero_large ample (by omega) (ξ ≫ (Rows _ _ 0).map (toCone j)) (nef_sub nef) (first _ (tri_cone j).zero) c.2))) (mono c)).imp fun _ k => (_ ≫= k).trans e
  have next (c : W) (d s) : π.app c ≫ (l c ≫ ((coh 0 O).act c d s).hom) ≫ ((Rows _ _ 0).map j).app d = P.act c d s ≫ ξ.app d := by
    rw [ξ.comm, ← fac, Category.assoc, Category.assoc, Category.assoc]; exact _ ≫= _ ≫= ((Rows _ _ 0).map j).comm ..
  refine ⟨O, ⟨fun c => (toPoints _).app _ ≫ (points _).map (l c), fun c d s _ => ?_⟩, o.mono (nef_sub nef), fun c d s m => ?_⟩
  · have : (V.map (toQuot _)).act c d s ≫ l d = l c ≫ ((coh 0 O).act c d s).hom := (mono d).1 _ _ <| (epi c).1 _ _ <| .trans (by
      rw [← fac d, reassoc_of% π.comm, Category.assoc]; rfl) (next c d s).symm
    exact ((reassoc_of% (toPoints _).naturality (V.act c d s)) _).trans (_ ≫= (((points _).map_comp ..).symm.trans ((congrArg _ this).trans ((points _).map_comp ..))))
  refine (?_ : ∀ K : Submodule i.c.R (V.obj c), ((toPoints _).app _ ≫ (points _).map (l c) ≫ ((rowModuleFunctor _ _).obj (coh 0 O)).act c d s).hom.ker = K →
    𝔤 (K.map (V.act c d s).hom) ⊥ = 0) _ rfl
  intro K e
  let k : .of _ K ⟶ V.obj c := ModuleCat.ofHom K.subtype
  have z := quot_eq_zero k (l c ≫ ((coh 0 O).act c d s).hom) (by rw [Functor.map_comp]; exact ModuleCat.hom_ext (LinearMap.ext fun v => e.ge v.2))
  have := epi c
  obtain ⟨_, ε, _, x, h⟩ := surjective_up_to_refinements_of_epi (π.app c) ((toQuot _).map k)
  have y := late d (by rwa [smul_smul]) (x ≫ P.act c d s) (by rw [Category.assoc, ← next, ← reassoc_of% h]; simpa using ε ≫= z =≫ ((Rows _ _ 0).map j).app d)
  rw [Category.assoc, π.comm, ← reassoc_of% h] at y
  simpa [erank_gauge, k, LinearMap.range_comp] using (toQuot_eq_zero (f := k ≫ V.act c d s)).1 (((toQuot _).map_comp ..).trans (zero_of_epi_comp ε y))

theorem Shadow.exists_onto {r} {l : Stage r} {V M : GrMod l.𝒜 (ModuleCat.{0} l.c.R)} {W} (f : Shadow V M W) :
    ∃ e : Shadow V (f.gen ⊤).sub W, (∀ a, Function.Surjective (e.app a).hom) ∧ ∀ a v, (e.app a v).1 = f.app a v :=
  ⟨⟨fun a => ModuleCat.ofHom ((f.app a).hom.codRestrict _ fun _ => f.le_gen ⊤ a trivial), fun a b _ m => by
    rw [GrMod.mk'_act m]; exact ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext congr($(f.comm a b m) v))⟩,
    fun a w => ((f.row_gen ⊤ a).le w.2).imp fun _ k => Subtype.ext k.2, fun _ _ => rfl⟩

theorem Part.mono_ι {r} {l : Stage r} {V : GrMod l.𝒜 (ModuleCat.{0} l.c.R)} (Y : Part V) (p q) : Mono (spacesMap p q Y.ι) := (GrMod.mono_iff _).2 fun a => by
  have : Mono (Y.ι.app a) := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  rw [mono_iff_rank, rank_spacesMap, imageLength_of_mono, Rate.Fast.len_toSpaces]

theorem exists_through {r} {l : Stage r} {V : GrMod l.𝒜 (ModuleCat.{0} l.c.R)} {Z M : l.Mod} {W : Set l.G} (p : Rate.Fast.HasRows V) (j : Z ⟶ spaces p) (u : Z ⟶ M)
    (k : ∀ c : W, IsIso (j.app c) ∧ Mono (u.app c)) : ∃ g : Shadow V ((rowModuleFunctor _ _).obj M) W, ∀ a, 𝔤 (g.app a).hom.ker ⊥ = 0 := by
  obtain ⟨_, _⟩ := forall_and.1 k
  let f : V ⟶ (rowModuleFunctor _ _).obj (spaces p) := ⟨fun _ => (toPoints _).app _, fun _ _ _ => (toPoints _).naturality _⟩
  let T := (isFinite l.c.R).ι ⋙ points l.c.R
  refine ⟨(Shadow.of f).comp ⟨fun a => T.map (inv (j.app a) ≫ u.app a), fun a b s _ => (T.map_comp ..).symm.trans (.trans (congrArg _ ?_) (T.map_comp ..))⟩, fun a => ?_⟩
  · rw [← cancel_epi (j.app a), ← reassoc_of% j.comm]; simp [u.comm]
  refine (?_ : ∀ K : Submodule l.c.R (V.obj a), (f.app a ≫ T.map (inv (j.app a) ≫ u.app a)).hom.ker = K → 𝔤 K ⊥ = 0) _ rfl
  intro K e
  simpa [erank_gauge] using toQuot_eq_zero.1 (zero_of_comp_mono _ (quot_eq_zero (ModuleCat.ofHom K.subtype) ((isFinite l.c.R).ι.map (inv (j.app a) ≫ u.app a))
    (ModuleCat.hom_ext (LinearMap.ext fun v => e.ge v.2))))

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R] (A : Rich 𝔸) (κ : Kind 𝒜) (h q : G) (V : GrMod 𝒜 (ModuleCat.{0} R))

structure IsWeak : Prop where
  finite {c : G} : c ∈ A.nef → elen (V.obj c) ≠ ∞
  solid {c : G} {N : Submodule R (V.obj c)} : c ∈ A.nef → 𝔤 N ⊥ = 0 → N = ⊥
  compact {c : G} {ι : Type} (d : ι → G) (t : ι → B) {ε : ℝ≥0∞} : c ∈ A.nef → (∀ i, d i ∈ A.nef) → 0 < ε →
    ∃ s : Finset ι, 𝔤 (s.inf fun i => (V.act c (d i) (t i)).hom.ker) (⨅ i, (V.act c (d i) (t i)).hom.ker) ≤ ε
  unit {c d : G} : c ∈ A.nef → ∀ y ∈ κ.unit, c + y.g = d → Function.Bijective (V.act c d y.x)
  kill {c : G} : c ∈ A.nef → ∀ y ∈ κ.kill, c + y.g ∈ A.nef → V.act c (c + y.g) y.x = 0
  thick {c : G} {ε : ℝ≥0∞} : c ∈ A.nef → 0 < ε → ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ s ∈ κ.U, s ∈ 𝒜 (θ • h) → Robustness.Hodge.kernelCokernelLength₂ V c (c + θ • h) s ≤ ε
  central {θ : ℝ} : 0 < θ → ∃ z : Subring.center B, z.1 ∈ κ.U ∧ z.1 ∈ 𝒜 (θ • h)

def torsion : Part V where
  row a := ⨅ p : {p : G × B // p.1 - q ∈ A.nef ∧ p.2 ∈ 𝒜 (p.1 - a)}, (V.act a p.1.1 p.1.2).hom.ker
  keeps _ _ s m v k := (Submodule.mem_iInf _).2 fun p => congr($(act_comp V m p.1.1 p.1.2) v).symm.trans ((Submodule.mem_iInf _).1 k ⟨(p.1.1, p.1.2 * s), p.2.1, mul_mem_sub m p.2.2⟩)

variable {A κ h q V} {a g : G} {s : B}

theorem mem_torsion {v} : v ∈ (torsion A q V).row a ↔ ∀ c, c - q ∈ A.nef → ∀ t ∈ 𝒜 (c - a), V.act a c t v = 0 :=
  (Submodule.mem_iInf _).trans ⟨fun k c l t m => k ⟨(c, t), l, m⟩, fun k p => k _ p.2.1 _ p.2.2⟩

theorem torsion_le {c t} (l : c + g - q ∈ A.nef) (m : s ∈ 𝒜 g) (k : t ∈ 𝒜 (c - a)) (e : Commute t s) :
    ((torsion A q V).row (a + g)).comap (V.act a (a + g) s).hom ≤ (V.act c (c + g) s).hom.ker.comap (V.act a c t).hom := fun v i => by
  have := (act_comp V k (c + g) s).symm.trans (e.eq ▸ act_comp V (a := a) (b := a + g) (by rwa [add_sub_cancel_left]) (c + g) t)
  exact congr($this v).trans (mem_torsion.1 i _ l t (by rwa [add_sub_add_right_eq_sub]))

variable (A q V a g s) in
def lost : ℝ≥0∞ := 𝔤 (((torsion A q V).row (a + g)).comap (V.act a (a + g) s).hom) ((torsion A q V).row a)

theorem lost_le {ι : Type} (T : Finset ι) {c : ι → G} {t : ι → B} (nef : g ∈ A.nef) (m : s ∈ 𝒜 g) (k : ∀ i, (c i - q ∈ A.nef ∧ t i ∈ 𝒜 (c i - a)) ∧ Commute (t i) s) :
    lost A q V a g s ≤ ∑ i ∈ T, 𝔤 (V.act (c i) (c i + g) s).hom.ker ⊥ + 𝔤 (T.inf fun i => (V.act a (c i) (t i)).hom.ker) ((torsion A q V).row a) :=
  (QuaternionForms.Gauge.triangle ..).trans <| add_le_add_left ((QuaternionForms.Gauge.finsetInf_le ..).trans (sum_le_sum fun i _ =>
    (QuaternionForms.Gauge.mono_left _ (torsion_le (add_sub_right_comm (c i) .. ▸ add_mem (k i).1.1 nef) m (k i).1.2 (k i).2)).trans (QuaternionForms.Gauge.comap_le _ _ _ ⊥))) _

theorem lost_le_lost {z} (fin : elen (V.obj a) ≠ ∞) (m : s ∈ 𝒜 (a + g - a)) (k : z ∈ 𝒜 (a + g - a)) :
    lost A q V a g s ≤ 𝔤 ⊤ (V.act a (a + g) s).hom.range + lost A q V a g z := by
  have e {s} (m : s ∈ 𝒜 (a + g - a)) : 𝔤 (V.act a (a + g) s).hom.range ((torsion A q V).row _) + lost A q V a g s = 𝔤 ⊤ ((torsion A q V).row a) := by
    simpa [lost] using (Grand.ParametrisedFamilies.gauge R).map_add_comap (f := (V.act a (a + g) s).hom) ((torsion A q V).keeps m) ⊤
  refine ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top ((elen_eq_top_bot (V.obj a)).symm.trans_ne fin) ((le_self_add.trans (e m).le).trans (QuaternionForms.Gauge.anti_right _ bot_le))) ?_
  rw [e m, ← e k, ← add_assoc, add_comm _ (𝔤 ⊤ _)]
  exact add_le_add_left ((QuaternionForms.Gauge.mono_left _ le_top).trans (QuaternionForms.Gauge.triangle ..)) _

theorem IsWeak.eventually_lost (w : IsWeak A κ h V) (nef : h ∈ A.nef) (nq : q ∈ A.nef) (na : a ∈ A.nef) {ε : ℝ≥0∞} (pos : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ s ∈ κ.U, s ∈ 𝒜 (θ • h) → lost A q V a (θ • h) s ≤ ε := by
  replace pos : 0 < ε / 3 := ENNReal.div_pos pos.ne' (by simp)
  have late (p : {p : G × B // p.1 - q ∈ A.nef ∧ p.2 ∈ 𝒜 (p.1 - a)}) : p.1.1 ∈ A.nef := by simpa using add_mem p.2.1 nq
  obtain ⟨T, few⟩ := w.compact _ (·.1.2) na late pos
  have := ENNReal.div_pos pos.ne' (ENNReal.natCast_ne_top #T)
  filter_upwards [self_mem_nhdsWithin, w.thick na pos, (eventually_all_finset T).2 fun p _ => w.thick (late p) this] with θ (p : 0 < θ) x y s u m
  obtain ⟨z, v, k⟩ := w.central p
  rw [← ε.add_thirds, add_assoc]
  refine (lost_le_lost (z := z.1) (w.finite na) (by rwa [add_sub_cancel_left]) (by rwa [add_sub_cancel_left])).trans (add_le_add (le_add_self.trans (x s u m)) ?_)
  refine (lost_le T (A.nef.smul_mem p.le nef) k fun p => ⟨p.2, Subring.mem_center_iff.1 z.2 _⟩).trans (add_le_add ?_ few)
  exact (sum_le_card_nsmul _ _ _ fun p i => le_self_add.trans (y p i z v k)).trans ((nsmul_eq_mul ..).trans_le ENNReal.mul_div_le)

end

set_option maxHeartbeats 1000000 in
theorem exists_weak (r K : ℕ) [NeZero r] : ∃ b q : ℕ, 1 ≤ b ∧ b + K ≤ q ∧ ∀ᶠ N : ℕ in atTop, ∀ l : Stage r, l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) → (∀ y ∈ l.κ.unit, l.h - y.g ∈ l.A.nef) →
    ∀ V : GrMod l.𝒜 (ModuleCat.{0} l.c.R), IsWeak l.A l.κ l.h V → ∃ (F : l.Cx) (f : Shadow V ((rowModuleFunctor _ _).obj (coh 0 F)) {c | K • l.h - c ∈ l.A.nef}),
      l.κ.Has l.h F ∧ Clean l.A (K • l.h) 0 F.obj ∧ (∀ a, 𝔤 (f.app a).hom.ker ((torsion l.A (q • l.h) V).row a) = 0) ∧
      ∀ ⦃m θ η : ℝ⦄, (∀ n ∈ Icc 1 q, (elen (V.obj (n • l.h))).toReal ≤ m) → θ ∈ Set.Icc 0 1 → 0 ≤ η →
        (∀ s ∈ l.κ.U, s ∈ l.𝒜 (θ • l.h) → lost l.A (q • l.h) V (b • l.h) (θ • l.h) s ≤ .ofReal η) → l.κ.gauge l.h θ F ≤ N * (η + θ * m) := by
  obtain ⟨b, one, loose⟩ := exists_loose r K
  obtain ⟨P, loose, big⟩ := (loose.and (eventually_ge_atTop (b + K))).exists
  obtain ⟨q, late, shadow⟩ := exists_shadow r (P + 1)
  refine ⟨b, q, one, by omega, (eventually_ge_atTop P).mono fun N le l small tiny V w => ?_⟩
  have nef := l.ample.nef
  have convex {c} (m : c - q • l.h ∈ l.A.nef) : c ∈ l.A.nef := by simpa using add_mem m (nsmul_mem nef q)
  let τ := torsion l.A (q • l.h) V
  obtain ⟨X, f₀, clean, null⟩ := shadow l.toCase l.ample τ.quot fun c m => ne_top_of_le_ne_top (w.finite m) (by
    rw [elen_eq_top_bot, elen_eq_top_bot]; exact (QuaternionForms.Gauge.top_bot_quotient ..).trans_le (QuaternionForms.Gauge.anti_right _ bot_le))
  have fin := hasRows_rowModule (coh 0 X)
  let E := (rowModuleFunctor _ _).obj (coh 0 X)
  obtain ⟨f, zero, back⟩ : ∃ f : Shadow V E {c | (P + 1) • l.h - c ∈ l.A.nef}, (∀ a, τ.row a.1 ≤ (f.app a).hom.ker) ∧
      ∀ a c, ∀ s ∈ l.𝒜 (c - a.1), (f.app a ≫ E.act a c s).hom.ker ≤ (τ.row c).comap (V.act a c s).hom := by
    refine ⟨.comp (.of τ.proj) f₀, fun a v m => (congrArg (f₀.app a) ((Submodule.Quotient.mk_eq_zero _).2 m)).trans (map_zero _), fun a c s m v z => mem_torsion.2 fun d k t o => ?_⟩
    have bot : τ.row d = ⊥ := eq_bot_iff.2 fun v i => by simpa using mem_torsion.1 i d k 1 (by rw [sub_self]; exact SetLike.one_mem_graded _)
    refine Submodule.span_singleton_eq_bot.1 (w.solid (convex k) (le_zero_iff.1 (le_trans ?_ (null a d (t * s) k).le)))
    rw [← bot, ← congrArg (𝔤 _) (τ.row d).ker_mkQ, ← QuaternionForms.Gauge.map_bot]
    refine QuaternionForms.Gauge.mono_left _ (Submodule.map_le_iff_le_comap.2 ((Submodule.span_singleton_le_iff_mem ..).2 ⟨τ.proj.app a v, ?_, 
      congr($(τ.proj.comm a d (t * s)) v).symm.trans (congrArg (τ.proj.app d) congr($(act_comp V m d t) v))⟩))
    exact congr($(act_comp E m d t) _).trans ((congrArg (E.act c d t) z).trans (map_zero _))
  let row {n} (le : n ≤ P) : {c | (P + 1) • l.h - c ∈ l.A.nef} := ⟨n • l.h, nef_sub nef⟩
  have sub := (f.gen ⊤).finite_sub fin
  obtain ⟨e, epi, ker⟩ := f.exists_onto
  let φ := spacesMap sub fin (Part.ι _) ≫ (pointRowsModuleIso (coh 0 X)).inv
  have : Mono (spacesMap sub fin (Part.ι _)) := Part.mono_ι ..
  have : Mono φ := mono_comp ..
  have dies {g s η} (m : s ∈ l.𝒜 g) (pos : 0 ≤ η) (k : lost l.A (q • l.h) V (b • l.h) g s ≤ .ofReal η) : Robustness.Ranks.kernelLengthOnImage g s φ (b • l.h) ≤ η := by
    rw [Robustness.Ranks.kernelLengthOnImage, ← φ.comm, rank_comp_mono, rank_of_mono, rank_spaces, Rate.Fast.len_toSpaces, sub_le_iff_le_add', elen_eq_top_bot, erank_gauge,
      ← QuaternionForms.Gauge.range_add_ker _ ((f.gen ⊤).sub.act (b • l.h) (b • l.h + g) s).hom]
    refine ENNReal.toReal_add_le.trans (add_le_add_right (ENNReal.toReal_le_of_le_ofReal pos (le_trans ?_ k)) _)
    let a := row (n := b) (by omega)
    refine (QuaternionForms.Gauge.comap_eq _ (epi a) ..).ge.trans (QuaternionForms.Gauge.mono _ (fun v z => back a _ s (by rwa [add_sub_cancel_left]) ?_) 
      fun v i => show e.app a v = 0 from Subtype.ext ((ker a v).trans (LinearMap.mem_ker.1 (zero a i))))
    exact (congrArg (E.act _ _ s) (ker a v)).symm.trans (congr($((f.gen ⊤).ι.comm a (b • l.h + g) s) (e.app a v)).symm.trans (congrArg Subtype.val z))
  obtain ⟨F, Z, j, u, clean, iso, kill, unit, gauge⟩ := loose l (small.mono nef (inv_anti₀ (mod_cast by omega) (mod_cast le))) tiny φ (clean.mono (nef_sub nef)) (fun n m => by
    rw [mem_Icc] at m
    have := (ModuleCat.epi_iff_surjective _).2 (epi (row m.2))
    refine ⟨fun y o => (epi_iff_rank _).2 ?_, fun y o => rank_eq_zero_iff.1 ?_⟩
    · have := (ModuleCat.epi_iff_surjective _).2 (w.unit (nef_trans (one_nsmul l.h ▸ nef_sub nef m.1 :) (tiny y o) : n • l.h - y.g ∈ _) y o (sub_add_cancel ..)).2
      have : Epi ((f.gen ⊤).sub.act (n • l.h - y.g) (n • l.h) y.x) := epi_of_epi_fac (e.comm ⟨n • l.h - y.g, show _ - _ ∈ l.A.nef from
        sub_add ((P + 1) • l.h) .. ▸ add_mem (row m.2).2 (small.2 y o)⟩ (row m.2) (by rw [sub_sub_cancel]; exact y.mem)).symm
      rw [rank_spaces, imageLength_of_epi, Rate.Fast.len_toSpaces]
    have dom : Dom l.A l.h y.g := one_smul ℝ l.h ▸ (small.1 y o).of_le nef (Nat.cast_inv_le_one N)
    have early : (P + 1) • l.h - (n • l.h + y.g) ∈ l.A.nef := by convert add_mem (nef_sub nef m.2) dom.2 using 1; module
    rw [rank_spaces, ← imageLength_epi_comp (e.app (row m.2)), ← e.comm (row m.2) ⟨_, early⟩ (by rw [add_sub_cancel_left]; exact y.mem),
      w.kill (nsmul_mem nef n) y o (by convert add_mem (nef_sub nef m.1) dom.1 using 1; module), zero_comp]; simp [erank_gauge]) fun y o => dies y.mem le_rfl <|
    (QuaternionForms.Gauge.mono_left _ fun v i => mem_torsion.2 fun c k t m => (map_eq_zero_iff _ (w.unit (convex k) y o rfl).1).1
      (torsion_le (add_sub_right_comm c .. ▸ add_mem k (small.2 y o)) y.mem m (Subring.mem_center_iff.1 y.cen.2 t) i)).trans (by simp)
  replace gauge ⦃m θ η : ℝ⦄ (bound : ∀ n ∈ Icc 1 q, (elen (V.obj (n • l.h))).toReal ≤ m) (mem : θ ∈ Set.Icc 0 1) (pos : 0 ≤ η)
      (k : ∀ s ∈ l.κ.U, s ∈ l.𝒜 (θ • l.h) → lost l.A (q • l.h) V (b • l.h) (θ • l.h) s ≤ .ofReal η) : l.κ.gauge l.h θ F ≤ N * (η + θ * m) := by
    have := ENNReal.toReal_nonneg.trans (bound 1 (mem_Icc.2 (by omega))); have := mem.1
    refine (gauge (m := m) (fun n i => le_trans ?_ (bound n (Icc_subset_Icc_right (by omega) i))) mem pos fun s u d => dies d pos (k s u d)).trans (by gcongr)
    have := (ModuleCat.epi_iff_surjective _).2 (epi (row (mem_Icc.1 i).2))
    exact (Rate.Fast.len_toSpaces ..).trans_le (ENNReal.toReal_mono (w.finite (nsmul_mem nef n)) ((imageLength_of_epi (e.app (row (mem_Icc.1 i).2))).ge.trans (imageLength_le_src _)))
  obtain ⟨g, null⟩ := exists_through sub j u (W := {c | K • l.h - c ∈ l.A.nef}) fun c => iso c c.2
  have part : {c | K • l.h - c ∈ l.A.nef} ⊆ {c | (P + 1) • l.h - c ∈ l.A.nef} := fun _ => nef_trans (nef_sub nef)
  refine ⟨F, (e.mono part).comp g, ⟨?_, kill, unit⟩, clean, fun a => le_zero_iff.1 ((QuaternionForms.Gauge.anti_right _ ?_).trans ((QuaternionForms.Gauge.comap_le _ ((e.mono part).app a).hom ..).trans
    (null a).le)), gauge⟩
  · obtain ⟨m, bound⟩ := ((eventually_all_finset (Icc 1 q)).2 fun n _ => eventually_ge_atTop (elen (V.obj (n • l.h))).toReal).exists
    refine tendsto_order.2 ⟨fun _ x => .of_forall fun _ => x.trans_le (thin_nonneg ..), fun ε p => ?_⟩
    obtain ⟨η, pos, lt⟩ := exists_pos_mul_lt p (N : ℝ)
    filter_upwards [Icc_mem_nhdsGT one_pos, w.eventually_lost nef (nsmul_mem nef q) (nsmul_mem nef b) (ENNReal.ofReal_pos.2 pos), nhdsWithin_le_nhds
      ((show ContinuousAt (fun θ : ℝ => N * (η + θ * m)) 0 by fun_prop).eventually_lt_const (u := ε) (by simpa))] with θ mem k
    exact ((le_add_of_nonneg_right (mul_nonneg mem.1 (size_nonneg ..))).trans (gauge bound mem pos.le k)).trans_lt
  intro v z
  simpa using back ⟨a, part a.2⟩ a 1 (by rw [sub_self]; exact SetLike.one_mem_graded _) (x := v) (by simpa using! (ker ⟨a, part a.2⟩ v).symm.trans (congrArg Subtype.val z))

end FormsAsCovers.Summit.Generic
