import Gln.GaussianModel.RankTwo.SecondReduction.Frames.LatticeLeafDensity
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.Circles
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Main
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LongPoints.GenericRankBound
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.MeanExponents
import Gln.GaussianModel.RankTwo.Points.Values.Basic
import Gln.GaussianModel.RankTwo.Points.Rows.Defs

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Orbits Filter Topology Finset MeasureTheory Lattices
open ValuedField hiding move
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal]

section
variable [Countable F.I] (P : F.Chart)

abbrev row : Orbits.Row ℕ P.low := P.row P.c P.unit

def scaled : Scaled (row P) where
  val i := intEmb (F.p i.1).gen * (P.c i.1 : Qbar)⁻¹
  powers := F.integral_pow (mul_mem F.gen_mem (F.inv_mem P.unit))
  act_ball {θ} z := by
    have s := F.low.short_len θ
    have a := Entries.scalar (ι := fun i => Fin (F.low i)) (F.integral_pow (F.inv_mem P.unit) s)
    have e := P.low.act_mul (.scalar (F.integral_gen_pow s)) a
    simp only [smul_mul_smul_comm, mul_one, ← mul_pow] at e
    rw [e, act_mul, (act_ball_eq_iff (P.low.red_act a)).2 (F.unit_mem P.low.res (F.inv_mem P.unit) (by simpa [Pi.inv_def] using F.int_mem P.c)
      (P.unit.mono fun _ h e => h (by simp_all)) s).2]
    exact P.isLimit_low.image_ball_gen z
  c := Nat.cast
  pt k i := by rw [Far.Polys.row_pt]; ring
  int := .nat
  distinct j k n := ⟨by simpa, fun _ => F.integral_pow (F.const_mem _)⟩

variable {P}

theorem long_preimage {A B r C} {φ : F.K.Map Unit Unit} (h : P.System A B) (e : ∀ z, rk (A z) = r) (c : On P.low.sitesᶜ C) (o : (On P.low.sitesᶜ).HasMap φ) :
    Long (row P) (fun g k => φ.preimage (A (F.fixed g k) ⊔ C)) (Far.rank fun z => φ.preimage (A z ⊔ C)) := by
  obtain ⟨T, t, k⟩ : ∃ T : F.K.Sub (Unit ⊕ Unit), On P.low.sitesᶜ T ∧ ∀ X, φ.preimage (X ⊔ C) = T.relImage X :=
    ⟨(φ.comp (.ofMat .snd) - Lin.Map.ofMat .fst).preimage C, ((o.comp (.ofMat _)).sub (.ofMat _)).preimage c, fun X => by
      ext; simp [Lin.Sub.Rel, Lin.Sub.mem_sup, ← eq_sub_iff_add_eq']⟩
  simp only [k]
  refine ⟨⟨_, h.circles (P.row_pt _ _) e t⟩, fun g η p => ?_⟩
  filter_upwards [(continuous_mul_const g⁻¹).tendsto' g 1 (by simp) (B.moves_mem p)] with g' m k
  simpa using (h.relImage t).near g _ p m

end

theorem fixed_eq (g k) : F.fixed g k = Dense.collisionPt F g k := by ext1; simp [Far.dir, Dense.collisionPt, mul_comm, F.coe_q]

theorem agree {A} (h : Dense.SameExponents A) (k : Dense.IsKernel A) (S) :
    Agree S (atTop.curry atTop) longPoints F.w F.plane (fun z => (z.1 : Lattices.Lat)) ⊤ (fun z => A (F.fixed z.1 z.2)) A := .of_ball fun U u d p ε e => by
  classical
  refine eventually_curry_iff.2 (((tendsto_add_atTop_nat 1).eventually (h d p ε e)).mono fun m h => ?_)
  filter_upwards [h, eventually_marks] with R h l Y i _
  have h := h Y i (U.indicator 1) (measurable_one.indicator u) fun l => by by_cases l ∈ U <;> simp [*]
  rw [Weight.restrict_apply, Weight.restrict_apply, longPoints_apply]
  convert h using 3
  · have c (j) : Measurable fun g => len Y (ball d ⊔ sub (A (Dense.collisionPt F g j))) :=
      ((LipschitzWith.of_dist_le' (f := fun B => len Y (ball d ⊔ sub B)) (Dense.abs_len_modulo p.le i)).continuous.comp'
        (k.continuous fun i => (fricke, -(intEmb (F.p i).gen * j)))).measurable
    have b (j) := (Dense.bdd_len_modulo (Θ := d) i).comp fun g => A (Dense.collisionPt F g j)
    have : Measurable (U.indicator (1 : Lattices.Lat → ℝ)) := measurable_one.indicator u
    refine .trans ?_ (l _ (by fun_prop) (.mul (((Bdd.const 1).indicator U).comp _) ((Bdd.sum _ b).div_const _)))
    congr 1; ext g; by_cases m : (g : Lattices.Lat) ∈ U <;> simp [m, fixed_eq]
  congr 1; ext z; by_cases F.plane z ∈ U <;> simp [*]

variable [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {f : SitedFieldEmbedding S.const.lin F.K} {α : Type} [Fintype α]
  {p : α → Equiv.Perm Site} (m : α → Member) (E : F.Embeds R f) (hw : (F.sample R f).IsGeneric F.w) (hg : (F.sample R f).IsGeneric F.gauss)
  (d : Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites))
include E hw hg d

theorem tame {C T} (o : On T C) : Tame F.gauss F.w (f C) (Dense.plain F Y.toRules p m) (fun g k => Dense.plain F Y.toRules p m (F.fixed g k)) T := by
  replace o := f.on o
  obtain ⟨C, c, rfl⟩ : ∃ D, S.const D ∧ S.const.toLin D = C := ⟨S.const.incl C, by simp⟩
  have h {w} (h : (F.sample R f).IsGeneric w) : Tendsto (loss w (Dense.plain F Y.toRules p m) (f (S.const.toLin C))) atTop (𝓝 0) ∧
      w.share (Dense.plain F Y.toRules p m) (f (S.const.toLin C)) = exc C (univ.sup fun a => perm (p a) (S.member (m a))) := by
    have := h.isMean
    have a : (F.sample R f).Values w (fnOver S f (univ.sup fun a => perm (p a) (S.member (m a)))) (Dense.plain F Y.toRules p m) := h.tracks_iff.1 <| by
      unfold Dense.plain
      induction (univ : Finset α) using Finset.cons_induction with
      | empty => simpa using Tracks.const (l := w.ae) (j := fun _ => f.compPartialFieldEmb S.const.toLin) (B := (F.sample R f).value) (A := S.member) (S.const.bot (ι := Unit))
      | cons a s _ ih => simpa only [sup_cons] using Tracks.sup (Tracks.copy (Tracks.gen (B := (F.sample R f).value) (m a)) (p a)) ih
    have b := (F.sample R f).values_of_const w c
    exact ⟨(h.lossless (b.prod a)).excMod, (h.mean_excess₂ b a).trans (by simp [fnOver, -Hom.map_finsetSup])⟩
  obtain ⟨e, null, le⟩ := Dense.exists_long m E d
  refine ⟨o, (h hg).1, (h hw).1, (h hw).2.trans (h hg).2.symm, fun k ε z => ⟨_, null.small_lower k z, fun g => ?_⟩⟩
  dsimp only
  rw [sub_le_iff_le_add', (h hg).2]
  rw [fixed_eq, (Dense.IsKernel.plain Y.toRules p m).collisionPt_eq_lower]
  simpa [Far.dir.eq_unfold] using (le (g * slide (k : Adele))).1 C c

end RankTwoForms.Integers.Frames
