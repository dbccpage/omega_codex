import Gln.GaussianModel.RankTwo.Multipliers.Jets.BaseChange
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.IdealSectionCount

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv

variable {K L M : Ground} {N A : (Fun K.k).Sub Unit} {Λ : ℝ}

namespace Jets
variable (f : K.Hom L)

theorem seq_power₃ (O : Origin₃ K) (s u) : (O.map f).power s u = seq f (O.power s u) := by ext; simp [seq, Origin₃.power, Origin₃.prod_map]

end Jets
open Jets

namespace MovingFatPoint
variable {O : Origin₃ K} {B : Ball} {u : ℕ → ℕ} (T : MovingFatPoint O B u) (f : K.Hom L) {X : ℕ → Sys (Fun K.k)}

attribute [mk_iff] Serves Line

@[simps] def copy (g : ℕ → Perm Site) : MovingFatPoint O B u where
  small := T.small
  top := T.top
  frame := T.frame
  probe n := (T.probe n).copy (g n)
  eq n := by simpa using T.eq n
  generates z := by simpa [-SitedFieldEmbedding.subsystemMap_subsys] using T.generates z
  vanishes z := by simpa using T.vanishes z

@[simp] theorem mass_copy (g) : (T.copy g).mass = T.mass := by ext; simp [mass]

theorem jets_copy (x : (K.scaled u).Over X) (g) : ∀ᶠ n in hyperfilter ℕ, (T.copy g).jets X n = T.jets X n := x.mono fun _ x => Probe.jets_copy _ x.source _

variable {T} in
theorem Serves.copy (x : T.Serves X) (g) : (T.copy g).Serves X :=
  ⟨x.rational, by simpa using x.hull, x.rank.congr' <| (T.jets_copy x.rational.over g).mono fun _ e => by simp [e]⟩

@[simps] def map : MovingFatPoint (O.map f) B u where
  small := T.small.map f
  top := T.top
  frame := T.frame.map (changes f u)
  probe n := (T.probe n).map f
  eq n := by simpa [Origin₃.prod_map] using congrArg (Fun.map f.emb).sysMap (T.eq n)
  generates z := by
    rw [← T.generates (z.restrict f), ← O.error_restrict]
    · simp [Centre.restrict, Balls.map_comp]
    · exact .of_forall fun n => by simpa only [SitedFieldEmbedding.subsystemMap_subsys] using! (((T.probe n).map f).map z.toHom).isOver
  vanishes z := by
    rw [← T.vanishes (z.restrict f), ← O.error_restrict]
    · congr with n
      rw [z.freeze_subsystemClassMk ((T.probe n).map f).ideal_mem, Centre.freeze_subsystemClassMk _ (T.probe n).ideal_mem]
      simp [Centre.restrict, Balls.map_comp]
    · refine .of_forall fun n => ?_
      let p := (T.probe n).map f
      beta_reduce
      rw [z.freeze_subsystemClassMk p.ideal_mem]
      exact Ground.Moving.isOver ⟨p.ideal_mem, p.source_mem, p.kernel_mem, p.ideal_le⟩ z (p.pos.trans_le (excess_mono₃ p.part_le le_rfl))

@[simp] theorem mass_map : (T.map f).mass = T.mass := by ext; simp [mass, T.small.proper.weight_map]

theorem jets_map (x : (K.scaled u).Over X) : ∀ᶠ n in hyperfilter ℕ, (T.map f).jets (seq f X) n = seq f (T.jets X) n := x.mono fun _ => Probe.jets_map _ f

theorem vol_map (x : (K.scaled u).Rational X) : (T.map f).vol (seq f X) = T.vol X := by
  have r := T.frame.line.rational.mul ((O.line_power T.top B.members).rational.mul x)
  simpa [vol, Varieties.vol, seq_power₃, seq_mul, sq] using! (changes f u).inter_cls r r

theorem serves_map (x : (K.scaled u).Over X) : (T.map f).Serves (seq f X) ↔ T.Serves X := by
  rw [serves_iff, serves_iff]
  refine and_congr ((changes f u).rational_iff x) (and_congr (tendsto_congr' <| x.mono fun n x => ?_) (tendsto_congr' <| (T.jets_map f x).mono fun _ e => ?_))
  · let p := T.probe n
    have := hull_map f ((Sys.over_sys.2 ⟨p.source_mem, p.kernel_mem, p.pos.trans_le (excess_mono₃ p.part_le le_rfl)⟩).mul x) p.price_pos.le
    simpa using congrArg (· / p.price) this
  · simp [e]

theorem line_map (x : (K.scaled u).Line X) : (T.map f).Line (seq f X) ↔ T.Line X := by
  rw [line_iff, line_iff, T.vol_map f x.rational]
  refine and_congr (T.serves_map f x.over) (and_congr (forall_congr' fun m => ?_) (tendsto_congr' <| x.over.mono fun n x => ?_))
  · rw [seq_power₃, ← seq_pow, ← seq_mul]
    exact Varieties.Frame.counts_map (changes f u) (((O.line_power T.top _).pow m).mul x)
  · let p := T.probe n
    simpa using congrArg (· / T.frame.κ n) (hull_map f ((Sys.over_sys.2 ⟨p.part_mem, p.kernel_mem, p.pos⟩).mul x) p.price_pos.le)

variable {f} {g : L.Hom M} {h : K.Hom M} (e : g.comp f = h) {X : ℕ → Sys (Fun L.k)}
include e

theorem jets_comp (x : (L.scaled u).Over X) : ∀ᶠ n in hyperfilter ℕ, (T.map h).jets (seq g X) n = seq g ((T.map f).jets X) n := by
  subst e; simpa only [jets, map_probe, Probe.map_comp] using (T.map f).jets_map g x

theorem frame_comp : (T.map h).frame = ((T.map f).map g).frame := by
  subst e; simp [Varieties.Frame.map, seq_comp]

theorem fatPointSequence_map_comp : (T.map h).probe = ((T.map f).map g).probe := e ▸ funext fun _ => Probe.map_comp ..

theorem vol_comp (x : (L.scaled u).Rational X) : (T.map h).vol (seq g X) = (T.map f).vol X := by
  rw [← (T.map f).vol_map g x, vol, T.frame_comp e]; subst e; rfl

theorem serves_comp (x : (L.scaled u).Over X) : (T.map h).Serves (seq g X) ↔ (T.map f).Serves X := by
  rw [← (T.map f).serves_map g x]; simp only [serves_iff, jets, mass_map, T.fatPointSequence_map_comp e]

theorem line_comp (x : (L.scaled u).Line X) : (T.map h).Line (seq g X) ↔ (T.map f).Line X := by
  rw [← (T.map f).line_map g x, line_iff, line_iff, T.serves_comp e x.over, serves_map _ g x.over, T.vol_comp e x.rational, vol_map _ g x.rational,
    T.fatPointSequence_map_comp e, T.frame_comp e]
  subst e; rfl

end MovingFatPoint
end RankTwoForms
