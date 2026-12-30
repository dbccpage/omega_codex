import Gln.GaussianModel.RankTwo.Multipliers.Jets.IdealSections

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv

variable {K L M : Ground} {N A : (Fun K.k).Sub Unit} {Λ : ℝ}

namespace Jets
variable (f : K.Hom L)

def change : Change K.S.V L.S.V := by
  apply Change.mk ((Fun.map f.emb).toPartialFieldEmb _) <;> obtain ⟨⟨⟩, rfl⟩ := f.change <;> assumption

def changes (u : ℕ → ℕ) : Changes (K.scaled u) (L.scaled u) := { term _ := change f }

abbrev seq (X : ℕ → Sys (Fun K.k)) (n : ℕ) : Sys (Fun L.k) := (Fun.map f.emb).sysMap (X n)

@[simp] theorem changes_sys (u X) : (changes f u).sys X = seq f X := rfl

theorem seq_mul (X Y) : seq f (X * Y) = seq f X * seq f Y := funext fun _ => map_mul ..

theorem seq_pow (X) (m : ℕ) : seq f (X ^ m) = seq f X ^ m := funext fun _ => map_pow ..

theorem seq_comp (g : L.Hom M) (X) : seq (g.comp f) X = seq g (seq f X) := by ext; simp [seq, Balls.map_comp, Balls.sysMap_comp]

theorem seq_power (O : Origin K) (s u) : (O.map f).power s u = seq f (O.power s u) := by ext; simp [seq, Origin.power, Origin.prod_map]

theorem rawHull_map (n : K.S.V.const N) (a : K.S.V.field A) (l : 0 ≤ Λ) :
    rawHull L.S.V.const Λ (Fun.map f.emb N) (Fun.map f.emb A) = rawHull K.S.V.const Λ N A := (change f).rawHull n a l

theorem hull_map {X : Sys _} (x : X.Over K.S.V.const K.S.V.field) (l : 0 ≤ Λ) : ((Fun.map f.emb).sysMap X).hull L.S.V.const Λ = X.hull K.S.V.const Λ := by
  rw [← X.sys_source, SitedFieldEmbedding.sysMap_sys, Sys.hull_sys, Sys.hull_sys, rawHull_map f x.source x.kernel l]; simp

theorem minimiser_map (n : K.S.V.const N) (a : K.S.V.field A) (l : 0 < Λ) :
    minimiser L.S.V.const Λ (Fun.map f.emb N) (Fun.map f.emb A) = Fun.map f.emb (minimiser K.S.V.const Λ N A) :=
  have m := isMinimiser n l.le A
  minimiser_eq (A := A) ⟨l.le, const_map f n, const_map f m.mem, by simpa using m.le, by simpa [rawHull_map f n a l.le] using m.eq⟩ n l one_pos
    (fun _ t => by simp [rawHull_map f n a t]) (by simp)

end Jets
open Jets

namespace Probe
variable (p : Probe K) (f : K.Hom L)

theorem isOver : (subsystemClassMk p.part p.source p.kernel).Over K.S.V.const K.S.V.field :=
  SubsystemClass.over_subsystemClassMk.2 ⟨p.part_mem, p.part_le, p.source_mem, p.kernel_mem, p.pos.trans_le (excess_mono₃ p.part_le le_rfl)⟩

@[simps] def map : Probe L where
  sites := p.sites
  countable := p.countable
  ideal := Fun.map f.emb p.ideal
  part := Fun.map f.emb p.part
  source := Fun.map f.emb p.source
  kernel := Fun.map f.emb p.kernel
  price := p.price
  on_ideal := by simpa using p.on_ideal
  on_part := by simpa using p.on_part
  on_source := by simpa using p.on_source
  on_kernel := by simpa using p.on_kernel
  ideal_mem := field_map f p.ideal_mem
  part_mem := const_map f p.part_mem
  source_mem := const_map f p.source_mem
  kernel_mem := field_map f p.kernel_mem
  ideal_le := by simpa using p.ideal_le
  part_le := by simpa using p.part_le
  price_pos := p.price_pos
  pos := by simpa using p.pos

theorem map_comp (g : L.Hom M) : p.map (g.comp f) = (p.map f).map g := by simp [map, Balls.map_comp]

theorem value_map (n : K.S.V.const N) (a : K.S.V.field A) : (p.map f).value (Fun.map f.emb N) (Fun.map f.emb A) = Fun.map f.emb (p.value N A) := by
  simp [value, ← minimiser_map f (K.S.V.const.inf p.source_mem n) (Class.sup _ p.kernel_mem a) p.price_pos]

theorem jets_map {X : Sys _} (x : X.Over K.S.V.const K.S.V.field) : (p.map f).jets ((Fun.map f.emb).sysMap X) = (Fun.map f.emb).sysMap (p.jets X) := by
  obtain ⟨N, A, T, -, d, n, a, rfl⟩ := X.exists_off p.countable
  obtain ⟨c, k, -⟩ := Sys.over_sys.1 x
  rw [SitedFieldEmbedding.sysMap_sys, p.jets_sys c (On.compl n d) (On.compl a d), jets_sys _ (const_map f c), p.value_map f c k] <;> simp [On.compl n d, On.compl a d]

end Probe

namespace MovingFatPoint₂
variable {O : Origin K} {B : Ball} {u : ℕ → ℕ} (T : MovingFatPoint₂ O B u) (f : K.Hom L) {X : ℕ → Sys (Fun K.k)}

attribute [mk_iff] Serves Line

@[simps] def copy (g : ℕ → Perm Site) : MovingFatPoint₂ O B u where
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

variable {T} in
theorem Line.copy (x : T.Line X) (g) : (T.copy g).Line X := ⟨x.toServes.copy g, x.counts, by simpa [vol] using x.sections⟩

@[simps] def map : MovingFatPoint₂ (O.map f) B u where
  small := T.small.map f
  top := T.top
  frame := T.frame.map (changes f u)
  probe n := (T.probe n).map f
  eq n := by simpa [Origin.prod_map] using congrArg (Fun.map f.emb).sysMap (T.eq n)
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
  simpa [vol, Varieties.vol, seq_power, seq_mul, sq] using! (changes f u).inter_cls r r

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
  · rw [seq_power, ← seq_pow, ← seq_mul]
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

end MovingFatPoint₂
end RankTwoForms
