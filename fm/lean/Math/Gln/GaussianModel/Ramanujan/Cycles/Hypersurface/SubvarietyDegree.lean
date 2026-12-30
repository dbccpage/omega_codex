import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Defs
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.DirectImage
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ClosedSubscheme
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.EulerCharacteristic
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FiniteMaps
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FlatMaps

noncomputable section
namespace RamanujanBound.Variety
open Test Function
variable {k : Type} [Field k] {X Y W : Variety k}

namespace Map

def Embeds (f : Map Y X) : Prop := ∀ g, ∃ e, f.deg e = g ∧ ∀ b ∈ Y.deg g, ∃ a ∈ X.deg e, f.ring a = b

theorem embeds_cut (I : Ideal X.A) [X.Homog I] : (X.cutMap I).Embeds := fun g => ⟨g, rfl, fun _ => id⟩

namespace Embeds
variable {f : Map Y X} {g : Map W Y}

theorem comp (h : f.Embeds) (h' : g.Embeds) : (f.comp g).Embeds := fun d => by
  obtain ⟨d, rfl, a⟩ := h' d
  obtain ⟨d, rfl, b⟩ := h d
  exact ⟨d, rfl, Set.SurjOn.comp (g := g.ring) (f := f.ring) a b⟩

theorem of_comp (h : (f.comp g).Embeds) : g.Embeds := fun d =>
  let ⟨e, a, h⟩ := h d
  ⟨f.deg e, a, fun b m => let ⟨_, m, e⟩ := h b m; ⟨_, f.map_mem m, e⟩⟩

variable [X.Projective]

private theorem exists_cone (x : X.Point) (g : X.G) : ∃ h ∈ x.cone, g + h ∈ x.cone :=
  let ⟨s, m, n⟩ := x.exists_form
  let ⟨r, h⟩ := x.exists_nsmul_mem_cone (Ideal.le_radical m) n g
  ⟨_, nsmul_mem (show s.deg ∈ x.cone from ⟨_, s.mem, n⟩) r, h⟩

variable (h : f.Embeds)
include h

theorem finite : f.Finite := ⟨fun y g => by
  obtain ⟨e, rfl, -⟩ := h g
  exact (exists_cone (f.pt y) e).imp fun _ => And.imp_right fun m => by simpa using f.mem_cone m⟩

theorem exists_toPull (y : Y.Point) {V : X.Mod} {g : X.G} {v : f.Pull V} (hv : v ∈ (f.pull V).deg (f.deg g)) :
    ∃ s : X.Form, f.ring s.val ∉ y.ideal ∧ ∃ m ∈ V.deg (s.deg + g), f.toPull V m = f.ring s.val • v := by
  refine f.pull_induction hv (fun d l b hb m hm e => ?_) ?_
  · obtain ⟨d, rfl, H⟩ := h d
    obtain ⟨a, ha, rfl⟩ := H b hb
    obtain ⟨c, ⟨u, hu, n⟩, w, hw, n'⟩ := exists_cone (f.pt y) (g - (d + l))
    obtain ⟨c', -, H⟩ := h (f.deg c)
    obtain ⟨u', hu', eu⟩ := H _ (f.map_mem hu)
    obtain ⟨w', hw', ew⟩ := H (f.ring w) (by simpa [e] using f.map_mem hw)
    refine ⟨⟨_, _, X.mul_mem hu hw' rfl⟩, ?_, (w * u' * a) • m, V.smul_mem' (X.mul_mem (X.mul_mem hw hu' rfl) ha rfl) hm (by dsimp only; abel), ?_⟩
    · simpa only [map_mul, ew] using y.isPrime.mul_notMem ((f.mem_pt hu).not.1 n) ((f.mem_pt hw).not.1 n')
    · simp [eu, ew, smul_smul, mul_comm]
  rintro v w ⟨s, n, a, ha, e⟩ ⟨t, n', b, hb, e'⟩
  exact ⟨s * t, by simpa using y.isPrime.mul_notMem n n', t.val • a + s.val • b,
    add_mem (V.smul_mem' t.mem ha (by simp; abel)) (V.smul_mem' s.mem hb (by simp; abel)), by simp [e, e', smul_smul, mul_comm]⟩

variable (inj : ∀ s : X.Form, f.ring s.val = 0 → s.val = 0)
include inj

theorem exists_kill (y : Y.Point) {V : X.Mod} {g : X.G} {m : V} (hm : m ∈ V.deg g) (z : f.toPull V m = 0) :
    ∃ s : X.Form, f.ring s.val ∉ y.ideal ∧ s.val • m = 0 := by
  obtain ⟨ι, d, u, s⟩ := V.exists_free
  obtain ⟨v, hv, rfl⟩ := Mod.exists_preimage u hm (s m)
  obtain ⟨w, hw, e⟩ := Mod.exists_preimage (f.pullMap ((X.free d).incl u.hom.ker)) (f.toPull_mem hv)
    ((f.pullLin_exact u.hom.exact_subtype_ker_map s (f.toPull _ v)).1 z)
  obtain ⟨s, n, r, hr, q⟩ := h.exists_toPull y hw
  have : f.toPull (X.free d) (s.val • v - r.1) = 0 := by
    rw [map_sub, map_smulₛₗ, ← e, ← map_smul, ← q]; exact sub_self _
  replace := (f.pullFree_toPull d _).symm.trans ((congrArg _ this).trans (map_zero _))
  replace : s.val • v - r.1 = 0 := Finsupp.ext fun i =>
    inj ⟨_, _, Mod.mem_free.1 (sub_mem ((X.free d).smul_mem s.mem hv) hr) i⟩ (DFunLike.congr_fun this i)
  exact ⟨s, n, by rw [← map_smul, sub_eq_zero.1 this, r.2]⟩

theorem flatOn : f.FlatOn .univ := fun V V' u i => Mod.injOn_of_deg (f.pullMap u) fun y _ d v hv z => by
  obtain ⟨d, rfl, -⟩ := h d
  obtain ⟨s, n, m, hm, e⟩ := h.exists_toPull y hv
  obtain ⟨t, n', z⟩ := h.exists_kill inj y (u.map_mem hm) (by rw [← pullLin_toPull, e, map_smul]; exact smul_eq_zero_of_right _ z)
  exact ⟨_, y.isPrime.mul_notMem n' n, by rw [mul_smul, ← e, ← map_smulₛₗ, show t.val • m = 0 from i (by simpa), map_zero]⟩

theorem euler_pull [Y.Projective] [f.Linear] [IsDomain Y.A] [Y.Integral] (V : X.Mod) : (f.pull V).euler 0 = V.euler 0 := by
  have := h.finite
  have a := f.affine_of_finite (by simp [← generic_ideal, generic_eq_bot])
  have s : Surjective f.pt := fun x => f.mem_range_pt.2 fun s m => by simp [inj s (by simpa [generic_eq_bot] using m Y.generic)]
  rw [← f.deg.map_zero, Same.euler ⟨f.tight_of_le a.out, _, f.bijOn_fromPush _⟩, Mod.euler_congr (f.unit V)]
  refine .mk (Mod.injOn_of_deg _ (s.forall.2 fun y _ d m hm z => ?_)) (Mod.surjOn_of_deg _ (s.forall.2 fun y _ d v hv => ?_))
  · obtain ⟨s, n, z⟩ := h.exists_kill inj y hm ((f.fromPush_pushLift (f.pull V) V _ _ m).symm.trans ((congrArg _ z).trans (map_zero _)))
    exact ⟨_, (f.mem_pt s.mem).not.2 n, z⟩
  obtain ⟨s, n, m, hm, e⟩ := h.exists_toPull y (f.fromPush_mem hv)
  exact ⟨_, (f.mem_pt s.mem).not.2 n, m, f.push_eq ((f.unit V).map_mem hm) (Mod.smul_mem _ s.mem hv)
    ((f.fromPush_pushLift ..).trans (by simpa))⟩

end Embeds
end Map

namespace Covering
variable [X.Projective] [Y.Projective] {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {C : X.Covering Γ} {D : Y.Covering Γ}
  {ρ : Representation ℂ Γ M}

private theorem degreeOn_eq [X.Integral] [IsDomain X.A] {c} (h : X.generic ∈ C.dom ρ c) (V : X.Mod) [Module.Finite X.A V] :
    C.degreeOn ρ X.generic (C.of ρ c V) = V.euler 0 • c X.generic := by
  have o : V.Over X.generic := ⟨‹_›, by simp [generic_eq_bot]⟩
  rw [of_eq_symbol h o]
  refine (lift_symbol (l := fun x V => V.euler 0 • ρ (C.move X.generic x)) (fun c => ⟨fun _ _ n => by simp [Mod.euler_of_null n],
    fun f g _ o i e s => ?_, fun m l _ => ?_⟩) h.1 o _).trans (by simp [C.move_self h.1])
  · have := o.finite
    simp [ShortExact.euler (f := f) (g := g) (.of_exact i e s) .of_finite, add_smul]
  · simp [m.2 _ l, ← C.move_mul h.1 (generic_le _) l]

private theorem null_tor {f : Map Y X} (h : f.FlatOn .univ) (V : X.Mod) : ∀ i ≠ 0, Y.Null (f.tor V i)
  | i + 1, _ => (f.tor V _).null_iff.2 (Set.univ_disjoint.1 (RightExact.acyclic_of_injOn (T := f.rightExact) h V i))

private theorem altSum_tor {f : Map Y X} (h : f.FlatOn .univ) (V : X.Mod) (c) : altSum (D.of ρ c) (f.tor V) = D.of ρ c (f.pull V) :=
  (finsum_eq_single _ 0 fun i n => smul_eq_zero_of_right _ ((isRule_of.additive c).null (null_tor h V i n))).trans (one_smul ℤ _)

private theorem pull_flat (f : D.Hom C) (h : f.FlatOn .univ) {V : X.Mod} {c} (o : V.IsCoherentSupportedIn (C.dom ρ c)) :
    f.pull (C.of ρ c V) = D.of ρ (c ∘ f.pt) (f.toMap.pull V) :=
  (f.pull_of_finite (fun V _ => (Filter.eventually_ne_atTop 0).mono (null_tor h V)) o).trans (altSum_tor h V _)

variable [C.Smooth]

private theorem pull_comp_flat [W.Projective] {E : W.Covering Γ} (f : D.Hom C) (g : E.Hom D) (h : g.FlatOn .univ) (t : C.Test ρ) :
    (f.comp g).pull t = g.pull (f.pull t) := by
  induction t using Test.induction with
  | of c _ V _ _ o =>
    have F := f.finOn_tor o
    rw [f.pull_of o, Hom.pull_of _ o, show c ∘ (f.comp g).pt = (c ∘ f.pt) ∘ g.pt by ext; simp,
      Map.altSum_tor_comp f.toMap g.toMap F.null (fun n => ⟨fun i => ⟨g.coherent_tor (F.each n).1 i, fun _ m => g.preimage_dom
        ((F.each n).2 (g.rightExact.supp_tor _ i m))⟩, (Filter.eventually_ne_atTop 0).mono (null_tor h _)⟩) (isRule_of.additive _),
      altSum, altSum, map_finsum]
    · exact finsum_congr fun n => by rw [map_zsmul, pull_flat g h (F.each n), altSum_tor h]
    exact Filter.eventually_cofinite.1 (Nat.cofinite_eq_atTop ▸ F.null.mono fun _ n => smul_eq_zero_of_right _ ((isRule_of.additive _).null n))
  | _ => simp_all only [map_zero, map_add]

theorem Hom.degreeOn_pull [Y.Integral] [IsDomain Y.A] (f : D.Hom C) [f.Linear] (h : f.Embeds) (hz : Y.generic ∈ D.Z) (t : C.Test ρ) :
    D.degreeOn ρ Y.generic (f.pull t) = C.against ρ (f.pt Y.generic) t := by
  let z := f.pt Y.generic
  let C' := C.comap (X.cutMap z.ideal)
  have : IsDomain (X.cut z.ideal).A := Ideal.Quotient.isDomain _
  let j := f.toCut z.ideal fun a m => Y.generic_eq_bot.le (core_le (X := X) m)
  have : j.Linear := ⟨Map.Linear.commutes (f := f.toMap)⟩
  have pt y : (X.cutMap z.ideal).pt (j.pt y) = f.pt y := (Map.pt_comp ..).symm
  let g : D.Hom C' := ⟨j, fun {y} => by rw [f.mem_Z, ← pt]; exact (C.hom _).mem_Z.symm, fun m l => by rw [f.move_eq m l, ← pt, ← pt]; rfl⟩
  have emb : j.Embeds := .of_comp (f := X.cutMap _) h
  have inj (s : (X.cut z.ideal).Form) (e : j.ring s.val = 0) : s.val = 0 := by
    obtain ⟨_, _, a, m, rfl⟩ := s
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((f.mem_pt m).2 (Y.generic_eq_bot.ge e))
  have gen : j.pt Y.generic = generic _ := le_antisymm
    (le_of_forms fun s m => by simp [inj s (Y.generic_eq_bot.le ((j.mem_pt s.mem).1 m))]) (generic_le _)
  have hz' : generic _ ∈ C'.Z := gen ▸ g.mem_Z.1 hz
  rw [show f.pull t = g.pull ((C.hom _).pull t) from pull_comp_flat (C.hom _) g (emb.flatOn inj) t, against, LinearMap.comp_apply]
  induction (C.hom (X.cutMap z.ideal)).pull t using Test.induction with
  | of c x V hx o o' =>
    have := o.finite
    have d := mem_dom_spread (ρ := ρ) hz' (ρ (C'.move (generic _) x) (c x))
    rw [← of_congr (c' := C'.spread ρ (generic _) (ρ (C'.move (generic _) x) (c x))) o' fun y m => by
      have l : x ≤ y := o.on.supp m
      rw [spread, hx.2 y l, ← Module.End.mul_apply _ _ (c y), ← map_mul, C'.move_mul hz' (generic_le x) l, ρ.inv_self_apply]]
    rw [pull_flat g (emb.flatOn inj) (.of_finite fun y _ => isUpperSet_dom (generic_le y) d), degreeOn_eq d,
      degreeOn_eq (g.preimage_dom (isUpperSet_dom (generic_le _) d)), emb.euler_pull inj, comp_apply, gen]
  | _ => simp_all only [map_zero, map_add]

theorem Hom.against_pull [D.Smooth] (f : D.Hom C) [f.Linear] (h : f.Embeds) {y : Y.Point} (hy : y ∈ D.Z) (t : C.Test ρ) :
    D.against ρ y (f.pull t) = C.against ρ (f.pt y) t := by
  have : IsDomain (Y.cut y.ideal).A := Ideal.Quotient.isDomain _
  rw [against, LinearMap.comp_apply, ← Hom.pull_comp, degreeOn_pull _ (h.comp (Map.embeds_cut _)) ((D.hom _).mem_Z.2 (by simpa using hy))]
  simp

theorem against_generic [X.Integral] [IsDomain X.A] (h : X.generic ∈ C.Z) : C.against ρ X.generic = C.degreeOn ρ X.generic :=
  LinearMap.ext fun t => by
    simpa [Hom.pull_id] using ((Hom.id C).degreeOn_pull (fun g => ⟨g, rfl, fun b m => ⟨b, m, rfl⟩⟩) h t).symm

end Covering
end RamanujanBound.Variety
