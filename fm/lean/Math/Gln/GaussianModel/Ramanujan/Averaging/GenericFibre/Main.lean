import Gln.GaussianModel.Ramanujan.Averaging.GenericFibre.Basic
import Gln.GaussianModel.Ramanujan.Averaging.GenericFibre.DensityBound
import Gln.GaussianModel.Ramanujan.Sheaf.FiniteDiagram
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.GenericFibre
import Gln.GaussianModel.Ramanujan.Cycles.Defs

namespace RamanujanBound
open CategoryTheory Limits Function Variety Filter Average
noncomputable section

variable {k : Type} [Field k] {P : Variety k} [P.Projective] {B : P.Params} {C D : Type} [SmallCategory C] [Abelian C] [SmallCategory D] [Abelian D]
  {Γ : Type} [Group Γ]

namespace Variety.Params

theorem exists_maximal (B : P.Params) (I : Ideal P.A) [P.Homog I] [G : B.Good I] : ∃ z, Maximal (· ∈ horizontal B I) z :=
  exists_maximal_of_wellFoundedGT _ (B.image_zeros I ▸ G.weakLef.nonempty.image _)

variable [IsAlgClosed k] [P.Integral] {X : Variety k} [X.Projective] [X.Integral] {π : P.Covering Γ} {ρ : X.Covering Γ} {f : π.Hom ρ} [f.Linear]

theorem Dominant.good [s : π.Smooth] (h : B.Dominant f.toMap) (w : X.WeakLefschetz₃ ρ.I) : B.Good π.I :=
  ⟨s.out, h.integral_fibre isGeneric, h.weakLefschetz_genericFibre isGeneric w (Set.ext fun _ => f.mem_Z)⟩

omit [IsAlgClosed k] in
theorem Dominant.surjective {f : Map P X} [f.Linear] (h : B.Dominant f) : Surjective f.pt := fun x => by
  obtain ⟨y, rfl⟩ := ((X.pt_extend_surjective _).comp (h.surjective_fibreTo isGeneric)) x
  refine ⟨B.genericMap.pt y, Point.ext_forms fun s => ?_⟩
  rw [f.mem_pt s.mem, Family.mem_pt_fibre, comp_apply, Map.mem_pt _ s.mem, Map.mem_pt _ (Map.map_mem _ s.mem), Family.fibreTo_extendMap]

omit [IsAlgClosed k] in
theorem Dominant.weakLefschetz₃_total (h : B.Dominant f.toMap) (w : X.WeakLefschetz₃ ρ.I) : P.WeakLefschetz₃ π.I :=
  (w.comap f.toMap h.surjective).of_zeros_eq (Set.ext fun _ => f.le_pt.symm.trans f.mem_Z.symm)

omit [IsAlgClosed k] [P.Projective] in
theorem horizontal_generic (B : P.Params) (I : Ideal P.A) [P.Homog I] [G : B.Good I] : (family B).Horizontal P.generic :=
  .of_le (((family B).range_pt_fibre isGeneric.1).le ⟨G.weakLef.nonempty.some, rfl⟩) (generic_le _)

end Variety.Params

variable {β : B.generic.CMBound} {E : P.Sheaf C} (I : Ideal P.A) [P.Homog I] [G : B.Good I]

namespace GrMod

theorem IsCM.isSat_res {N : B.generic.Sheaf C} (h : N.IsCM β) :
    IsSat (horizontal B I) (B.genericFibreRestriction.map (N.toSatOn (zeros _ (I.map B.genericMap.ring)))) := by
  have := G.integral
  have := h.hasSat (B.regularAlong I) G.weakLef
  obtain ⟨r, R⟩ := B.exists_restricts (.refl (B.res (N.satOn (zeros _ (I.map B.genericMap.ring)))))
  exact B.image_zeros I ▸ ⟨Map.saturatedOn R.bijective (Set.mapsTo_image ..) (N.saturated _), B.localises.isoNear (N.isoNear_toSatOn _) (Set.surjOn_image ..)⟩

namespace OnGeneric

theorem isRegular (h : E.OnGeneric B β) : E.IsRegular := by
  obtain ⟨N, h, rfl⟩ := h
  exact ⟨eventually_large.2 fun a p g => (eventually_large.1 h.isRegular.out a (B.polarises p) g).mono fun _ => (B.same N).good.1⟩

theorem map (h : E.OnGeneric B β) (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] : OnGeneric (E.map T) B β := by
  obtain ⟨N, h, rfl⟩ := h
  exact ⟨_, h.map T, rfl⟩

theorem regularNear (h : E.OnGeneric B β) : E.RegularNear (P.zeros I) := have := h.isRegular; E.regularNear_of_flat (h.flatOn I)

theorem hasSat (h : E.OnGeneric B β) : HasSat (horizontal B I) E := let ⟨_, h, e⟩ := h; e ▸ (h.isSat_res I).hasSat

theorem exists_iso (h : E.OnGeneric B β) : ∃ (N F : B.generic.Sheaf C) (f : N ⟶ F), N.IsCM β ∧ IsSat (zeros _ (I.map B.genericMap.ring)) f ∧
    Nonempty (E.satOn (horizontal B I) ≅ B.res F) := by
  have := h.hasSat I
  obtain ⟨N, h, rfl⟩ := h
  have := G.integral
  have := h.hasSat (B.regularAlong I) G.weakLef
  exact ⟨N, _, _, h, N.isSat _, ((isSat ..).exists_iso (h.isSat_res I)).nonempty⟩

theorem saturated_sec (h : E.OnGeneric B β) {V : P.Mod} [Module.Finite P.A V] (l : P.supp V ⊆ P.zeros I) :
    P.SaturatedOn (horizontal B I) (E.sec V).el := by
  have := (h.regularNear I).out V l
  obtain ⟨e, -⟩ := E.exists_secIso V
  obtain ⟨N, -, h⟩ := h
  obtain ⟨r, R⟩ := B.exists_restricts (eqToIso h.symm)
  exact (Map.saturatedOn_tensor (T := horizontal B I) R.bijective V fun y z => ⟨l z, ((family B).range_pt_fibre isGeneric.1).le ⟨y, rfl⟩⟩).of_equiv (Mod.equiv e.symm)

theorem exists_restricts (h : E.OnGeneric B β) : ∃ N : B.generic.Sheaf C, N.IsCM β ∧
    ∃ r : (E.satOn (horizontal B I)).el →ₛₗ[B.genericMap.ring] (N.satOn (zeros _ (I.map B.genericMap.ring))).el, B.genericMap.Restricts r := by
  have := h.hasSat I
  obtain ⟨N, h, rfl⟩ := h
  exact ⟨N, h, B.exists_restricts ((isSat ..).exists_iso (h.isSat_res I)).choose⟩

end OnGeneric
end GrMod

namespace Variety.Params
variable (B β)

theorem eventually_detects (b : P.G) {z : P.Point} (hz : z ∈ horizontal B I) :
    ∀ᶠ n in atTop, ∀ {C : Type} [SmallCategory C] [Abelian C] {E : P.Sheaf C}, E.OnGeneric B β → (E.satOn (horizontal B I)).el.Detects b z n := by
  obtain ⟨y, hy, rfl⟩ := (B.image_zeros I).ge hz
  have := G.integral
  refine (GrMod.eventually_detects β (B.regularAlong I) G.weakLef b hy).mono fun n p C _ _ E h => ?_
  obtain ⟨N, h, r, R⟩ := h.exists_restricts I
  exact R.detects B.localises (p h)

theorem eventually_mono_jet (b : P.G) {z : P.Point} (hz : z ∈ horizontal B I) :
    ∀ᶠ n in atTop, ∀ {C : Type} [SmallCategory C] [Abelian C] {E : P.Sheaf C}, E.OnGeneric B β → ∀ (J : Ideal P.A) [P.Homog J],
      P.zeros J ⊆ P.zeros I → J ≤ z.near (z.ideal ^ n) → Mono ((E.jet (horizontal B I) (P.O.toQuot J)).app b) :=
  (B.eventually_detects β I b hz).mono fun _ p _ _ _ E h _ _ l => E.mono_jet (p h) hz (h.saturated_sec I (supp_quot_ring.le.trans l))

theorem eventually_retract (b : P.G) (n : ℕ) : ∀ᶠ n' in atTop, ∀ {C : Type} [SmallCategory C] [Abelian C] {E : P.Sheaf C}, E.OnGeneric B β →
    E.Retracts (horizontal B I) I b n n' := by
  obtain ⟨z, hz, -⟩ := B.exists_maximal I
  obtain ⟨r, le, det⟩ := ((eventually_ge_atTop n).and (B.eventually_detects β I b hz)).exists
  have := G.integral
  filter_upwards [eventually_ge_atTop r, GrMod.eventually_fractionsGlue β (B.regularAlong I) G.weakLef b r] with n' le' mend C _ _ E h
  obtain ⟨N, cm, _, R⟩ := h.exists_restricts I
  have : Mod.FractionsGlueOn _ _ I b r n' := R.mendsOn B.localises (mend cm)
  rw [B.image_zeros] at this
  exact E.retracts (h.regularNear I) (h.saturated_sec I) le le' hz hz.1 (det h) this

variable {π : P.Covering Γ} [B.Good π.I]

theorem exists_defined (b : P.G) (J : π.Compact) (j : P.O ⟶ J.V) {n : ℕ} (hj : π.I ^ n ≤ j.hom.ker) :
    ∃ (Δ : Finset Γ) (κ : Type) (_ : Fintype κ) (W : κ → π.Compact), ∀ {C : Type} [SmallCategory C] [Abelian C] [SemiLength C] {E : P.Sheaf C}
      {Ω : Type} [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] (c : E.Colouring π 𝒞), E.OnGeneric B β →
      ∃ (U U' : Coloured 𝒞 C) (d : U.obj ⟶ U'.obj) (q : kernel d ⟶ (E.satOn (horizontal B π.I)).obj b),
        U.density + U'.density ≤ ∑ l, (c.space (W l) b).density ∧ (∃ g : Γ → (U.obj ⟶ U'.obj), (∀ γ, U.IsMap γ U' (g γ)) ∧ d = ∑ γ ∈ Δ, g γ) ∧
        Epi q ∧ ∃ r : U ⟶ c.space J b, q ≫ (E.jet _ j).app b = kernel.ι d ≫ r.f := by
  obtain ⟨n', le, H⟩ := ((eventually_ge_atTop n).and (B.eventually_retract β π.I b n)).exists
  obtain ⟨Δ, κ, _, W, D⟩ := GrMod.exists_defined (horizontal B π.I) b J j hj le
  exact ⟨Δ, κ, ‹_›, W, fun c h => D c (h.flatOn π.I) (H h)⟩

theorem exists_density_le (d : P.Point → P.Mod → ℝ) (W : π.Compact) (b : P.G) :
    ∃ M : ℝ, ∀ {C : Type} [SmallCategory C] [Abelian C] [SemiLength C] {E : P.Sheaf C} {Ω : Type} [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω}
      [𝒞.Invariant Γ] (c : E.Colouring π 𝒞), E.OnGeneric B β → (∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → ∀ A, |c.cls x V A| ≤ d x V * 𝒞.mass A) →
      (c.space W b).density ≤ M := by
  obtain ⟨H, hH⟩ := Projective.exists_polarises (X := P)
  obtain ⟨A, good⟩ := GrMod.exists_good_sec W.V
  obtain ⟨n, gen, zero⟩ := ((hH.ample.eventually_generated 0).and <| A.eventually_all.2 fun a _ =>
    Mod.eventually_H_eq_bot β.polarises (B.polarises hH).ample β.g (b + a : P.G)).exists
  obtain ⟨m, S, e⟩ := gen.system
  obtain ⟨M, le⟩ := GrMod.exists_euler_le d W (S.deg + b)
  refine ⟨Fintype.card (Fin m) * M, fun {C _ _ _ E Ω _ _ 𝒞 _} c h l => (c.density_le W S rfl).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  have := c.regular
  refine c.density_le_of_euler (good E (fun x m => h.flatOn π.I x (W.supp_subset m)) _ fun a m i => ?_)
    (le c (h.flatOn π.I) fun x z V o A => le_of_abs_le (l x z V o A))
  obtain ⟨N, h, rfl⟩ := h
  rw [show S.deg + b + a = b + a + n • H by rw [e]; abel]
  exact (B.same N).H_eq_bot.1 (zero a m _ h.regular i)

end Variety.Params
end
end RamanujanBound
