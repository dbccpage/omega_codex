import Gln.GaussianModel.Ramanujan.Averaging.Means
import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.SpreadingOut
import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.Jets
import Gln.GaussianModel.Ramanujan.Sheaf.FormalSections

namespace RamanujanBound.Average

open CategoryTheory Variety GrMod Roots

noncomputable section

variable {k K : Type} [Field k] [Field K] {P : Variety k} [P.Projective] {D : LenCat K} {E F : P.Sheaf D} {x y : P.A} {c : K} {g : P.G}

theorem act_eq_iff (hx : x ∈ P.deg g) (hy : y ∈ P.deg g) :
    (∀ a b, g + a = b → E.act a b x = c • E.act a b y) ↔ ∀ m : E.el, x • m = scal E c (y • m) := by
  refine ⟨fun h m => ?_, fun h a b e => obj_ext fun m => by rw [← scal_of, ← smul_of _ _ hx e, ← smul_of _ _ hy e, h]⟩
  induction m using mod_induction with
  | add _ _ a b => simp only [smul_add, map_add, a, b]
  | of a m => rw [smul_of _ _ hx rfl, smul_of _ _ hy rfl, scal_of, h _ _ rfl]

theorem act_eq_of_surjOn {T} {f : E ⟶ F} (s : P.SurjOn T f.el.hom) (sat : P.SaturatedOn T F.el) (hx : x ∈ P.deg g) (hy : y ∈ P.deg g)
    (h : ∀ a b, g + a = b → E.act a b x = c • E.act a b y) : ∀ a b, g + a = b → F.act a b x = c • F.act a b y := by
  rw [act_eq_iff hx hy] at h ⊢
  refine LinearMap.congr_fun (sat.hom_ext s (u := x • .id) (v := scal F c ∘ₗ (y • .id)) fun m => ?_)
  have := congr(modMap (FreydMitchellEmbedding D) $(show (c • 𝟙 E) ≫ f = f ≫ (c • 𝟙 F) by simp) (y • m))
  rw [modMap_comp, modMap_comp] at this
  exact (map_smul f.el.hom x m).symm.trans ((congrArg f.el (h m)).trans (this.trans (congrArg _ (map_smul f.el.hom y m))))

variable [Algebra k K] {B : P.Params} {R : Roots B} {a : Fin R.s → K}

variable (R a E) in
structure Roots.Below : Prop where
  scalar : Scalar K E
  eqn (v) (g : P.G) : E.act g (B.deg (B.block v) + g) (B.eqn v) = (R.sym v).aeval a • E.act g _ (B.lead (B.block v))

theorem Roots.Below.of_surjOn (h : R.Below E a) {T} {f : E ⟶ F} (s : P.SurjOn T f.el.hom) (sat : P.SaturatedOn T F.el) : R.Below F a :=
  ⟨fun b c => by
    simpa using act_eq_of_surjOn (c := algebraMap k K c) s sat (SetLike.algebraMap_mem_graded P.deg c) P.one_mem
      (fun a _ e => by obtain rfl := (zero_add a).symm.trans e; simpa using h.scalar a c) b b (zero_add b),
    fun v _ => act_eq_of_surjOn s sat (B.eqn_mem v) (B.lead_mem _) (by rintro _ _ rfl; exact h.eqn ..) _ _ rfl⟩

variable {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : P.Covering Γ} {𝒞 : Colours Ω} [𝒞.Invariant Γ]

abbrev onPatch (Q : π.Patch) : π.Compact := ⟨Q.T, P.O.quot Q.J, supp_quot_ring.trans_le Q.base⟩

variable (R π 𝒞 D) in
structure Lifted where
  a : Fin R.s → K
  E : P.Sheaf D
  col : E.Colouring π 𝒞
  below : R.Below E a
  [isRegular : E.IsRegular]
  [hasSat : HasSat (horizontal B π.I) E]
  saturated (V : π.Compact) : P.SaturatedOn (horizontal B π.I) (E.sec V.V).el

namespace Lifted

attribute [instance] isRegular hasSat

variable (l : Lifted D R π 𝒞) {n : ℕ} (G : Graph (horizontal B π.I) n) (Q : π.Patch)

instance : l.E.RegularNear π.Z := l.col.regular
instance : (l.E.tensor (P.O.quot Q.J)).IsRegular := l.col.regular.out _ (onPatch Q).supp_subset

theorem onFibre : R.OnFibre π.I l.a (l.E.satOn (horizontal B π.I)) :=
  have := l.below.of_surjOn (fun x h => ((l.E.isoNear_toSatOn _).isoOn x h).2) (l.E.saturated (horizontal B π.I))
  ⟨this.scalar, l.E.saturated _, this.eqn⟩

theorem onFibre_sec : R.OnFibre π.I l.a (l.E.sec (onPatch Q).V) :=
  have := (l.below.of_surjOn (fun x h => ((l.E.isoNear_toSatOn _).isoOn x h).2) (l.E.saturated .univ)).of_surjOn
    (l.E.surjOn_jet (V := (onPatch Q).V) (w := P.O.toQuot Q.J) (Set.subset_univ _) (Submodule.mkQ_surjective _)) (GrMod.saturated ..)
  ⟨this.scalar, l.saturated _, this.eqn⟩

variable [P.Integral]

abbrev sheaf : (R.stage n).Sheaf D := l.onFibre.spread G

abbrev chart : π.ColChart 𝒞 (R.toBase n) D where
  P := Q
  S := GrMod.colour ((l.onFibre_sec Q).spread G) (fun A => OnFibre.spreadMap G _ _ (l.col.e (onPatch Q) A))
    (fun b => (l.col.space (onPatch Q) (R.δ G b)).rules) fun _ => l.col.bounded (onPatch Q) _
  saturated := ((l.onFibre_sec Q).lies G).saturated.mono (Set.subset_univ _)
  kills a b x m := by
    refine Stage.act_eq_zero (Module.mem_annihilator.2 (((l.onFibre_sec Q).lies G).toBase_ring_smul_el_eq_zero (J := Q.J) (fun a b x m => ?_) x m)) a b
    rw [← cancel_mono (((l.onFibre_sec Q).resIso G).hom.app b), Hom.comm, Stage.act_eq_zero, Limits.comp_zero, Limits.zero_comp]
    have : x • (.id : (onPatch Q).V →ₗ[P.A] _) = 0 := Submodule.linearMap_qext _ (LinearMap.ext_ring
      ((Submodule.Quotient.mk_eq_zero _).2 (Q.J.mul_mem_right 1 m)))
    have := congrArg l.E.secLin this
    rw [secLin_smul, secLin_id, secLin_zero] at this
    exact Module.mem_annihilator.2 (LinearMap.congr_fun this)
  scalar b c := by rw [Map.Linear.commutes]; exact (l.onFibre_sec Q).scalar_spread G b c

abbrev jet : l.sheaf G ⟶ (l.chart G Q).M := l.onFibre.spreadMap G (l.onFibre_sec Q) (l.E.jet _ (P.O.toQuot Q.J))

end Lifted

variable [P.Integral] {A : Type} [Fintype A] {D' : LenCat K} (M : Mean A D D') (l : A → Lifted D R π 𝒞) {n : ℕ} (G : Graph (horizontal B π.I) n)
  (Q : π.Patch)

abbrev corner : (R.stage n).Sheaf D' := M.sheaf fun a => (l a).sheaf G

abbrev cornerChart : π.ColChart 𝒞 (R.toBase n) D' := M.chart Q (fun a => (l a).chart G Q) fun _ => rfl

abbrev cornerJet : corner M l G ⟶ (cornerChart M l G Q).M := M.hom fun a => (l a).jet G Q

end

end RamanujanBound.Average
