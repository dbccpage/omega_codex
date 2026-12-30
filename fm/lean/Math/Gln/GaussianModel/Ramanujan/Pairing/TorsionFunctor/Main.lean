import Gln.GaussianModel.Ramanujan.Pairing.TorsionFunctor.FibreCoordinates
import Gln.GaussianModel.Ramanujan.Pairing.TorsionFunctor.Functor
import Gln.GaussianModel.Ramanujan.Module.Main
import Gln.GaussianModel.Ramanujan.Module.Large.OrdinaryCohomology
import Gln.GaussianModel.Ramanujan.Lifting.Quotient

noncomputable section
namespace RamanujanBound.Pairing
open CategoryTheory Limits Function Variety TensorProduct Lift

variable {k : Type} [Field k] {P : Variety k} (c : Coords P) (𝒜 : P.Alg) (I : Ideal P.A) [P.Homog I] {R : Type} [Ring R] {B : P.Params}

abbrev Coords.cutHom : Axes.Hom (c.axes 𝒜) ((c.cut I).axes (cutAlg 𝒜 I)) := ⟨.id P.G, toCut 𝒜 I, fun _ _ => toCut_mem, rfl, fun _ => toCut_algebraMap ..⟩

variable {𝒜 I}

def Coords.resIso {M : GrMod 𝒜.deg (ModuleCat.{0} R)} (h : LiesOn I M) : M ≅ ((c.cutHom 𝒜 I).res R).obj h.module :=
  GrMod.isoMk (fun _ => .refl _) fun a b x => ((h.act_toCut a b _).trans (M.act_decompose a b x)).symm

variable (𝒜 I R) in
def Coords.fullyFaithful : ((c.cutHom 𝒜 I).res R).FullyFaithful where
  preimage f := GrMod.homMk f.app fun a b _ h => by
    obtain ⟨x, m, rfl⟩ := exists_toCut h
    have e M : (((c.cutHom 𝒜 I).res R).obj M).act a b x = M.act a b (toCut 𝒜 _ x) := GrMod.restrict_act _ _ (c.cutHom 𝒜 I).mem M m
    rw [← e, ← e]; exact f.comm a b x

theorem Coords.nonempty_reduction (reg : P.RegularSeq 𝒜.B (B.forms.map Form.val)) (R : Type) [Ring R] : Nonempty (Reduction R B (c.cutHom 𝒜 B.ideal)) := by
  have β := c.base 𝒜
  let U := (c.cutHom 𝒜 B.ideal).res R
  let T := β.times R (P.O.quot B.ideal)
  have ff : U.FullyFaithful := c.fullyFaithful ..
  have lies M : LiesOn B.ideal (T.obj M) := liesOn_span (fun v => ⟨_, B.eqn_mem v⟩) fun v a b => by
    ext m
    exact Axes.smul_of_eq_zero.1 (β.kills_times (J := B.ideal) (fun _ m => Module.mem_annihilator.1 (Ideal.annihilator_quotient.ge m)) M _
      (Ideal.subset_span (Set.mem_range_self v)) _) b
  have unit M : ∃ q : M ⟶ (β.times R (P.O.quot B.ideal)).obj M, ∀ t, β.el M _ (Tot.map q t) = t ⊗ₜ 1 := by
    obtain ⟨u, e⟩ : ∃ u : Tot M →ₗ[R] Tot M ⊗[P.A] P.O.quot B.ideal, ∀ t, u t = t ⊗ₜ 1 := ⟨⟨⟨(· ⊗ₜ 1), fun _ _ => add_tmul ..⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
    replace e t : β.el M _ (((β.el M _).symm.toLinearMap ∘ₗ u) t) = t ⊗ₜ 1 := ((β.el M _).apply_symm_apply _).trans (e t)
    obtain ⟨q, h⟩ := Tot.exists_hom ((β.el M _).symm.toLinearMap ∘ₗ u) (fun x t => (β.el M _).injective (by rw [β.elementMap_smul, e, e]; rfl))
      fun a m => β.mem_range (by rw [e]; exact β.tmul_mem ⟨m, rfl⟩ ⟨1, P.one_mem, rfl⟩ (by simp))
    exact ⟨q, h ▸ e⟩
  choose q hq using unit
  have := ff.full
  have := ff.faithful
  have ess M : U.essImage (T.obj M) := ⟨_, ⟨(c.resIso (lies M)).symm⟩⟩
  obtain ⟨F, ⟨i⟩⟩ : ∃ F, Nonempty (F ⋙ U ≅ T) := ⟨_, ⟨Functor.essImage.liftFunctorCompIso T U ess⟩⟩
  have := Functor.additive_of_iso i.symm
  have := F.additive_of_comp_faithful U
  refine ⟨reg, fun v => toCut_eq_zero.2 ?_, ff, F, fun M => q M ≫ i.inv.app M, fun {M N} f => ?_, fun M => ?_, fun M t => ?_⟩
  · rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem_smul (Ideal.subset_span ⟨v, rfl⟩) trivial
  · have : f ≫ q N = q M ≫ (β.times R _).map f := β.hom_ext fun t => by rw [← Tot.map_map, ← Tot.map_map, β.elementMap_map, hq, hq]; rfl
    rw [reassoc_of% this, Category.assoc]; exact _ ≫= (i.inv.naturality f).symm
  · suffices Epi (q M) from epi_comp ..
    refine Tot.epi_of_surjective fun t => ?_
    obtain ⟨⟨s⟩, e⟩ := (tensorQuotEquivQuotSMul (Tot M) B.ideal).symm.surjective (β.el M _ t)
    exact ⟨s, (β.el M _).injective ((hq M s).trans e)⟩
  · rw [← Tot.map_map, map_eq_zero_iff _ (Tot.map_injective (i.inv.app M)), ← (β.el M _).map_eq_zero_iff, hq, ← Submodule.Quotient.mk_eq_zero]
    exact (tensorQuotEquivQuotSMul (Tot M) B.ideal).symm.map_eq_zero_iff (x := Submodule.Quotient.mk t)

variable [P.Projective]

theorem Coords.good {C : LenCat k} {M : GrMod 𝒜.deg C} (r : (under M).el.Regular c.S.deg 0) (W : Enlargement C) (n : ℕ) :
    (c.axes 𝒜).Good (M.map W.F) (n • c.S.deg) :=
  have E : (c.affine 𝒜).Elements id (M.map W.F) ((under M).mod W.F) :=
    ⟨fun _ _ => rfl, (under M).of W.F, (under M).of_injective W.F, (under M).mem_deg W.F, (under M).of_act W.F⟩
  (E.good_iff _).2 (zero_add (n • c.S.deg) ▸ GrMod.regular_mod (𝟭 C) W.F c.polarises r n)

variable {Γ Ω : Type} [Group Γ] {π : P.Covering Γ} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] (O : π.Operators 𝒞)
  {z : P.Point} (hz : z ∈ π.Z)

theorem Coords.exists_sections (p : ℕ) [Fact p.Prime] [CharP k p] (reg : P.RegularSeq O.B (B.forms.map Form.val))
    (perfect : (P.cut B.ideal).Perfect (cutSheaf B.ideal z)) : ∃ (b : ℕ) (Z : Fin (c.r + 1) → ℝ), ∀ φ : (𝒞 → ℝ) →ₗ[ℝ] ℝ,
    (∀ ν b, (∀ A A', Disjoint A A' → ν (A ⊔ A') = ν A + ν A') → (∀ A, |ν A| ≤ b) → |φ ν| ≤ b) → ∀ C : LenCat k, ∃ (D : LenCat k)
    (Φ : ObjectProperty.FullSubcategory (fun M : GrMod O.deg C => (under M).el.Regular c.S.deg 0 ∧ Nil (.range (algebraMap P.A O.B ∘ B.eqn)) M) ⥤ D),
    Φ.Additive ∧ (∀ M, LiesOn B.ideal M.obj → len (Φ.obj M) = ∑ n, Z n * len (M.obj.obj (n.1 • c.S.deg)) + φ (c.cls O B.ideal hz M.obj)) ∧
    (∀ {M N Q : ObjectProperty.FullSubcategory _} (f : M ⟶ N) (g : N ⟶ Q), ShortOn (.range fun n : ℕ => n • c.S.deg) f.hom g.hom → Short (Φ.map f) (Φ.map g)) ∧
    ∀ K : Sequence (ObjectProperty.FullSubcategory _), (∀ j, K.d j ≫ K.d (j + 1) = 0) →
      (∀ n ≤ b, Resolves K.m (X := fun j => GrMod.obj (K.X j).obj (n • c.S.deg)) fun j => GrMod.Hom.app (K.d j).hom _) →
      Resolves K.m (X := fun j => Φ.obj (K.X j)) fun j => Φ.map (K.d j) := by
  obtain ⟨v, std⟩ := Axes.exists_standard (c.regular O.resolvable)
  obtain ⟨v₀, std₀⟩ := Axes.exists_standard (c.regular_cut O.resolvable reg)
  choose w turns using fun j => Axes.eventually_turns (c.axes O.toAlg) (B.deg j)
  let s : Scale c.r := ⟨1 / 10, by simp, le_rfl, 0, v + v₀ + ∑ j, w j⟩
  have admits := c.admits O B.ideal hz perfect
  obtain ⟨K, le⟩ := admits.exists_cls_le (c.fibreColourSections O B.ideal hz)
  refine ⟨s.b₁.toNat, fun n => 4 * K * s.C * (s.coef n).re, fun φ small C => ?_⟩
  have same (A : Type) [Ring A] [Algebra k A] : SameChar A (large C).R :=
    ⟨p, Fact.out, by simp [← map_natCast (algebraMap k A)], by simp [← map_natCast (algebraMap k (large C).R)]⟩
  obtain ⟨S, std⟩ := std s (by dsimp [s]; omega) (large C).R
  obtain ⟨S₀, std₀⟩ := std₀ s (by dsimp [s]; omega) (large C).R
  obtain ⟨D, Φ, _, ln, res⟩ := RegularTorsion.exists_functor (W := large C) (T := B)
    (P := fun M : GrMod O.deg C => (under M).el.Regular c.S.deg 0 ∧ Nil (.range (algebraMap P.A O.B ∘ B.eqn)) M)
    ⟨fun h => c.good h.1 _, fun h v => (h.2 _ ⟨v, rfl⟩).exists⟩ std rfl (β := c.base O.toAlg)
    (chart_lo (ε := s.ε) (s.le.trans (by linarith [Real.two_le_pi])) fun j =>
      turns j s (le_add_left (Finset.single_le_sum (by simp) (Finset.mem_univ j))) _ S std)
    (c.nonempty_reduction reg _).some std₀ ((admits.cls_additive (c.fibreColourSections O B.ideal hz)).map φ.toAddMonoidHom) K.cast_nonneg
    fun E => small _ _ (fun _ _ => admits.cls_sup _ (admits.fin E.property)) (le _ E)
  refine ⟨D, Φ, ‹_›, fun M h => ?_, fun {M N Q} f g h => ?_, fun K dd h => res _ _ dd fun n m => ?_⟩
  · obtain ⟨i⟩ : Nonempty (((c.cutHom O.toAlg B.ideal).res (large C).R).obj (h.module.map (large C).F) ≅ M.obj.map (large C).F) :=
      ⟨GrMod.isoMk (fun _ => .refl _) fun a b x => (large C).F.congr_map ((h.act_toCut a b _).trans (M.obj.act_decompose a b x))⟩
    replace i := ((c.cutHom O.toAlg B.ideal).pushOf _).app _ ≪≫ (Axes.of _ _).mapIso i
    rw [c.cls_eq O _ hz h]
    exact ln M ⟨_, ((c.cutHom O.toAlg B.ideal).esize_push ..).symm.trans_lt ((isFin_regular (c.good M.property.1 _)).of_iso i.symm)⟩ i
  · let Y : ℕ → _ := fun | 0 => M | 1 => N | _ + 2 => Q
    let d : ∀ j, Y j ⟶ Y (j + 1) := fun | 0 => f | 1 => g | _ + 2 => 0
    obtain ⟨mono, ex⟩ := res 2 d (fun | 0 => ObjectProperty.hom_ext _ h.zero | _ + 1 => comp_zero) fun n m => by
      lift n to ℕ using (Finset.mem_Icc.1 m).1
      have s := h.short ((n : ℤ) • c.S.deg) ⟨n, by simp⟩
      exact ⟨s.mono, fun | 0, _ => s.exact | 1, _ => ⟨comp_zero, (ShortComplex.exact_iff_epi _ rfl).2 s.epi⟩⟩
    exact ⟨mono, ex 0 two_pos, (ex 1 one_lt_two).2.epi_f (Φ.map_zero ..)⟩
  · rw [Finset.mem_Icc] at m
    lift n to ℕ using m.1
    rw [natCast_zsmul]; exact h n (by omega)

end RamanujanBound.Pairing
