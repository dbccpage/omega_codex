import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.GroundRingLattices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.AlmostRegularComplex
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.Main

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Limits GenericFibreTheory.Rational Hodge
open FormsAsCovers.Language.Thick (coh)
open FormsAsCovers.Rate.Fast (HasRows toSpaces len_toSpaces rank_toSpaces)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} [Ring R] [BigLength R]

theorem exists_span_rounding {M Δ} (L : Rounding 𝔸 Δ M) (fin : HasRows (R := R) M) :
    ∃ (Q : _) (u : Q ⟶ toSpaces.obj ⟨M, fin⟩) (v : Q ⟶ coh 0 L.cx), ∀ a ∈ Δ, IsIso (u.app a) ∧ IsIso (v.app a) := by
  let t : L.K.homology 0 ⟶ Transport.Frame.rowsOf L.cx := Transport.Frame.liftToModuleHom ((FormsAsCovers.Rate.Roof.toRows 𝔸 R 0).app L.K)
  have rows : HasRows (Transport.Frame.rowsOf L.cx) := fun a => (Transport.Frame.length_gradedPoints_obj _ a).trans_ne ENNReal.ofReal_ne_top
  let i : coh 0 L.cx ≅ toSpaces.obj ⟨_, rows⟩ := GrMod.isoMk (fun a => ObjectProperty.isoMk _ ((Transport.Frame.pointsIso R).app _))
    fun a b x => ObjectProperty.hom_ext _ ((Transport.Frame.pointsIso R).hom.naturality ((coh 0 L.cx).act a b x).hom)
  let f := biprod.lift L.π t
  have small : HasRows (image f) := fun a => have := preservesBinaryBiproducts_of_preservesBiproducts (GrMod.eval 𝒜 (ModuleCat.{0} R) a); ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨fin a, rows a⟩) ((objectLength_le_of_mono ((GrMod.eval 𝒜 _ a).map (image.ι f))).trans
    ((objectLength_congr ((GrMod.eval 𝒜 _ a).mapBiprod _ _)).trans (objectLength_biprod ..)).le)
  refine ⟨toSpaces.obj ⟨_, small⟩, toSpaces.map ⟨image.ι f ≫ biprod.fst⟩, toSpaces.map (Y := ⟨_, rows⟩) ⟨image.ι f ≫ biprod.snd⟩ ≫ i.inv, fun a m => ?_⟩
  let F := GrMod.eval 𝒜 _ a ⋙ toQuot R
  have x : F.map (factorThruImage f) ≫ F.map (image.ι f ≫ biprod.fst) = F.map L.π := by rw [← F.map_comp, image.fac_assoc, biprod.lift_fst]
  have y : F.map (factorThruImage f) ≫ F.map (image.ι f ≫ biprod.snd) = F.map t := by rw [← F.map_comp, image.fac_assoc, biprod.lift_snd]
  have := L.iso a m
  have : IsIso (F.map L.π) := (toQuot R).map_isIso (L.π.app a)
  have := FormsAsCovers.Rate.Roof.isIso_toRows (L.saturated a m) 0
  have : IsIso (F.map t) := ((toQuot R).map_comp ((Transport.Frame.toPoints R).app _) ((Transport.Frame.points R).map (((FormsAsCovers.Rate.Roof.toRows 𝔸 R 0).app L.K).app a))).symm ▸
    IsIso.comp_isIso' inferInstance inferInstance
  have := mono_of_mono_fac x
  have := isIso_of_mono_of_epi (F.map (factorThruImage f))
  exact ⟨(ObjectProperty.isIso_hom_iff _).1 (IsIso.of_isIso_fac_left x), IsIso.comp_isIso' ((ObjectProperty.isIso_hom_iff _).1 (IsIso.of_isIso_fac_left y))
    ((GrMod.isIso_iff i.inv).1 inferInstance a)⟩

omit [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] in
theorem exists_span_comp {T A M Q N : GrMod 𝒜 (Spaces R)} (f : T ⟶ A) (g : T ⟶ M) (u : Q ⟶ M) (v : Q ⟶ N) : ∃ (Z : _) (x : Z ⟶ A) (y : Z ⟶ N),
    ∀ a, IsIso (u.app a) → IsIso (v.app a) → isoError (x.app a) + isoError (y.app a) = isoError (f.app a) + isoError (g.app a) := by
  refine ⟨_, pullback.fst g u ≫ f, pullback.snd g u ≫ v, fun a i _ => ?_⟩
  have k : IsPullback ((pullback.fst g u).app a) ((pullback.snd g u).app a) (g.app a) (u.app a) := (IsPullback.of_hasPullback g u).map (GrMod.eval 𝒜 _ a)
  have := k.isIso_fst_of_isIso
  change isoError (_ ≫ f.app a) + isoError (_ ≫ v.app a) = _
  simp only [isoError_eq]
  rw [rank_epi_comp, rank_comp_mono, ← rank_comp_mono ((pullback.snd g u).app a) (u.app a), ← k.w, rank_epi_comp, len_congr (asIso ((pullback.fst g u).app a)),
    ← len_congr (asIso (v.app a)), len_congr (asIso (u.app a))]

end

variable {P K : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [OpField K]

theorem exists_span_relation {A B : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (x : HasRows A) (y : HasRows B) (R : ∀ a, Submodule Kᵐᵒᵖ (A.obj a × B.obj a))
    (keeps : ∀ ⦃a b s⦄, s ∈ Y.all.deg H (b - a) → R a ≤ (R b).comap ((A.act a b s).hom.prodMap (B.act a b s).hom)) :
    ∃ (Z : _) (u : Z ⟶ toSpaces.obj ⟨A, x⟩) (v : Z ⟶ toSpaces.obj ⟨B, y⟩), ∀ a r, Rk (R a) ⊥ = r → elen (A.obj a) = r → Rk ((R a).map (.fst ..)) ⊥ = r → Rk ((R a).map (.snd ..)) ⊥ = r →
      isoError (u.app a) + isoError (v.app a) = (elen (B.obj a)).toReal - r.toReal := by
  let Z : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ) := .mk' (fun a => .of _ (R a)) (fun a b s m => ModuleCat.ofHom (LinearMap.restrict _ (keeps m)))
    (fun _ _ _ _ _ _ => by ext <;> simp) (fun _ _ => by ext <;> simp) fun a b c x y m n _ => by
      obtain ⟨⟨s, k, rfl⟩, t, l, rfl⟩ := And.intro (exists_of m) (exists_of n)
      ext <;> simp [← of_mul l k (sub_add_sub_cancel c b a), ← act_of _ k l]
  have fin : HasRows Z := fun a => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨x a, y a⟩) ((Rk.top_bot_subtype (R a)).trans_le
    ((Rk.mono (X' := .prod ⊤ ⊤) (by simp) Submodule.prod_bot.le).trans (Rk.prod ..).le))
  let u : Z ⟶ A := GrMod.homMk (fun a => ModuleCat.ofHom (.fst .. ∘ₗ (R a).subtype)) fun _ _ _ m => by rw [GrMod.mk'_act m]; rfl
  let v : Z ⟶ B := GrMod.homMk (fun a => ModuleCat.ofHom (.snd .. ∘ₗ (R a).subtype)) fun _ _ _ m => by rw [GrMod.mk'_act m]; rfl
  refine ⟨toSpaces.obj ⟨Z, fin⟩, toSpaces.map ⟨u⟩, toSpaces.map ⟨v⟩, fun a r e₀ e₁ e₂ e₃ => ?_⟩
  rw [← (R a).range_subtype, ← LinearMap.range_comp] at e₂ e₃
  rw [isoError_eq, isoError_eq, rank_toSpaces, rank_toSpaces, len_toSpaces, len_toSpaces, len_toSpaces, e₁, (Sub.erank_eq (u.app a)).trans e₂, (Sub.erank_eq (v.app a)).trans e₃,
    show elen (Z.obj a) = r from (Rk.top_bot_subtype _).trans e₀]; ring

variable (X) in
theorem exists_complex [NeZero d] : ∀ᶠ C : ℝ in atTop, ∀ {Y : X.Over} {H} {p : Deg H} {K ω 𝒵 s} {N : Y.Mod H} (J) (h : IsDeep p (2 * K) ω 𝒵 N s), IsAmple (Y.all.rich H) p → d + 1 ≤ K →
    Tendsto ω (𝓝[>] 0) (𝓝 0) → ∃ E : (X.self.all.axes H).Mod Y.Cᵐᵒᵖ, (Transport.AreSmall Y 𝒵 (C⁻¹ • p) → ExactTestTheory.Belongs 𝒵 E) ∧ Transport.size p E ≤ s ∧
      (∀ θ ∈ Set.Ioc 0 1, Hodge.thinOf p θ E ≤ modulus d ω s θ) ∧ (∀ a, In K p a → Transport.Frame.irreg E a = 0 ∧ E.obj.chi a = dim N a) ∧
      ∃ (M Q : _) (i : toSpaces.obj ⟨((shift Y J).map (H := H) (H' := H) (Tests.Space.polar H).2).res N, fun _ => h.finite _⟩ ⟶ M) (u : Q ⟶ M) (v : Q ⟶ coh 0 E),
        ∀ a, In K p a → IsIso (i.app a) ∧ IsIso (u.app a) ∧ IsIso (v.app a) := by
  obtain ⟨C₀, z, one, -, all⟩ := Transport.Frame.exists_sharp d
  filter_upwards [tendsto_inv_atTop_zero.eventually_le_const (Transport.Frame.tiny_spec (d := d) one).1] with C tiny Y H p K ω 𝒵 s N J h am l lim
  obtain ⟨L, size, thin⟩ := h.rounding am l
  have K1 : 1 ≤ K := le_trans (by simp) l
  have m : SameDegrees H H id := ⟨(Tests.Space.polar H).2, 1, one_pos, by simpa using Transport.convex_zero⟩
  let e := shift Y J
  refine ⟨(e.cx m).obj L.cx, fun small => ?_, (e.size_directImage ..).trans_le size, fun θ i => (e.thinOf_cx_le ..).trans (thin θ i), fun a i => ⟨?_, (congrFun (e.chi_directImage ..) a).trans (L.chi_eq i)⟩, ?_⟩
  · have thick := L.isThick am l fun ε q => by
      filter_upwards [lim.eventually_le_const q, Ioc_mem_nhdsGT one_pos] with θ a b n i using (h.kernels n (Finset.mem_range_succ_iff.1 i) θ b).mono a
    have fine : Transport.IsFine 𝒵 (K • p) L.cx := ⟨L.regular fun _ => id, thick, L.isOver (fun a _ => h.plain.isOver a) fun w i a x b y =>
      (h.mono am (K := K) (by linarith)).kills w i (small w i).1 a b x y⟩
    obtain ⟨σ, sharp⟩ := all ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ p am
    refine e.belongs_directImage m (Z' := 𝒵) ⟨thick, Set.forall_mem_image.2 fun w i => ?_, nofun⟩ fun w i => ⟨(small w i).1, i⟩
    convert sharp.kills (fun w i => (small w i).imp_right (.imp fun _ => .imp_right (In.mono · (cvx am) tiny)))
      (fine.of_subset fun a k => In.mono (K := 1) (by rwa [← one_smul ℝ p] at k) (cvx am) K1) i using 2
    exacts [Subtype.ext (ite_eq_left (small _ i).1), rfl]
  · exact Transport.Regular.irreg (A := X.self.all.rich H) (h := K • p) (fun a i j n => (congrFun (hl_directImage (A := Y.all.rich H) (e.proper m.mem).axes m.ample L.cx a) j).trans (L.hl_cx_eq_zero_of_ne i n)) i
  obtain ⟨⟨Q, u, v, k⟩, ⟨j⟩⟩ := And.intro (exists_span_rounding L h.finite) (e.nonempty_coh_cx_iso_res m L.cx 0)
  let F := GrMod.restrictF (C := Spaces Y.Cᵐᵒᵖ) (e.map m.mem).deg (e.map m.mem).alg (e.map m.mem).alg_mem
  refine ⟨F.obj (toSpaces.obj ⟨N, h.finite⟩), _, GrMod.homMk (fun _ => 𝟙 _) fun a b x i => ?_, F.map u, F.map v ≫ j.inv, fun a i =>
    ⟨IsIso.id _, (k _ i).1, IsIso.comp_isIso' (k _ i).2 ((GrMod.isIso_iff j.inv).1 inferInstance a)⟩⟩
  refine (Category.comp_id _).trans (.trans (.trans ?_ (GrMod.restrict_act _ _ (e.map m.mem).alg_mem (toSpaces.obj ⟨N, h.finite⟩) i).symm) (Category.id_comp _).symm)
  exact ObjectProperty.hom_ext _ (congrArg (toQuot _).map (GrMod.restrict_act _ _ (e.map m.mem).alg_mem N i))

end FormsAsCovers.Summit.Robustness.Covers
