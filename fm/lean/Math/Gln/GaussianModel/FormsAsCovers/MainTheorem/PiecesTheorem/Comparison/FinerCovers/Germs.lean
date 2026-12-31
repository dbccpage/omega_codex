import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerCovers.JointAtlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.BoundedFunctions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.SubmoduleOfSubspace

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal Model Model.Over Closed
open Grand.Limit (Divisors)
open OpHom (ofFEmb)
open scoped Grand.Volume

local notation "I" => ℕ × ℕ × ℕ
variable {L : Lin} [World L] [Arith L] {F F' : CoverField L} {P P' P₁ : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [FormsAsCovers.Graph.Meets 1 P₁] [Divisors P'] {X : Model P' d'} {W : Counted P}
  {W' : Counted P₁} {𝓣 : F.Two} {𝓣' : F'.Two} {S : Set (Op F.lin)} {S' : Set (Op F'.lin)} {H : W.Holds 𝓣} {H' : W'.Holds 𝓣'} {B : Diagonal.Base 𝓣 S} {B' : Diagonal.Base 𝓣' S'} {A : W.Atlas}
  {A' : W'.Atlas} {r : Fin 2 → ℚ} {Y : X.Over} {i : Op (Far.Const L) →ₒ Y.C} {M : ClosureSquareData i} {pull : (P → ℝ) → P' → ℝ} {f : A.model.Lower X pull} {K : (convex P').Convex}
  [IsCover F] [IsCover F'] {N : FinerBase H' B' A' r Y M} {U : ConstantCompositum (toFn ((marked H).flow r) f Y)} {E : M.CompositumEmbedding U.change} (𝒥 : Joint B N E) (Λ : (thin U.change B).Layout)
  (h : IsBase ((marked H).flow r) B A) (dom : ∀ v, pull (poles ((marked H).flow r) v) ∈ Deg K) (R : (𝒥.finerBaseComparison₂ Λ).Trivial N.flat) {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (z : Zone (Weil L) G) {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (inf : rows.Infinite)

local notation "𝐠" => ContainsCurveConstants.isGeneric (ClosureSquareData.hosts M)

omit [IsCover F] in
set_option backward.isDefEq.respectTransparency false in
theorem ClosureSquareData.mem_inner [IsCover F] [(M.tame z count apart).IsNormal] (le : F.field ≤ F'.field) {V : Subgroup G} (closed : IsClosed (V : Set G))
    (fixed : (M.hosts.action z).fixedBy V = square F' M.k M.σ) {Z cl} (alg : (𝐠).algebraic F tripleUltrafilter cl (((𝐠).whole tripleUltrafilter).incl Z)) (h : (M.tame z count apart).Fixes V Z) :
    (𝐠).inner F' tripleUltrafilter (((𝐠).whole tripleUltrafilter).incl Z) := by
  have : CompactSpace V := isCompact_iff_compactSpace.1 closed.isCompact
  let τ : Action V M.Ω := ⟨(M.hosts.action z ·), (M.hosts.action z).one_apply, fun _ _ => (M.hosts.action z).mul_apply _ _, fun X => ((M.hosts.action z).continuous X).comp continuous_subtype_val⟩
  obtain ⟨Q, _, _, _, _, _, π, ρ, -, onto, faithful, (eq : ∀ g, ρ (π g) = M.hosts.action z g.1)⟩ := τ.exists_faithful
  have all {ι : Type} [Finite ι] (X : M.Ω.Sub ι) : (M.k ⊔ M.σ.range) X := M.hosts.gen.ge trivial
  obtain ⟨Γ, _, _, _, _, _, D, a, dense, act⟩ := (𝐠).exists_group le tripleUltrafilter cl (U := Q) ⟨fun g => (ρ g).toPartialFieldEmb _, fun _ _ _ => all _, fun _ => ρ.one_apply _, fun _ _ _ _ => ρ.mul_apply ..,
    fun _ => ρ.continuous _, fun g h => faithful g fun ι _ X => h ι X (all X), by simp [← fixed, all, onto.forall, eq]⟩
  obtain ⟨Z', same⟩ := SubField.exists_incl _ alg
  refine same ▸ (D.fixed_action.le (D.action.fixed_apply.2 fun g => dense.induction_on g (isClosed_eq (D.action.continuous Z') continuous_const) fun g => ?_)).2
  choose γ e using fun q => onto (g q)
  obtain ⟨x, rfl⟩ := ker_surjective Z
  have ker {x : Op (M.tame z count apart).L} {b : I → Op M.Ω} (e : (M.tame z count apart).ι x = UltraPower.mk tripleUltrafilter b) : ((𝐠).whole tripleUltrafilter).incl x.ker = Maass.ulim tripleUltrafilter (b · |>.ker) :=
    (Op.ker_map ..).symm.trans ((congrArg Op.ker ((toUltra tripleUltrafilter).injective (e.trans (toUltra_ultraproductOpHom ..).symm))).trans (by simp only [Op.ker, graph_ultraproductOpHom]; exact (Maass.ultralimit_comap ..).symm))
  obtain ⟨b, val⟩ := UltraPower.mk_surjective tripleUltrafilter ((M.tame z count apart).ι x)
  have moved := ker (((M.tame z count apart).ι_conj (fun q => (γ q).1⁻¹) x).trans ((congrArg _ val.symm).trans (Ground.move_mk ..)))
  replace moved := (congrArg (((𝐠).whole tripleUltrafilter).incl ·) ((Op.ker_map ..).trans (h _ fun q => inv_mem (γ q).2))).symm.trans moved
  refine (SubField.incl _).eq_iff.1 ((D.incl_action ..).trans ((congrArg (D _ ·) (same.trans (ker val.symm))).trans ((act _ _ (fun _ => all _) (ker val.symm ▸ alg)).trans
    (.trans (congrArg _ (funext fun q => ?_)) (same.trans moved).symm))))
  exact .trans (show ρ (g q) (Op.ker (b q)) = M.hosts.action z (γ q).1⁻¹⁻¹ (Op.ker (b q)) by rw [← e, eq, inv_inv]) (Op.ker_map ..).symm

theorem Joint.limHom_eq (J x) :
    limHom (B := M.ground z count apart) (Yoneda.placed N.guest.ψ J) (Yoneda.up 𝒥.j x) = limHom (B := M.ground z count apart) (Yoneda.placed E.ψ J) x := by
  obtain ⟨x, rfl⟩ := mk₃_surjective x
  exact (congrArg _ (up_mk ..)).trans ((limHom_mk ..).trans ((congrArg _ (funext fun _ => 𝒥.placed ..)).trans
    (limHom_mk (B := M.ground z count apart) (Yoneda.placed E.ψ J) x).symm))

set_option maxHeartbeats 1600000 in
theorem Joint.exists_germ (div : ∀ ε > 0, ∃ C, Divides H' A' ε C) {ρ : Type} [Fintype ρ] [DecidableEq ρ] {deg : ρ → Deg K} [IsChain Y deg] {o : Deg K} {V : Y.Mod K}
    {flat : Flat fun _ => V} {k : Deg K → ℕ} {Q : ∀ a : Deg K, Limit.IsConvex a.1 → (h.sites U Λ dom E z count apart inf).Row flat (a + o) (k a)} (Φ : (Sites.inner Q).Folding deg)
    (clears : (h.baseComparison₂ U Λ dom).Clears) (fold : ∀ s, (𝐠).inner F tripleUltrafilter (ofFEmb ((𝐠).whole tripleUltrafilter).incl (Φ.fold s)).graph) {x : Op (M.tame z count apart).L}
    (m : (𝐠).inner F' tripleUltrafilter (ofFEmb ((𝐠).whole tripleUltrafilter).incl x).graph) {ε : ℝ} (pos : 0 < ε) : ∃ b y : Op (M.tame z count apart).L, IsUnit b ∧ ‖x * b - y‖ ≤ ε ∧
      ∀ s, ∃ t, (∀ w, t ∣ w ↔ y ∣ w ∧ y ∣ Φ.fold s * w) ∧ ∀ j, ∃ g : Sites.Germ (𝒥.plane Λ h dom R) Q (a := deg j) fun l => Φ.V ⟨j, l⟩ () * t,
        g.Φ = limHom (B := M.ground z count apart) (Yoneda.placed N.guest.ψ (h.placing U Λ dom (C := M.ground z count apart) inf).J) := by
  have onto := h.onto U Λ dom (C := M.ground z count apart) inf
  obtain ⟨j, e⟩ := IsBase.exists_down N.U N.guest z count apart onto
  let ι := ofFEmb (SubField.inclusion ((𝐠).inner_le F' tripleUltrafilter))
  have same (x) : ofFEmb ((𝐠).whole tripleUltrafilter).incl (ι x) = ofFEmb ((𝐠).inner F' tripleUltrafilter).incl x := Op.graph_inj.1 (by simp [ι])
  have lift {a} (m : (𝐠).inner F' tripleUltrafilter (Op.graph a)) := (range_graph_iff ((𝐠).inner F' tripleUltrafilter).incl).1 ((SubField.range_incl _).ge m)
  have mem {x} (m : (𝐠).inner F' tripleUltrafilter (ofFEmb ((𝐠).whole tripleUltrafilter).incl x).graph) : x ∈ ι.toRingHom.range :=
    (lift m).imp fun _ e => (ofFEmb ((𝐠).whole tripleUltrafilter).incl).injective ((same _).trans e)
  have down {x} : (∃ a, (𝐠).inner F tripleUltrafilter (Op.graph a) ∧ (h.sites U Λ dom E z count apart inf).Φ x = toUltra tripleUltrafilter a) → Yoneda.up 𝒥.j x ∈ j.range := fun ⟨_, m, k⟩ => by
    obtain ⟨a, rfl⟩ := lift ((𝐠).inner_mono 𝒥.le tripleUltrafilter m)
    have := (e a).symm.trans ((𝒥.limHom_eq z count apart _ x).trans k).symm
    exact ⟨a, (AddMonoidHomClass.isometry_of_norm _ (norm_hom _)).injective this⟩
  exact Sites.exists_germ Φ (W := 𝒥.plane Λ h dom R) (j := j) ⟨fun c => down (E.const_inner z count apart _ c), fun m => down (E.sample_inner z count apart _ Λ m),
    fun x _ => N.base.exists_fraction N.U N.guest z count apart onto (scales_flow H' N.pos) div (𝒥.plane Λ h dom R).ring
      (fun v _ m => (eventually_ge_atTop v).mono fun _ l => (𝒥.plane Λ h dom R).mono l m) e x⟩ (𝒥.limHom_eq z count apart _) ι.toRingHom
    (fun x => (congrArg (toUltra tripleUltrafilter) (same x)).trans (e x)) (fun c => mem <| by
      obtain ⟨u, e, m⟩ := (h.sites U Λ dom E z count apart inf).κ_mem c
      rw [show ofFEmb ((𝐠).whole tripleUltrafilter).incl ((h.sites U Λ dom E z count apart inf).κ c) = ultraproductOpHom tripleUltrafilter u from (toUltra tripleUltrafilter).injective (e.trans (toUltra_ultraproductOpHom ..).symm)]
      exact ((𝐠).isBounded_inner F' tripleUltrafilter).const_le ⟨_, inferInstance, fun q => Wild.of_mem (k := M.k) (W := inferInstance) (m q), (graph_ultraproductOpHom ..).symm⟩) clears
    (fun s => mem ((𝐠).inner_mono 𝒥.le tripleUltrafilter (fold s))) (mem m).choose pos |>.imp fun b => .imp fun y => .imp_right <| .imp_left
      (congrArg (fun x : Op (M.tame z count apart).L => ‖x * b - y‖) (mem m).choose_spec).ge.trans

end FormsAsCovers.Summit.Prime.Yoneda
