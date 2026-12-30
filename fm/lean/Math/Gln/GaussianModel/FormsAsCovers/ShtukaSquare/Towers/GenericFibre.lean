import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SmallSystems
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.FarCycles
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.GeometricallyIrreducible
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Dimension.Projection
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.AnomaliesEqualLegs

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Grand.Lower Filter Topology Powers FarHeightComposite 𝔸
open GaussianFoundations.Laurent (Op OpHom)
open Grand.Variety (late)
open Grand.Volume (Exact vol ofMap)
open Grand.Toric (points seg)
open scoped Pointwise Grand.Volume
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {g : GL (Fin n) 𝔸} {P Q : Val (Exponent n) → ℝ} {δ : ℝ}

variable (L n) in
structure Ground where
  k : SubField (Sht (matrices L) n)
  const : Sht.consts (matrices L) n ≤ k
  flow {ι : Type} [Finite ι] {t : ℝ} {X : (Sht (matrices L) n).Sub ι} : 0 < t → k X → k ((Sht.scaling _ n).emb t X)
  legs {ι : Type} [Finite ι] {Z : L.Sub ι} : legField L n Z → k (Sht.leg₁ L n Z) ∧ k (Sht.leg₂ L n Z)
  below : ∃ (B : Shtuka.Base) (x : Unit → B.Point L n), Shtuka.Base.Independent x ∧ ∀ X : (Sht (matrices L) n).Sub Unit, k X → B.base L ((x ()).emb X)

def Ground.Fixes (𝓔 : Ground L n) (g : GL (Fin n) 𝔸) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : (Sht (matrices L) n).Sub ι⦄, 𝓔.k X → Sht.act _ g X = X

def ground (𝓖 : Setting L n) : Ground L n := ⟨Dense.legFunctions _ n, Dense.consts_le, fun _ m => Dense.legFunctions_flow m _, Dense.legFunctions_legs,
  let ⟨B, x, h⟩ := Shtuka.Base.exists_independent' (r := fun _ : Unit => n) fun _ => 𝓖; ⟨B, x, h, fun _ => Dense.emb_mem_base _⟩⟩

variable (n) in
def special : Subgroup (GL (Fin n) 𝔸) := Matrix.GeneralLinearGroup.det.ker.map (resGL n)
omit [NeZero n] in
theorem special_le : special n ≤ linearGL n := by rintro _ ⟨g, -, rfl⟩; exact restrictScalarsGL_mem n g
theorem absDet_special : ∀ g ∈ special n, absDet g = 1 := by rintro _ ⟨g, e, rfl⟩; simp [MonoidHom.mem_ker.1 e]
theorem fixes_special : ∀ g ∈ special n, (ground 𝓖).Fixes g := by rintro _ ⟨g, e, rfl⟩ _ _ _ m; exact Dense.act_special m e

theorem above_map_le {F Ω : Lin} [Tensor F] [Tensor Ω] {k₀ : SubField F} {k : SubField Ω} {σ : SitedFieldEmbedding F Ω} (h : ∀ C : F.Sub Unit, k₀ C → k (σ C)) (X : Sys F) (x) :
    Shtuka.above k (sysMap σ X) x ≤ Shtuka.above k₀ X x := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simp only [Shtuka.above, sysMap_sys, Sys.hull_sys, Emb.excess_hom_eq]
  have ⟨_, _⟩ := And.intro (exc_nonneg N A) (show Nonempty {K : F.Sub Unit // k₀ K} from ⟨_, k₀.top⟩)
  gcongr ?_ / _ / _
  exact le_ciInf fun C => (rawHull_le x.exp_nonneg (h C C.2)).trans_eq (by simp only [Emb.excess_hom_eq])

namespace Ground
variable (𝓔 : Ground L n)
instance : Exact 𝓔.k := ⟨Exact.packings.mono 𝓔.const, Exact.exchanges.mono 𝓔.const le_rfl⟩
def scaling : Powers.Flow 𝓔.k := ⟨(Sht.scaling _ n).emb, (Sht.scaling _ n).emb_one, (Sht.scaling _ n).emb_mul, 𝓔.flow⟩
def fibre (𝓖 : Setting L n) : Compositum (fun _ : Unit => 𝓖.factor) 𝓔.scaling := ⟨fun _ => .id _, fun _ _ _ _ m => 𝓔.const m, fun _ _ _ _ _ _ => rfl⟩

theorem prod_eq (N) : (𝓔.fibre 𝓖).prod N = N () := by rw [Compositum.prod_apply, Fintype.prod_unique]; exact (N ()).sys_source
theorem word_eq (a) : (𝓔.fibre 𝓖).word a = a () := by simp [Compositum.word, Compositum.op, fibre]; rfl

section
variable (lin : g ∈ linearGL n) (fixed : 𝓔.Fixes g)
include fixed
theorem act_emb (a) : OpHom.ofFEmb (Sht.act _ g) (Variety.emb (Op 𝓔.k.lin) (Op (Sht (matrices L) n)) a) = Variety.emb (Op 𝓔.k.lin) _ a :=
  Op.graph_inj.1 ((Laurent.graph_ofFEmb ..).trans (fixed ((Volume.const_iff 𝓔.k).2 ⟨a, rfl⟩)))

include lin in
theorem exists_tinySet (two : 2 ≤ frank n) (p : 0 < δ) :
    ∃ η > 0, ∀ N, (𝓔.fibre 𝓖).smallness.TinySet η N → (𝓔.fibre 𝓖).smallness.TinySet δ (OpHom.ofFEmb (Sht.act _ g) '' N) := by
  classical
  obtain ⟨𝓖', le⟩ := Setting.exists_large two (𝓖.sights ∪ 𝓖.sights.image (·.act ⟨g, lin⟩))
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt p ((heights 𝓖.sights).card + 2)
  have z := mul_nonneg (heights 𝓖.sights).card.cast_nonneg e.le
  obtain ⟨η, q, h⟩ := exists_covers (Finset.subset_union_left.trans le) e
  have fix (A : (Sht (matrices L) n).Sub Unit) := @fixed Unit _ A
  have keep {ι : Type} [Finite ι] {A : (Sht (matrices L) n).Sub ι} (m : 𝓔.k A) : 𝓔.k (Sht.act _ g A) := (fixed m).symm ▸ m
  refine ⟨min η ε, lt_min q e, ?_⟩
  rintro N ⟨X, A, r, o, sub, x, M, m, c⟩
  obtain ⟨Y, y, l⟩ := h (M ()) (m ()).1 ((m ()).2.trans (min_le_left ..))
  rw [prod_eq] at c
  refine ⟨_, _, rep_emb keep r, Finset.mem_image.2 ⟨1, o, map_one _⟩, by simpa only [Finset.coe_image] using Set.image_mono sub, over_sysMap fix x, fun _ => sysMap (Sht.act _ g) Y,
    fun _ => ⟨over_sysMap (fun _ => Lower.act_const g) y.1, (Finset.sum_le_card_nsmul _ _ ε (forall_heights.2 fun s m => ?_)).trans (by rw [nsmul_eq_mul]; linarith)⟩, ?_⟩
  · exact (tilt_sysMap ..).trans_le ((Count.Sizes.le_tilt _ (mem_heights (le (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)))) _ zero_le_one).trans y.2)
  rw [prod_eq]
  refine ((l fun m => keep (𝓔.const m)).trans (show Sys.Covers 𝓔.k (min η ε) (sysMap (Sht.act _ g) (M ())) (sysMap (Sht.act _ g) X) from fun C o Λ z => ?_)).mono
    (by linarith [min_le_right η ε])
  have e : sysMap (Sht.act _ g) (sysMap (Sht.act _ g⁻¹) C) = C := by obtain ⟨N, A, rfl⟩ := C.exists_rep; simp
  rw [← e, ← map_mul, ← map_mul, hull_sysMap fix, hull_sysMap fix]
  exact c _ (over_sysMap (fun _ m => by nth_rw 1 [← fixed m]; simp) o) Λ z
end

variable {𝓔} {R : Unit → 𝓖.factor.Ruler} (𝓢 : (𝓔.fibre 𝓖).smallness.Stable late ((𝓔.fibre 𝓖).ruler R))
theorem mono {ψ a} (h : 𝓖.isUnits.Agrees ψ a) : ((𝓔.fibre 𝓖).monos 𝓢).Mono (Pi.single () ψ) fun i => ofMap (a i).1 := by
  simpa only [word_eq] using (𝓔.fibre 𝓖).mono_word 𝓢 (ψ := Pi.single () ψ) (a := fun _ i => ofMap (a i).1) fun _ => ⟨a, by simpa using h, rfl⟩

theorem dim_eq (sees : 𝓖.SeesLegs) (two : 2 ≤ frank n) : 𝓢.D = (2 * frank n - 2 : ℕ) := by
  have e : ((2 * frank n - 2 : ℕ) : ℝ) = 2 * frank n - 2 := by rw [Nat.cast_sub (by omega)]; simp
  obtain ⟨B, x, ⟨V, v, q, q1, -, η, p, b, fast⟩, le⟩ := 𝓔.below
  have z := intField_le_legField L n ((intField L).incl_mem (Shtuka.mark L))
  have legs := sees.legs z (Shtuka.mark_spec L).1 (Shtuka.mark_spec L).2
  refine Shtuka.Base.dim_eq_of_near 𝓢 (Shtuka.le_dim_of_fast (fun _ => 𝓖.isSharp) 𝓢 ⟨V, v⟩ q1 ⟨η, p, b, fast.mono fun a l => ?_⟩)
    ((Compositum.dim_le_fibre (𝓚 := 𝓔.fibre 𝓖) (fun _ => ⟨_, legs, fun _ => Sys.sys_source _⟩) 𝓢 fun i => ?_).trans (by simp [e]))
  · dsimp only at l; rw [Fintype.prod_unique, Fintype.sum_unique] at l
    dsimp only; rw [prod_eq, e]; exact l.trans (above_map_le le ..)
  refine Sys.over_sys.2 ⟨Class.top _, ?_, (Sys.over_sys.1 (legs.size i).choose_spec.over).2.2⟩
  fin_cases i; exacts [(𝓔.legs z).2, (𝓔.legs z).1]

variable {D : ℕ} (e : 𝓢.D = D)
def volume (P : Val (Exponent n) → ℝ) : ℝ := vol ((𝓔.fibre 𝓖).numbers 𝓢 e) (lift (𝓕 := fun _ : Unit => 𝓖.factor) () P)

theorem volume_seg {ζ : Exponent n} {u : ℕ → _} (h : Sht.IsUnitOf atTop u ζ) (c : ∀ i, InvertibleMatrixClass.Over (u i) 𝓔.k) (p : IsPolytope P) : volume 𝓢 e (seg ζ + P) = volume 𝓢 e P := by
  have s : IsPolytope (seg ζ) := by unfold seg; fun_prop
  have a := isPolytope_lift (𝓕 := fun _ : Unit => 𝓖.factor) (j := ()) s
  have b := isPolytope_lift (𝓕 := fun _ : Unit => 𝓖.factor) (j := ()) p
  have one : ((𝓔.fibre 𝓖).monos 𝓢).Fills 1 (points (lift () (seg ζ))) := ⟨Volume.Monos.Fills.one.1.mono (Set.zero_subset.2 fun G => by simp [lift, seg]), by
    unfold lift; rw [Vol.points_comp s]
    rintro _ ⟨ψ, j, rfl⟩ a m
    obtain ⟨t, i, rfl⟩ := Toric.mem_points_seg.1 j
    obtain rfl | z := i.1.eq_or_lt
    · exact ((𝓔.fibre 𝓖).monos 𝓢).zero (by simpa only [zero_smul, map_zero] using m)
    refine (((𝓔.fibre 𝓖).monos 𝓢).sub m (mono 𝓢 ((agrees_of_gap (a := fun i => (u i).rep) fun s _ => by simpa using h s.isFar).flow 𝓖.stable z))).trans (.of_span (.of_forall fun i => ?_))
    obtain ⟨b, eq⟩ := (Volume.const_iff 𝓔.k (x := ofMap (Auto.hom ((Sht.scaling _ n).emb t).toHom (u i).rep).1)).1
      (by rw [Volume.ofMap_hom, Laurent.graph_ofFEmb, Volume.graph_ofMap]; exact 𝓔.flow (Rat.cast_pos.2 z) (c i))
    refine Volume.finsetSpan_le.2 fun x m => ?_
    rw [Finset.mem_singleton.1 m]
    convert (Volume.sp (Op 𝓔.k.lin) (1 : Finset (Op (Sht (matrices L) n)))).smul_mem (MulOpposite.op b) (Submodule.subset_span Finset.one_mem_one) using 1
    exact eq.symm.trans (one_mul _).symm⟩
  obtain ⟨W, w, -⟩ := ((𝓔.fibre 𝓖).filled 𝓢 e).fill b
  obtain ⟨Λ, z, x, y⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (volume 𝓢 e (seg ζ + P))).and (eventually_ge_atTop (volume 𝓢 e P)))).exists
  have both := one.mul w .one
  rw [one_mul, ← Toric.points_add a b] at both
  exact (min_eq_left x).symm.trans ((((𝓔.fibre 𝓖).hasMult 𝓢 e (a.add b) both Λ z).symm.trans ((𝓔.fibre 𝓖).hasMult 𝓢 e b w Λ z)).trans (min_eq_left y))

theorem volume_legs {a : (Fld n)ˣ} (h : Graph.Base.IsRound a.1) (p : IsPolytope P) (t : ℕ) :
    volume 𝓢 e (P + (t : ℝ) • Lower.cube ![Graph.anomalyExponent a, (Graph.anomalyExponent a).exponentFieldMirror]) = volume 𝓢 e P := by
  obtain ⟨x, i⟩ := Graph.exists_imitates L h
  induction t with
  | zero => simp
  | succ t ih =>
    have q := p.add ((isPolytope_cube ![Graph.anomalyExponent a, (Graph.anomalyExponent a).exponentFieldMirror]).natCast_smul t)
    rw [← ih, ← volume_seg 𝓢 e i.isUnitOf_first (fun j => InvertibleMatrixClass.Over.map _ (i.mem j) (𝓔.legs (i.mem j)).1) q,
      ← volume_seg 𝓢 e i.isUnitOf_second (fun j => InvertibleMatrixClass.Over.map _ (i.mem j) (𝓔.legs (i.mem j)).2) (.add (show IsPolytope (seg (Graph.anomalyExponent a)) by unfold seg; fun_prop) q)]
    congr 1; simp only [Lower.cube, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; module

theorem volume_le (p : IsPolytope P) (q : IsPolytope Q) (p0 : 0 ≤ P) (q0 : 0 ≤ Q) (big : 0 < vol 𝓖.numbers P) :
    volume 𝓢 e Q ≤ volume 𝓢 e P / vol 𝓖.numbers P * vol 𝓖.numbers (P + Q) := by
  simpa only [add_zero] using! (𝓔.fibre 𝓖).vol_le_ratio 𝓢 e () p q .zero p0 q0 le_rfl big

theorem volume_pos (p : IsPolytope P) (p0 : 0 ≤ P) (big : 0 < vol 𝓖.numbers P) : 0 < volume 𝓢 e P := not_le.1 fun z => by
  have one := (𝓔.fibre 𝓖).vol_ruler 𝓢 e
  rw [Fintype.sum_unique] at one
  exact one_pos.not_ge (one.ge.trans ((volume_le 𝓢 e p (R _).polytope p0 (R _).nonneg big).trans (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg z big.le)
    (big.le.trans (Lower.vol_mono _ p (p.add (R _).polytope) (le_add_of_nonneg_right (R _).nonneg))))))

end Ground
end FormsAsCovers.Blur.True
